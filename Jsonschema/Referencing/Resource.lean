module

public import Std.Data.HashMap
public import Jsonschema.Data.Value
public import Jsonschema.Data.Pointer
public import Url.RFC3986
public import Jsonschema.Schema
public import Jsonschema.Schema.DialectSchema

@[expose] public section

namespace Jsonschema.Referencing

/-!
# JSON Schema Resources & Anchor Indexing

Modeled after `referencing.Resource`: crawls raw JSON or typed `DialectSchema` documents to collect
embedded `$id` subresources, `$anchor` / `$dynamicAnchor` indexes, and effective `Specification`s.
-/

/-- An anchor target located within a `Resource`. -/
structure AnchorTarget where
  pointer : JsonPointer
  raw : Value
  schema : Schema
  deriving Repr, Inhabited

/--
A JSON Schema resource (modeled after `referencing.Resource`).

Each resource has a canonical fragment-free `baseUri`, its `Specification`
(dialect + active vocabularies), its raw JSON `contents`, its parsed `schema`,
and maps of `$anchor` and `$dynamicAnchor` definitions belonging strictly to
this resource (not crossing embedded `$id` subresources).
-/
structure Resource where
  baseUri : String
  spec : Specification
  contents : Value
  schema : Schema
  typedSchema : Option DialectSchema := none
  anchors : Std.HashMap String AnchorTarget := {}
  dynamicAnchors : Std.HashMap String AnchorTarget := {}
  deriving Inhabited

namespace Resource

/-- Keywords whose value is a single subschema (per Draft 2020-12 & v1). -/
def singleSubschemaKeywords : List String :=
  [ "additionalProperties", "contains", "contentSchema", "else", "if",
    "items", "not", "propertyNames", "then",
    "unevaluatedItems", "unevaluatedProperties" ]

/-- Keywords whose value is an array of subschemas. -/
def arraySubschemaKeywords : List String :=
  [ "allOf", "anyOf", "oneOf", "prefixItems" ]

/-- Keywords whose value is a map (object) from string keys to subschemas. -/
def objectSubschemaKeywords : List String :=
  [ "$defs", "dependentSchemas", "patternProperties", "properties" ]

/-- Dialect-aware check for object-of-subschemas keywords.
In Draft 2020-12, includes `"definitions"` per Draft 2020-12 Validation Appendix A. -/
def isObjectSubschemaKeyword (d : Dialect) (k : String) : Bool :=
  objectSubschemaKeywords.contains k || (d == .draft202012 && k == "definitions")

/-- Extract the `$id` string from a JSON object if present and a string. -/
def getId? : Value → Option String
  | .obj fs =>
    match Value.lookupField fs "$id" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- Extract the `$schema` string from a JSON object if present and a string. -/
def getSchemaUri? : Value → Option String
  | .obj fs =>
    match Value.lookupField fs "$schema" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- Extract `$anchor` string from a JSON object if present. -/
def getAnchor? : Value → Option String
  | .obj fs =>
    match Value.lookupField fs "$anchor" with
    | some (.str s) => some s
    | _ => none
  | _ => none

/-- Extract `$dynamicAnchor` string from a JSON object if present. -/
def getDynamicAnchor? : Value → Option String
  | .obj fs =>
    match Value.lookupField fs "$dynamicAnchor" with
    | some (.str s) => some s
    | _ => none
  | _ => none

abbrev CrawlAcc :=
  Std.HashMap String AnchorTarget × Std.HashMap String AnchorTarget × List Resource

/-- Total well-founded recursive crawler over a JSON Schema `Value`. -/
def crawlWalk (resolveSpec : Specification → Option String → Specification)
    (isRoot : Bool) (ptr : JsonPointer) (curBase : String) (curSpec : Specification)
    (v : Value) (acc : CrawlAcc) : CrawlAcc :=
  match v with
  | .obj fs =>
    let crawlFields (acc0 : CrawlAcc) : CrawlAcc :=
      fs.attach.foldl (fun (a, d, emb) ⟨(k, val), hkv⟩ =>
        have hval : val.size < (Value.obj fs).size := Value.size_lt_obj_val hkv
        if singleSubschemaKeywords.contains k then
          crawlWalk resolveSpec false (ptr.push k) curBase curSpec val (a, d, emb)
        else if arraySubschemaKeywords.contains k then
          match val with
          | .arr xs =>
            let (a', d', emb', _) := xs.attach.foldl (fun (a1, d1, e1, idx) ⟨item, hitem⟩ =>
              have _ : item.size < (Value.obj fs).size :=
                Nat.lt_trans (Value.size_lt_arr hitem) hval
              let (a2, d2, e2) :=
                crawlWalk resolveSpec false ((ptr.push k).pushIndex idx) curBase curSpec item (a1, d1, e1)
              (a2, d2, e2, idx + 1)) (a, d, emb, 0)
            (a', d', emb')
          | _ => (a, d, emb)
        else if isObjectSubschemaKeyword curSpec.dialect k then
          match val with
          | .obj subFs =>
            subFs.attach.foldl (fun (a1, d1, e1) ⟨(sk, sval), hsval⟩ =>
              have _ : sval.size < (Value.obj fs).size :=
                Nat.lt_trans (Value.size_lt_obj_val hsval) hval
              crawlWalk resolveSpec false ((ptr.push k).push sk) curBase curSpec sval (a1, d1, e1))
              (a, d, emb)
          | _ => (a, d, emb)
        else
          (a, d, emb)) acc0
    -- Register `$anchor` / `$dynamicAnchor` only when present (avoids O(N*d) re-parsing!).
    let registerAnchors (a0 d0 : Std.HashMap String AnchorTarget) :=
      let anchor? := getAnchor? (.obj fs)
      let dynAnchor? := getDynamicAnchor? (.obj fs)
      if anchor?.isSome || dynAnchor?.isSome then
        match Schema.fromValueForDialect? curSpec.dialect (.obj fs) with
        | some sch =>
          let a' := match anchor? with
            | some name => a0.insert name ⟨ptr, .obj fs, sch⟩
            | none => a0
          let d' := match dynAnchor? with
            | some name => d0.insert name ⟨ptr, .obj fs, sch⟩
            | none => d0
          (a', d')
        | none => (a0, d0)
      else (a0, d0)
    -- If non-root subschema has non-empty fragment-stripped `$id`, start a new embedded Resource!
    if _hroot : isRoot then
      let (a0, d0, emb0) := acc
      let (a1, d1) := registerAnchors a0 d0
      crawlFields (a1, d1, emb0)
    else
      match getId? (.obj fs) with
      | some subId =>
        let stripped := Url.RFC3986.stripFragment subId
        let subBase := Url.RFC3986.stripFragment (Url.RFC3986.resolve curBase subId)
        if !stripped.isEmpty && subBase != curBase then
          let subSpec := resolveSpec curSpec (getSchemaUri? (.obj fs))
          match Schema.fromValueForDialect? subSpec.dialect (.obj fs) with
          | some subSchema =>
            -- Note: `isRoot` flips from `false` to `true`, decreasing the secondary measure `1 → 0`.
            let (subAnchors, subDynAnchors, subEmbedded) :=
              crawlWalk resolveSpec true JsonPointer.empty subBase subSpec (.obj fs) ({}, {}, [])
            let subRes : Resource := {
              baseUri := subBase
              spec := subSpec
              contents := .obj fs
              schema := subSchema
              anchors := subAnchors
              dynamicAnchors := subDynAnchors
            }
            -- Emit nested `subEmbedded` BEFORE enclosing `subRes` so `Registry` `foldl` never lets
            -- an inner resource overwrite its enclosing resource on URI collision.
            (acc.1, acc.2.1, subEmbedded ++ [subRes] ++ acc.2.2)
          | none => acc
        else
          let (a0, d0, emb0) := acc
          let (a1, d1) := registerAnchors a0 d0
          crawlFields (a1, d1, emb0)
      | none =>
        let (a0, d0, emb0) := acc
        let (a1, d1) := registerAnchors a0 d0
        crawlFields (a1, d1, emb0)
  | _ => acc
termination_by (v.size, if isRoot then 0 else 1)
decreasing_by
  · exact Prod.Lex.left _ _ hval
  · exact Prod.Lex.left _ _ ‹item.size < (Value.obj fs).size›
  · exact Prod.Lex.left _ _ ‹sval.size < (Value.obj fs).size›
  · simp [_hroot]
    exact Prod.Lex.right _ (by omega)

/--
Crawl a schema `Value` starting at `baseUri` and `spec` to extract:
1. All `$anchor` and `$dynamicAnchor` definitions belonging to THIS resource
2. All embedded subresources (subschemas defining their own `$id`), recursively crawled.

Critically, crawling ONLY traverses known subschema-containing keywords, so `$id` / `$anchor`
appearing inside `const`, `enum`, `default`, `examples`, or unknown keywords are never misread
as schema identifiers.
-/
def crawl (baseUri : String) (spec : Specification) (root : Value)
    (resolveSpec : Specification → Option String → Specification := fun s _ => s) :
    Option (Resource × List Resource) :=
  let effectiveSpec := resolveSpec spec (getSchemaUri? root)
  match Schema.fromValueForDialect? effectiveSpec.dialect root with
  | none => none
  | some rootSchema =>
    let effectiveBase :=
      match getId? root with
      | some idStr =>
        if (Url.RFC3986.stripFragment idStr).isEmpty then Url.RFC3986.normalizeBase baseUri
        else Url.RFC3986.stripFragment (Url.RFC3986.resolve baseUri idStr)
      | none => Url.RFC3986.normalizeBase baseUri
    let (anchors, dynAnchors, embedded) :=
      crawlWalk resolveSpec true JsonPointer.empty effectiveBase effectiveSpec root ({}, {}, [])
    let mainRes : Resource := {
      baseUri := effectiveBase
      spec := effectiveSpec
      contents := root
      schema := rootSchema
      typedSchema := (DialectSchema.fromValue effectiveSpec.dialect root).toOption
      anchors := anchors
      dynamicAnchors := dynAnchors
    }
    some (mainRes, embedded)

/--
Total crawler for an already-deserialized, dialect-typed `DialectSchema`.
Unlike `crawl` on raw `Value`, this cannot fail with an invalid root schema!
-/
def crawlTyped (baseUri : String) (spec : Specification) (ds : DialectSchema)
    (resolveSpec : Specification → Option String → Specification := fun s _ => s) :
    Resource × List Resource :=
  let root := ds.toValue
  let rootSchema := ds.toCore
  let effectiveSpec := resolveSpec spec (getSchemaUri? root)
  let effectiveBase :=
    match getId? root with
    | some idStr =>
      if (Url.RFC3986.stripFragment idStr).isEmpty then Url.RFC3986.normalizeBase baseUri
      else Url.RFC3986.stripFragment (Url.RFC3986.resolve baseUri idStr)
    | none => Url.RFC3986.normalizeBase baseUri
  let (anchors, dynAnchors, embedded) :=
    crawlWalk resolveSpec true JsonPointer.empty effectiveBase effectiveSpec root ({}, {}, [])
  let mainRes : Resource := {
    baseUri := effectiveBase
    spec := effectiveSpec
    contents := root
    schema := rootSchema
    typedSchema := some ds
    anchors := anchors
    dynamicAnchors := dynAnchors
  }
  (mainRes, embedded)

def fromDraft202012 (baseUri : String) (s : Draft202012.Schema)
    (spec : Specification := Specification.draft202012)
    (resolveSpec : Specification → Option String → Specification := fun s _ => s) :
    Resource × List Resource :=
  crawlTyped baseUri spec (.draft202012 s) resolveSpec

def fromV1 (baseUri : String) (s : V1.Schema)
    (spec : Specification := Specification.v1)
    (resolveSpec : Specification → Option String → Specification := fun s _ => s) :
    Resource × List Resource :=
  crawlTyped baseUri spec (.v1 s) resolveSpec

theorem crawlTyped_schema (baseUri : String) (spec : Specification) (ds : DialectSchema)
    (resolveSpec : Specification → Option String → Specification) :
    (crawlTyped baseUri spec ds resolveSpec).1.schema = ds.toCore := by
  unfold crawlTyped; rfl

theorem crawlTyped_spec (baseUri : String) (spec : Specification) (ds : DialectSchema)
    (resolveSpec : Specification → Option String → Specification) :
    (crawlTyped baseUri spec ds resolveSpec).1.spec = resolveSpec spec (getSchemaUri? ds.toValue) := by
  unfold crawlTyped; rfl

end Resource

end Jsonschema.Referencing
