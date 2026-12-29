module

public import Std.Data.HashMap
public import Jsonschema.Referencing.Resource
public import Jsonschema.Referencing.Metaschemas

@[expose] public section

namespace Jsonschema.Referencing

/-!
# JSON Schema Reference Registry & Dynamic Scope

Modeled after `referencing.Registry`: immutable URI-indexed resource store pre-populated with
standard Draft 2020-12 and v1 metaschemas, supporting `$ref`, `$dynamicRef`, `$anchor`,
`$dynamicAnchor`, JSON Pointer resolution, and dynamic scope tracking.
-/

/--
A single frame on the JSON Schema dynamic scope stack (Core §7.1 / §8.2.3.2).
-/
structure ScopeFrame where
  baseUri : String
  spec : Specification
  deriving Repr, DecidableEq, Inhabited

/--
The dynamic scope: ordered list of schema resource scopes from **outermost** (head)
to **innermost** (last).
-/
structure DynamicScope where
  frames : List ScopeFrame := []
  deriving Repr, Inhabited

namespace DynamicScope

def singleton (baseUri : String) (spec : Specification) : DynamicScope :=
  ⟨[⟨baseUri, spec⟩]⟩

def currentBaseUri (s : DynamicScope) : String :=
  match s.frames.getLast? with
  | some f => f.baseUri
  | none => ""

def currentSpec (s : DynamicScope) : Specification :=
  match s.frames.getLast? with
  | some f => f.spec
  | none => Specification.draft202012

/-- Push a new resource scope onto the innermost end if it differs from the current innermost scope. -/
def push (s : DynamicScope) (baseUri : String) (spec : Specification) : DynamicScope :=
  match s.frames.getLast? with
  | some last =>
    if last.baseUri == baseUri then s
    else ⟨s.frames ++ [⟨baseUri, spec⟩]⟩
  | none => ⟨[⟨baseUri, spec⟩]⟩

private theorem getLast?_append_singleton {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys => exact ih

theorem currentBaseUri_push (s : DynamicScope) (baseUri : String) (spec : Specification) :
    (s.push baseUri spec).currentBaseUri = baseUri := by
  unfold currentBaseUri push
  cases h : s.frames.getLast? with
  | none => rfl
  | some last =>
    dsimp only
    by_cases heq : (last.baseUri == baseUri) = true
    · simp only [heq, ↓reduceIte, h]
      exact eq_of_beq heq
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, getLast?_append_singleton]

end DynamicScope

/--
Result of resolving a `$ref` or `$dynamicRef` against a `Registry`.
-/
structure ResolvedTarget where
  schema : Schema
  raw : Value
  baseUri : String
  pointer : JsonPointer
  spec : Specification
  dynamicScope : DynamicScope
  deriving Inhabited

namespace ResolvedTarget

/-- Canonical schema location URI fragment string (e.g. `"#/$defs/foo"` or `"https://example.com/a#/foo"`). -/
def schemaLocation (t : ResolvedTarget) : String :=
  t.baseUri ++ t.pointer.toUriFragment

end ResolvedTarget

/--
Result of resolving a general JSON reference (`Registry.lookup`, modeled after
`referencing.Resolver.lookup`), whose target may be any JSON `Value` (not only a JSON Schema).
-/
structure ResolvedValue where
  raw : Value
  baseUri : String
  pointer : JsonPointer
  spec : Specification
  dynamicScope : DynamicScope
  deriving Inhabited

namespace ResolvedValue

/-- Canonical schema/document location URI fragment string. -/
def schemaLocation (t : ResolvedValue) : String :=
  t.baseUri ++ t.pointer.toUriFragment

/-- Convert a `ResolvedValue` to a `ResolvedTarget` when its `raw` value is a valid JSON Schema. -/
def toTarget? (t : ResolvedValue) : Option ResolvedTarget :=
  (Schema.fromValueForDialect? t.spec.dialect t.raw).map fun sch => {
    schema := sch
    raw := t.raw
    baseUri := t.baseUri
    pointer := t.pointer
    spec := t.spec
    dynamicScope := t.dynamicScope
  }

end ResolvedValue

/--
Immutable `referencing`-style schema `Registry` mapping canonical fragment-free resource URIs
to crawled `Resource` objects.
-/
structure Registry where
  resources : Std.HashMap String Resource := {}
  deriving Inhabited

namespace Registry

def empty : Registry := ⟨{}⟩

/-- Resolve a `Specification` (dialect + active vocabularies) given a fallback `spec`
and an optional `$schema` URI, consulting custom metaschemas in `reg` for `$vocabulary`. -/
def resolveSpecification (reg : Registry) (fallback : Specification)
    (schemaUri? : Option String) : Specification :=
  match schemaUri? with
  | none => fallback
  | some uri =>
    match Dialect.fromStandardUri? uri with
    | some d => { dialect := d, vocabularies := d.defaultVocabularies }
    | none =>
      let clean := Url.RFC3986.normalizeBase uri
      match reg.resources.get? clean with
      | some metaRes =>
        match metaRes.schema with
        | .obj o =>
          if metaRes.spec.dialect == .draft202012 then
            match o.vocabulary with
            | some vocabMap =>
              { dialect := metaRes.spec.dialect
                vocabularies := Vocabularies.fromVocabularyMap vocabMap }
            | none => metaRes.spec
          else metaRes.spec
        | .bool _ => metaRes.spec
      | none => fallback

/-- Insert a crawled main resource and its embedded subresources into `reg`.
Insertion order: retrieval alias (if distinct) → embedded subresources (inner before outer) →
main resource at `mainRes.baseUri` (never overwritten by embedded subresources). -/
def insertCrawled (reg : Registry) (cleanRetrieval : String)
    (mainRes : Resource) (embedded : List Resource) : Registry :=
  let r1 :=
    if cleanRetrieval != mainRes.baseUri then
      reg.resources.insert cleanRetrieval mainRes
    else
      reg.resources
  let r2 := embedded.foldl (fun m sub => m.insert sub.baseUri sub) r1
  ⟨r2.insert mainRes.baseUri mainRes⟩

/-- Insert a crawled resource and all of its embedded subresources into the registry.
Also registers the resource under `retrievalUri` if its `$id` differs from `retrievalUri`. -/
def withResource (reg : Registry) (retrievalUri : String) (spec : Specification)
    (contents : Value) : Registry :=
  let cleanRetrieval := Url.RFC3986.normalizeBase retrievalUri
  let resolver := reg.resolveSpecification
  match Resource.crawl cleanRetrieval spec contents resolver with
  | none => reg
  | some (mainRes, embedded) =>
    insertCrawled reg cleanRetrieval mainRes embedded

/-- Insert a `Lean.Json` resource into the registry. -/
def withJsonResource (reg : Registry) (retrievalUri : String) (spec : Specification)
    (contents : Lean.Json) : Registry :=
  reg.withResource retrievalUri spec (Value.ofJson contents)

/-- Insert a strictly typed `DialectSchema` resource (and its embedded subresources) into the registry. -/
def withDialectSchema (reg : Registry) (retrievalUri : String) (ds : DialectSchema)
    (spec : Specification := ds.specification) : Registry :=
  let cleanRetrieval := Url.RFC3986.normalizeBase retrievalUri
  let (mainRes, embedded) := Resource.crawlTyped cleanRetrieval spec ds reg.resolveSpecification
  insertCrawled reg cleanRetrieval mainRes embedded

/-- Insert a typed Draft 2020-12 `Schema` into the registry. -/
def withDraft202012 (reg : Registry) (retrievalUri : String) (s : Draft202012.Schema)
    (spec : Specification := Specification.draft202012) : Registry :=
  reg.withDialectSchema retrievalUri (.draft202012 s) spec

/-- Insert a typed v1 `Schema` into the registry. -/
def withV1 (reg : Registry) (retrievalUri : String) (s : V1.Schema)
    (spec : Specification := Specification.v1) : Registry :=
  reg.withDialectSchema retrievalUri (.v1 s) spec

/-- Insert a list of `(retrievalUri, spec, value)` resources, running a second pass
so schemas referencing custom metaschemas added in the same batch pick up `$vocabulary`. -/
def withResources (reg : Registry) (items : List (String × Specification × Value)) : Registry :=
  let pass1 := items.foldl (fun r (u, sp, v) => r.withResource u sp v) reg
  items.foldl (fun r (u, sp, v) => r.withResource u sp v) pass1

/-- Default registry pre-loaded with official Draft 2020-12 and v1 meta-schemas
(directly from kernel-transparent typed ASTs — zero JSON parsing overhead at startup). -/
def withStandardMetaschemas (reg : Registry := empty) : Registry :=
  ⟨Metaschemas.standardResources.foldl (fun m (u, r) => m.insert u r) reg.resources⟩

/-- Cached zero-argument CAF registry pre-loaded with official Draft 2020-12 and v1 meta-schemas. -/
def standardMetaschemas : Registry :=
  withStandardMetaschemas empty

/-- Look up a `Resource` by fragment-free canonical URI (RFC 3986 normalized). -/
def getResource? (reg : Registry) (uri : String) : Option Resource :=
  reg.resources.get? (Url.RFC3986.normalizeBase uri)

/--
Walk a `JsonPointer` inside `res.contents`, tracking any embedded `$id` subresources
crossed along known subschema positions (so pointer references crossing an embedded
resource boundary properly update base URI and dynamic scope!).
-/
inductive SubschemaStepKind where
  | schema
  | arrayOfSchemas
  | mapOfSchemas
  | nonSchema
  deriving BEq

def walkPointer (reg : Registry) (res : Resource) (ptr : JsonPointer)
    (scope : DynamicScope) : Option ResolvedTarget :=
  let rec go (tokens : List String) (curVal : Value) (curBase : String) (curSpec : Specification)
      (relPtr : JsonPointer) (stepKind : SubschemaStepKind) :
      Option ResolvedTarget :=
    match tokens with
    | [] =>
      -- Check if target itself has an `$id` (when arriving at a non-root subschema)
      let (finalBase, finalSpec, finalPtr) :=
        if stepKind == .schema && !relPtr.tokens.isEmpty then
          match Resource.getId? curVal with
          | some idStr =>
            if !(Url.RFC3986.stripFragment idStr).isEmpty then
              let nb := Url.RFC3986.stripFragment (Url.RFC3986.resolve curBase idStr)
              let ns := reg.resolveSpecification curSpec (Resource.getSchemaUri? curVal)
              (nb, ns, JsonPointer.empty)
            else (curBase, curSpec, relPtr)
          | none => (curBase, curSpec, relPtr)
        else (curBase, curSpec, relPtr)
      match Schema.fromValueForDialect? finalSpec.dialect curVal with
      | some sch =>
        -- Per Core §9.2.1, only the final target resource enters dynamic scope,
        -- NOT any bypassed enclosing resources crossed by a JSON Pointer.
        some {
          schema := sch
          raw := curVal
          baseUri := finalBase
          pointer := finalPtr
          spec := finalSpec
          dynamicScope := scope.push finalBase finalSpec
        }
      | none => none
    | tok :: rest =>
      -- If we are currently standing on an embedded resource root (not top of `res`), update base/spec
      let (b1, sp1, rp1) :=
        if stepKind == .schema && !relPtr.tokens.isEmpty then
          match Resource.getId? curVal with
          | some idStr =>
            if !(Url.RFC3986.stripFragment idStr).isEmpty then
              let nb := Url.RFC3986.stripFragment (Url.RFC3986.resolve curBase idStr)
              let ns := reg.resolveSpecification curSpec (Resource.getSchemaUri? curVal)
              (nb, ns, JsonPointer.empty)
            else (curBase, curSpec, relPtr)
          | none => (curBase, curSpec, relPtr)
        else (curBase, curSpec, relPtr)
      match curVal with
      | .obj fs =>
        match Value.lookupField fs tok with
        | none => none
        | some nextVal =>
          let nextKind : SubschemaStepKind :=
            match stepKind with
            | .schema =>
              if Resource.singleSubschemaKeywords.contains tok then .schema
              else if Resource.arraySubschemaKeywords.contains tok then .arrayOfSchemas
              else if Resource.isObjectSubschemaKeyword sp1.dialect tok then .mapOfSchemas
              else .nonSchema
            | .mapOfSchemas => .schema
            | .arrayOfSchemas | .nonSchema => .nonSchema
          go rest nextVal b1 sp1 (rp1.push tok) nextKind
      | .arr xs =>
        match JsonPointer.parseArrayIndex tok with
        | none => none
        | some idx =>
          match xs[idx]? with
          | none => none
          | some nextVal =>
            let nextKind : SubschemaStepKind :=
              match stepKind with
              | .arrayOfSchemas => .schema
              | _ => .nonSchema
            go rest nextVal b1 sp1 (rp1.push tok) nextKind
      | _ => none
  go ptr.tokens res.contents res.baseUri res.spec JsonPointer.empty .schema

/--
Walk a `JsonPointer` inside `res.contents` to any JSON `Value`, tracking embedded `$id`
subresources crossed along known subschema positions (updating base URI and dynamic scope).
-/
def walkPointerValue (reg : Registry) (res : Resource) (ptr : JsonPointer)
    (scope : DynamicScope) : Option ResolvedValue :=
  let rec go (tokens : List String) (curVal : Value) (curBase : String) (curSpec : Specification)
      (relPtr : JsonPointer) (stepKind : SubschemaStepKind) :
      Option ResolvedValue :=
    match tokens with
    | [] =>
      let (finalBase, finalSpec, finalPtr) :=
        if stepKind == .schema && !relPtr.tokens.isEmpty then
          match Resource.getId? curVal with
          | some idStr =>
            if !(Url.RFC3986.stripFragment idStr).isEmpty then
              let nb := Url.RFC3986.stripFragment (Url.RFC3986.resolve curBase idStr)
              let ns := reg.resolveSpecification curSpec (Resource.getSchemaUri? curVal)
              (nb, ns, JsonPointer.empty)
            else (curBase, curSpec, relPtr)
          | none => (curBase, curSpec, relPtr)
        else (curBase, curSpec, relPtr)
      some {
        raw := curVal
        baseUri := finalBase
        pointer := finalPtr
        spec := finalSpec
        dynamicScope := scope.push finalBase finalSpec
      }
    | tok :: rest =>
      let (b1, sp1, rp1) :=
        if stepKind == .schema && !relPtr.tokens.isEmpty then
          match Resource.getId? curVal with
          | some idStr =>
            if !(Url.RFC3986.stripFragment idStr).isEmpty then
              let nb := Url.RFC3986.stripFragment (Url.RFC3986.resolve curBase idStr)
              let ns := reg.resolveSpecification curSpec (Resource.getSchemaUri? curVal)
              (nb, ns, JsonPointer.empty)
            else (curBase, curSpec, relPtr)
          | none => (curBase, curSpec, relPtr)
        else (curBase, curSpec, relPtr)
      match curVal with
      | .obj fs =>
        match Value.lookupField fs tok with
        | none => none
        | some nextVal =>
          let nextKind : SubschemaStepKind :=
            match stepKind with
            | .schema =>
              if Resource.singleSubschemaKeywords.contains tok then .schema
              else if Resource.arraySubschemaKeywords.contains tok then .arrayOfSchemas
              else if Resource.isObjectSubschemaKeyword sp1.dialect tok then .mapOfSchemas
              else .nonSchema
            | .mapOfSchemas => .schema
            | .arrayOfSchemas | .nonSchema => .nonSchema
          go rest nextVal b1 sp1 (rp1.push tok) nextKind
      | .arr xs =>
        match JsonPointer.parseArrayIndex tok with
        | none => none
        | some idx =>
          match xs[idx]? with
          | none => none
          | some nextVal =>
            let nextKind : SubschemaStepKind :=
              match stepKind with
              | .arrayOfSchemas => .schema
              | _ => .nonSchema
            go rest nextVal b1 sp1 (rp1.push tok) nextKind
      | _ => none
  go ptr.tokens res.contents res.baseUri res.spec JsonPointer.empty .schema

/--
Resolve any JSON reference (`refStr`) against `reg` from `scope`, modeled after
`referencing.Resolver.lookup`. Unlike `resolveRef`, JSON Pointer targets may be arbitrary
JSON values (strings, numbers, booleans, arrays, `null`, or objects), not only JSON Schemas.
-/
def lookup (reg : Registry) (scope : DynamicScope) (refStr : String) : Option ResolvedValue :=
  let resolved := Url.RFC3986.resolve scope.currentBaseUri refStr
  let (targetBase, frag?) := Url.RFC3986.splitFragment resolved
  match reg.resources.get? targetBase with
  | none => none
  | some targetRes =>
    match frag? with
    | none | some "" =>
      some {
        raw := targetRes.contents
        baseUri := targetRes.baseUri
        pointer := JsonPointer.empty
        spec := targetRes.spec
        dynamicScope := scope.push targetRes.baseUri targetRes.spec
      }
    | some frag =>
      let decodedFrag := Url.percentDecode frag
      if frag.startsWith "/" || decodedFrag.startsWith "/" then
        match JsonPointer.fromUriFragment frag with
        | .ok ptr => walkPointerValue reg targetRes ptr scope
        | .error _ => none
      else
        let anchorTarget? :=
          match targetRes.anchors.get? decodedFrag with
          | some t => some t
          | none =>
            match targetRes.spec.dialect with
            | .draft202012 => targetRes.dynamicAnchors.get? decodedFrag
            | .v1 => none
        anchorTarget?.map fun t => {
          raw := t.raw
          baseUri := targetRes.baseUri
          pointer := t.pointer
          spec := targetRes.spec
          dynamicScope := scope.push targetRes.baseUri targetRes.spec
        }

/-- Check whether `refStr` is a simple local `$defs` reference `"#/$defs/<name>"` where `<name>`
has no `'/'`, `'~'`, or `'%'` (so JSON Pointer & URI decoding are identity). -/
def parseSimpleDefRef (refStr : String) : Option String :=
  match refStr.toList with
  | '#' :: '/' :: '$' :: 'd' :: 'e' :: 'f' :: 's' :: '/' :: rest =>
    if !rest.isEmpty && rest.all (fun c => c != '/' && c != '~' && c != '%') then
      some (String.ofList rest)
    else none
  | _ => none

/-- Look up a local `"#"` or `"#/$defs/<name>"` target (with no `$id`) inside `root`. -/
def localRefLookup (root : Schema) (refStr : String) : Option Schema :=
  if refStr == "#" then
    some root
  else
    match parseSimpleDefRef refStr with
    | some defName =>
      match root with
      | .obj o =>
        match o.defs.find? (fun p => p.1 == defName) with
        | some (_, sub) =>
          if (match sub with | .obj so => so.id.isNone | .bool _ => true) then some sub
          else none
        | none => none
      | .bool _ => none
    | none => none

/-- General RFC 3986 + JSON Pointer + anchor `$ref` resolution fallback. -/
def resolveRefGeneral (reg : Registry) (scope : DynamicScope) (_dialect : Dialect)
    (refStr : String) : Option ResolvedTarget :=
  let resolved := Url.RFC3986.resolve scope.currentBaseUri refStr
  let (targetBase, frag?) := Url.RFC3986.splitFragment resolved
  match reg.resources.get? targetBase with
  | none => none
  | some targetRes =>
    match frag? with
    | none | some "" =>
      some {
        schema := targetRes.schema
        raw := targetRes.contents
        baseUri := targetRes.baseUri
        pointer := JsonPointer.empty
        spec := targetRes.spec
        dynamicScope := scope.push targetRes.baseUri targetRes.spec
      }
    | some frag =>
      let decodedFrag := Url.percentDecode frag
      if frag.startsWith "/" || decodedFrag.startsWith "/" then
        match JsonPointer.fromUriFragment frag with
        | .ok ptr => walkPointer reg targetRes ptr scope
        | .error _ => none
      else
        -- Plain-name `$anchor` (percent-decoded for RFC 3987 / v1 Unicode anchors).
        -- Per RFC 3986 §3.5, fragment semantics belong to `targetRes.spec.dialect`:
        -- in Draft 2020-12 resources, `$ref` may also target `$dynamicAnchor`.
        let anchorTarget? :=
          match targetRes.anchors.get? decodedFrag with
          | some t => some t
          | none =>
            match targetRes.spec.dialect with
            | .draft202012 => targetRes.dynamicAnchors.get? decodedFrag
            | .v1 => none
        anchorTarget?.map fun t => {
          schema := t.schema
          raw := t.raw
          baseUri := targetRes.baseUri
          pointer := t.pointer
          spec := targetRes.spec
          dynamicScope := scope.push targetRes.baseUri targetRes.spec
        }

/--
Resolve a direct `$ref` string against `reg` from the current `scope`.
Includes spec-exact fast paths for `"#"` and simple local `"#/$defs/<name>"` references.
-/
def resolveRef (reg : Registry) (scope : DynamicScope) (dialect : Dialect) (refStr : String) :
    Option ResolvedTarget :=
  if refStr == "#" then
    match reg.resources.get? scope.currentBaseUri with
    | some targetRes =>
      some {
        schema := targetRes.schema
        raw := targetRes.contents
        baseUri := targetRes.baseUri
        pointer := JsonPointer.empty
        spec := targetRes.spec
        dynamicScope := scope.push targetRes.baseUri targetRes.spec
      }
    | none => resolveRefGeneral reg scope dialect refStr
  else
    match parseSimpleDefRef refStr with
    | some defName =>
      match reg.resources.get? scope.currentBaseUri with
      | some targetRes =>
        match targetRes.schema with
        | .obj o =>
          match o.defs.find? (fun p => p.1 == defName) with
          | some (_, sub) =>
            if (match sub with | .obj so => so.id.isNone | .bool _ => true) then
              let rawDef :=
                match targetRes.contents with
                | .obj fs =>
                  match Value.lookupField fs "$defs" with
                  | some (.obj defsFs) => (Value.lookupField defsFs defName).getD targetRes.contents
                  | _ => targetRes.contents
                | _ => targetRes.contents
              some {
                schema := sub
                raw := rawDef
                baseUri := targetRes.baseUri
                pointer := JsonPointer.mk ["$defs", defName]
                spec := targetRes.spec
                dynamicScope := scope.push targetRes.baseUri targetRes.spec
              }
            else resolveRefGeneral reg scope dialect refStr
          | none => resolveRefGeneral reg scope dialect refStr
        | .bool _ => resolveRefGeneral reg scope dialect refStr
      | none => resolveRefGeneral reg scope dialect refStr
    | none => resolveRefGeneral reg scope dialect refStr

/-- Soundness of `localRefLookup` against `Registry.resolveRef` for any registered resource! -/
theorem resolveRef_of_localRefLookup {reg : Registry} {baseUri : String} {res : Resource}
    {spec : Specification} {root : Schema}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = spec)
    {scope : DynamicScope} (hcur : scope.currentBaseUri = baseUri)
    {refStr : String} {target : Schema}
    (hlk : localRefLookup root refStr = some target) :
    ∃ t : ResolvedTarget,
      reg.resolveRef scope spec.dialect refStr = some t ∧
      t.schema = target ∧
      t.spec = spec ∧
      t.dynamicScope.currentBaseUri = baseUri := by
  unfold localRefLookup at hlk
  unfold resolveRef
  by_cases hhash : (refStr == "#") = true
  · simp only [hhash, ↓reduceIte] at hlk ⊢
    rw [hcur, hget]
    injection hlk with hteq
    refine ⟨_, rfl, ?_, hspec, ?_⟩
    · rw [hschema, hteq]
    · rw [hbase]; exact DynamicScope.currentBaseUri_push _ _ _
  · simp only [hhash, Bool.false_eq_true, ↓reduceIte] at hlk ⊢
    cases hp : parseSimpleDefRef refStr with
    | none => rw [hp] at hlk; cases hlk
    | some defName =>
      rw [hp] at hlk
      simp only [hcur, hget]
      dsimp only at hlk ⊢
      rw [hschema]
      cases hroot : root with
      | bool _ => rw [hroot] at hlk; cases hlk
      | obj o =>
        rw [hroot] at hlk
        dsimp only at hlk ⊢
        cases hfind : o.defs.find? (fun p => p.1 == defName) with
        | none => rw [hfind] at hlk; cases hlk
        | some p =>
          rcases p with ⟨k, sub⟩
          rw [hfind] at hlk
          dsimp only at hlk ⊢
          cases sub with
          | bool b =>
            simp only [↓reduceIte] at hlk ⊢
            injection hlk with hteq
            refine ⟨_, rfl, hteq, hspec, ?_⟩
            rw [hbase]; exact DynamicScope.currentBaseUri_push _ _ _
          | obj so =>
            by_cases hnoId : so.id.isNone = true
            · simp only [hnoId, ↓reduceIte] at hlk ⊢
              injection hlk with hteq
              refine ⟨_, rfl, hteq, hspec, ?_⟩
              rw [hbase]; exact DynamicScope.currentBaseUri_push _ _ _
            · simp only [hnoId, Bool.false_eq_true, ↓reduceIte] at hlk
              cases hlk

/-- Find the outermost resource in `frames` defining `$dynamicAnchor == name`. -/
def findOutermostDynamicAnchor (reg : Registry) (frames : List ScopeFrame)
    (name : String) : Option (Resource × AnchorTarget) :=
  frames.findSome? fun frame =>
    match reg.resources.get? frame.baseUri with
    | some res => (res.dynamicAnchors.get? name).map (res, ·)
    | none => none

/--
Resolve a `$dynamicRef` string against `reg` from the current `scope`, respecting
the exact Draft 2020-12 (bookended URI-reference) vs v1 (unbookended dynamic anchor) rules.
-/
def resolveDynamicRef (reg : Registry) (scope : DynamicScope) (dialect : Dialect)
    (refStr : String) : Option ResolvedTarget :=
  match dialect with
  | .v1 =>
    -- v1 removes bookending; accept both plain-name `"foo"` (latest spec) and `"#foo"` (v1 suite;
    -- URI-fragment form `#...` is percent-decoded per RFC 3986/3987).
    let name :=
      if refStr.startsWith "#" then Url.percentDecode (refStr.drop 1).toString
      else refStr
    match findOutermostDynamicAnchor reg scope.frames name with
    | some (res, target) =>
      some {
        schema := target.schema
        raw := target.raw
        baseUri := res.baseUri
        pointer := target.pointer
        spec := res.spec
        dynamicScope := scope.push res.baseUri res.spec
      }
    | none => none
  | .draft202012 =>
    -- Draft 2020-12: first resolve lexically; if fragment is plain-name AND initial target resource
    -- defines a matching `$dynamicAnchor` (bookend), resolve to outermost dynamic scope match.
    let resolved := Url.RFC3986.resolve scope.currentBaseUri refStr
    let (targetBase, frag?) := Url.RFC3986.splitFragment resolved
    match frag? with
    | some frag =>
      let decodedFrag := Url.percentDecode frag
      if Url.RFC3986.isPlainNameFragment decodedFrag then
        match reg.resources.get? targetBase with
        | some initRes =>
          if initRes.dynamicAnchors.contains decodedFrag then
            let searchFrames := scope.frames ++ [⟨initRes.baseUri, initRes.spec⟩]
            match findOutermostDynamicAnchor reg searchFrames decodedFrag with
            | some (res, target) =>
              some {
                schema := target.schema
                raw := target.raw
                baseUri := res.baseUri
                pointer := target.pointer
                spec := res.spec
                dynamicScope := scope.push res.baseUri res.spec
              }
            | none => reg.resolveRef scope dialect refStr
          else
            -- No bookend `$dynamicAnchor` in initial target: behave identically to `$ref`
            reg.resolveRef scope dialect refStr
        | none => none
      else
        reg.resolveRef scope dialect refStr
    | none =>
      reg.resolveRef scope dialect refStr

/--
Prepare a root schema for validation: crawl and insert it (and all embedded resources)
into `reg` under `rootUri`, returning the updated `Registry`, initial `Resource`, and
initial `DynamicScope`. Returns `none` iff `rootVal` is not a valid JSON Schema (boolean/object).
-/
def prepareRoot (reg : Registry) (rootUri : String) (defaultSpec : Specification)
    (rootVal : Value) : Option (Registry × Resource × DynamicScope) :=
  let cleanRetrieval := Url.RFC3986.normalizeBase rootUri
  match Resource.crawl cleanRetrieval defaultSpec rootVal reg.resolveSpecification with
  | none => none
  | some (mainRes, embedded) =>
    let reg' := insertCrawled reg cleanRetrieval mainRes embedded
    some (reg', mainRes, DynamicScope.singleton mainRes.baseUri mainRes.spec)

/--
Total root preparation for an already-deserialized, dialect-typed `DialectSchema`.
Cannot fail with an invalid root schema!
-/
def prepareTypedRoot (reg : Registry) (rootUri : String) (ds : DialectSchema)
    (spec : Specification := ds.specification) : Registry × Resource × DynamicScope :=
  let cleanRetrieval := Url.RFC3986.normalizeBase rootUri
  let (mainRes, embedded) := Resource.crawlTyped cleanRetrieval spec ds reg.resolveSpecification
  let reg' := insertCrawled reg cleanRetrieval mainRes embedded
  (reg', mainRes, DynamicScope.singleton mainRes.baseUri mainRes.spec)

/-- **Root Registration Invariant of `Registry.prepareTypedRoot`**:
Because `insertCrawled` always inserts `mainRes` last at `mainRes.baseUri`, `prepareTypedRoot`
unconditionally guarantees that `mainRes` is registered at `scope.currentBaseUri` with
`mainRes.schema = ds.toCore` and `mainRes.spec = reg.resolveSpecification spec (getSchemaUri? ds.toValue)`
— independent of what else is in `reg` (including `Registry.standardMetaschemas`)! -/
theorem prepareTypedRoot_registered (reg : Registry) (rootUri : String) (ds : DialectSchema)
    (spec : Specification) :
    let r := reg.prepareTypedRoot rootUri ds spec
    r.1.resources.get? r.2.2.currentBaseUri = some r.2.1 ∧
    r.2.1.baseUri = r.2.2.currentBaseUri ∧
    r.2.1.schema = ds.toCore ∧
    r.2.1.spec = reg.resolveSpecification spec (Resource.getSchemaUri? ds.toValue) := by
  dsimp only [prepareTypedRoot, insertCrawled]
  have hcb : (DynamicScope.singleton
      (Resource.crawlTyped (Url.RFC3986.normalizeBase rootUri) spec ds reg.resolveSpecification).1.baseUri
      (Resource.crawlTyped (Url.RFC3986.normalizeBase rootUri) spec ds reg.resolveSpecification).1.spec).currentBaseUri =
      (Resource.crawlTyped (Url.RFC3986.normalizeBase rootUri) spec ds reg.resolveSpecification).1.baseUri := rfl
  refine ⟨?_, hcb.symm, Resource.crawlTyped_schema _ _ _ _, Resource.crawlTyped_spec _ _ _ _⟩
  rw [hcb]
  simp [Std.HashMap.get?_eq_getElem?]

theorem resolveSpecification_none (reg : Registry) (fallback : Specification) :
    reg.resolveSpecification fallback none = fallback := rfl

theorem resolveSpecification_of_standardUri (reg : Registry) (fallback : Specification)
    {uri : String} {d : Dialect} (h : Dialect.fromStandardUri? uri = some d) :
    reg.resolveSpecification fallback (some uri) =
      { dialect := d, vocabularies := d.defaultVocabularies } := by
  simp [resolveSpecification, h]

end Registry

end Jsonschema.Referencing
