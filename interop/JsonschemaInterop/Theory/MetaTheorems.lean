module

public import Jsonschema.Data.RegexProofs
public import Jsonschema.Spec.Guarded

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing
open Jsonschema.Referencing.Metaschemas

/-!
# Official Meta-Schema Guardedness, Adequacy, Self-Validation & Dialect Separation

Proves four headline theorem families directly against the production
`Registry.standardMetaschemas`, typed dialect ASTs (`Draft202012.Schema`, `V1.Schema`),
and our formally verified Thompson NFA engine (`Jsonschema.Data.RegexProofs`):

1. **Meta-Schema Guardedness (`draft202012_metaschema_guarded`, `v1_metaschema_guarded`)**:
   Both the official Draft 2020-12 meta-schema (8 linked resources with `$ref` and
   `$dynamicRef: "#meta"`) and the official JSON Schema v1 meta-schema (with in-place
   `"$dynamicRef": "extension"` and recursive `"$dynamicRef": "meta"`) are `Guarded`
   — terminating with a definite `EvalOutcome` on **every** finite JSON `Value`.
2. **Verified Regex-to-Predicate Correspondences (via `RegexProofs.test_nfa_iff_regexMatches`)**:
   End-to-end kernel proofs (zero `native_decide`) connecting all 6 official meta-schema
   regular expressions (`$id`, `$anchor`, v1 `$id`/`$schema`, v1 Unicode `$anchor`, `^x-`,
   v1 `propertyNames`) to the exact refined-type predicates of `Draft202012.Schema` and
   `V1.Schema`.
3. **Typed-AST Meta-Schema Adequacy (`draft202012_typed_ast_adequate`, `v1_typed_ast_adequate`)**:
   Every well-typed `Draft202012.Schema` (whose `unknown` extension fields do not collide with
   the 4 deprecated Draft-07/2019-09 legacy keywords) is validated by the official Draft 2020-12
   meta-schema; every well-typed `V1.Schema` (using plain-name v1 `$dynamicRef` anchors and
   `x-*` unknown extension keys) is validated by the official JSON Schema v1 meta-schema.
4. **Official Meta-Schema Self-Validation (`draft202012_metaschema_self_validates`,
   `draft202012_all_vocab_metaschemas_validate`, `v1_metaschema_self_validates`)**:
   Immediate corollaries proving both official meta-schemas (and all 8 Draft 2020-12
   vocabulary meta-schemas) validate themselves under `Registry.standardMetaschemas`.
5. **Formal Draft 2020-12 vs JSON Schema v1 Dialect Separation Theorems**:
   Three explicit witnesses formally separating `Specification.draft202012` from
   `Specification.v1`: `$ref` targeting `$dynamicAnchor`, unbookended `$dynamicRef`,
   and custom metaschema `$vocabulary`.
-/

/-! ### Section 1: Standard Meta-Schema Registry Lookup & Kernel-Reducible Core ASTs -/

/-- Official Draft 2020-12 root meta-schema URI. -/
def draft202012MetaUri : String := "https://json-schema.org/draft/2020-12/schema"
/-- Official Draft 2020-12 core vocabulary meta-schema URI. -/
def draft202012CoreUri : String := "https://json-schema.org/draft/2020-12/meta/core"
/-- Official Draft 2020-12 applicator vocabulary meta-schema URI. -/
def draft202012ApplicatorUri : String := "https://json-schema.org/draft/2020-12/meta/applicator"
/-- Official Draft 2020-12 unevaluated vocabulary meta-schema URI. -/
def draft202012UnevaluatedUri : String := "https://json-schema.org/draft/2020-12/meta/unevaluated"
/-- Official Draft 2020-12 validation vocabulary meta-schema URI. -/
def draft202012ValidationUri : String := "https://json-schema.org/draft/2020-12/meta/validation"
/-- Official Draft 2020-12 meta-data vocabulary meta-schema URI. -/
def draft202012MetaDataUri : String := "https://json-schema.org/draft/2020-12/meta/meta-data"
/-- Official Draft 2020-12 format-annotation vocabulary meta-schema URI. -/
def draft202012FormatAnnotUri : String := "https://json-schema.org/draft/2020-12/meta/format-annotation"
/-- Official Draft 2020-12 format-assertion vocabulary meta-schema URI. -/
def draft202012FormatAssertUri : String := "https://json-schema.org/draft/2020-12/meta/format-assertion"
/-- Official Draft 2020-12 content vocabulary meta-schema URI. -/
def draft202012ContentUri : String := "https://json-schema.org/draft/2020-12/meta/content"
/-- Official JSON Schema v1 root meta-schema URI. -/
def v1MetaUri : String := "https://json-schema.org/v1/2026"

/-- Initial `EvalCtx` for validating instances against the official Draft 2020-12 meta-schema. -/
def draft202012MetaCtx : EvalCtx :=
  singletonCtx draft202012MetaUri Specification.draft202012

/-- Initial `EvalCtx` for validating instances against the official JSON Schema v1 meta-schema. -/
def v1MetaCtx : EvalCtx :=
  singletonCtx v1MetaUri Specification.v1

private theorem foldl_insert_get?_of_not_mem {α : Type}
    (entries : List (String × α)) (init : Std.HashMap String α) (u : String)
    (hnot : u ∉ entries.map Prod.fst) :
    (entries.foldl (fun m p => m.insert p.1 p.2) init).get? u = init.get? u := by
  induction entries generalizing init with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rcases hnot with ⟨hne, hnotRest⟩
    simp only [List.foldl_cons]
    rw [ih _ hnotRest]
    have hbf : (k == u) = false := beq_false_of_ne (Ne.symm hne)
    simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbf]

private theorem foldl_insert_get?_of_mem {α : Type}
    (entries : List (String × α)) (init : Std.HashMap String α)
    (hnd : (entries.map Prod.fst).Nodup) {u : String} {v : α} (hm : (u, v) ∈ entries) :
    (entries.foldl (fun m p => m.insert p.1 p.2) init).get? u = some v := by
  induction entries generalizing init with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨k, v'⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    cases hm with
    | head =>
      rw [foldl_insert_get?_of_not_mem rest _ u hnd.1]
      simp [Std.HashMap.get?_eq_getElem?]
    | tail _ hm' => exact ih _ hnd.2 hm'

private theorem standardResources_nodup : (standardResources.map Prod.fst).Nodup := by
  decide

theorem standardMetaschemas_get?_of_mem {u : String} {r : Resource}
    (hm : (u, r) ∈ standardResources) :
    Registry.standardMetaschemas.resources.get? u = some r := by
  unfold Registry.standardMetaschemas Registry.withStandardMetaschemas
  exact foldl_insert_get?_of_mem standardResources Registry.empty.resources standardResources_nodup hm

theorem stdMeta_get?_schema :
    Registry.standardMetaschemas.resources.get? draft202012MetaUri = some draft202012SchemaResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012MetaUri])

theorem stdMeta_get?_core :
    Registry.standardMetaschemas.resources.get? draft202012CoreUri = some draft202012CoreResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012CoreUri])

theorem stdMeta_get?_applicator :
    Registry.standardMetaschemas.resources.get? draft202012ApplicatorUri = some draft202012ApplicatorResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012ApplicatorUri])

theorem stdMeta_get?_unevaluated :
    Registry.standardMetaschemas.resources.get? draft202012UnevaluatedUri = some draft202012UnevaluatedResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012UnevaluatedUri])

theorem stdMeta_get?_validation :
    Registry.standardMetaschemas.resources.get? draft202012ValidationUri = some draft202012ValidationResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012ValidationUri])

theorem stdMeta_get?_metaData :
    Registry.standardMetaschemas.resources.get? draft202012MetaDataUri = some draft202012MetaDataResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012MetaDataUri])

theorem stdMeta_get?_formatAnnot :
    Registry.standardMetaschemas.resources.get? draft202012FormatAnnotUri = some draft202012FormatAnnotationResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012FormatAnnotUri])

theorem stdMeta_get?_formatAssert :
    Registry.standardMetaschemas.resources.get? draft202012FormatAssertUri = some draft202012FormatAssertionResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012FormatAssertUri])

theorem stdMeta_get?_content :
    Registry.standardMetaschemas.resources.get? draft202012ContentUri = some draft202012ContentResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, draft202012ContentUri])

theorem stdMeta_get?_v1 :
    Registry.standardMetaschemas.resources.get? v1MetaUri = some v1MetaResource :=
  standardMetaschemas_get?_of_mem (by simp [standardResources, v1MetaUri])

theorem dynamicScope_head?_push {s : DynamicScope} {f : ScopeFrame}
    (hhead : s.frames.head? = some f) (baseUri : String) (spec : Specification) :
    (s.push baseUri spec).frames.head? = some f := by
  unfold DynamicScope.push
  cases hg : s.frames.getLast? with
  | none =>
    cases hf : s.frames with
    | nil => rw [hf] at hhead; cases hhead
    | cons _ _ => rw [hf] at hg; simp at hg
  | some last =>
    dsimp only
    split
    · exact hhead
    · cases hf : s.frames with
      | nil => rw [hf] at hhead; cases hhead
      | cons hd tl => rw [hf] at hhead; simpa using hhead

theorem mkDraft202012MetaResource_dynAnchor_meta (u : String) (s : Draft202012.Schema) :
    (mkDraft202012MetaResource u s).dynamicAnchors.get? "meta" =
      some ⟨JsonPointer.empty, s.toValue, s.toCore⟩ := by
  unfold mkDraft202012MetaResource
  simp [Std.HashMap.get?_eq_getElem?]

theorem mkDraft202012MetaResource_contains_meta (u : String) (s : Draft202012.Schema) :
    (mkDraft202012MetaResource u s).dynamicAnchors.contains "meta" = true := by
  unfold mkDraft202012MetaResource
  simp

theorem v1MetaResource_dynAnchor_meta :
    v1MetaResource.dynamicAnchors.get? "meta" =
      some ⟨JsonPointer.empty, v1SchemaTyped.toValue, v1SchemaTyped.toCore⟩ := by
  unfold v1MetaResource
  have hne : ("extension" == "meta") = false := rfl
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne]
  simp

theorem v1MetaResource_dynAnchor_extension :
    v1MetaResource.dynamicAnchors.get? "extension" =
      some ⟨JsonPointer.mk ["$defs", "extension"], v1ExtensionTyped.toValue, v1ExtensionTyped.toCore⟩ := by
  unfold v1MetaResource
  simp [Std.HashMap.get?_eq_getElem?]

theorem findOutermost_cons_some {reg : Registry} {f : ScopeFrame} {rest : List ScopeFrame}
    {name : String} {res : Resource} {tgt : AnchorTarget}
    (hget : reg.resources.get? f.baseUri = some res)
    (hanc : res.dynamicAnchors.get? name = some tgt) :
    Registry.findOutermostDynamicAnchor reg (f :: rest) name = some (res, tgt) := by
  unfold Registry.findOutermostDynamicAnchor
  rw [List.findSome?_cons, hget]
  dsimp only
  rw [hanc]
  rfl

/-! #### Fuel-Indexed Structural Lowerers (Kernel-Reducible by `decide`) -/

/-- Structurally recursive fuel-indexed lowerer matching `Draft202012.Schema.toCore`
(reduces purely in Lean's kernel without `WellFounded.fix`). -/
def d2020ToCoreFuel : Nat → Draft202012.Schema → Schema
  | 0, _ => .bool true
  | _, .bool b => .bool b
  | n + 1, .obj o =>
    .obj {
      id := o.id.map (·.raw)
      schemaUri := o.schemaUri.map (·.raw)
      anchor := o.anchor.map (·.name)
      dynamicAnchor := o.dynamicAnchor.map (·.name)
      ref := o.ref.map (·.raw)
      dynamicRef := o.dynamicRef.map (·.raw)
      defs := (o.defs.map (List.map fun p => (p.1, d2020ToCoreFuel n p.2))).getD []
      vocabulary := o.vocabulary.map (List.map fun (u, b) => (u.raw, b))
      comment := o.comment
      allOf := o.allOf.map (fun nel => nel.toList.map (d2020ToCoreFuel n))
      anyOf := o.anyOf.map (fun nel => nel.toList.map (d2020ToCoreFuel n))
      oneOf := o.oneOf.map (fun nel => nel.toList.map (d2020ToCoreFuel n))
      «not» := o.«not».map (d2020ToCoreFuel n)
      «if» := o.«if».map (d2020ToCoreFuel n)
      «then» := o.«then».map (d2020ToCoreFuel n)
      «else» := o.«else».map (d2020ToCoreFuel n)
      dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, d2020ToCoreFuel n p.2))
      prefixItems := o.prefixItems.map (fun nel => nel.toList.map (d2020ToCoreFuel n))
      items := o.items.map (d2020ToCoreFuel n)
      contains := o.contains.map (d2020ToCoreFuel n)
      maxContains := o.maxContains
      minContains := o.minContains
      properties := o.properties.map (List.map fun p => (p.1, d2020ToCoreFuel n p.2))
      patternProperties := o.patternProperties.map (List.map fun p => (p.1.source, d2020ToCoreFuel n p.2))
      additionalProperties := o.additionalProperties.map (d2020ToCoreFuel n)
      propertyNames := o.propertyNames.map (d2020ToCoreFuel n)
      unevaluatedItems := o.unevaluatedItems.map (d2020ToCoreFuel n)
      unevaluatedProperties := o.unevaluatedProperties.map (d2020ToCoreFuel n)
      «type» := o.«type».map TypeConstraint.toList
      «enum» := o.«enum»
      «const» := o.«const»
      multipleOf := o.multipleOf.map (·.val)
      maximum := o.maximum
      exclusiveMaximum := o.exclusiveMaximum
      minimum := o.minimum
      exclusiveMinimum := o.exclusiveMinimum
      maxLength := o.maxLength
      minLength := o.minLength
      pattern := o.pattern.map (·.source)
      maxItems := o.maxItems
      minItems := o.minItems
      uniqueItems := o.uniqueItems
      maxProperties := o.maxProperties
      minProperties := o.minProperties
      required := o.required.map (·.items)
      dependentRequired := o.dependentRequired.map (List.map fun (k, u) => (k, u.items))
      format := o.format
      contentEncoding := o.contentEncoding
      contentMediaType := o.contentMediaType
      contentSchema := none
      title := o.title
      description := o.description
      default := o.default
      deprecated := o.deprecated
      readOnly := o.readOnly
      writeOnly := o.writeOnly
      examples := o.examples
      unknown := o.unknown.entries
    }

/-- Structurally recursive fuel-indexed lowerer matching `V1.Schema.toCore`. -/
def v1ToCoreFuel : Nat → V1.Schema → Schema
  | 0, _ => .bool true
  | _, .bool b => .bool b
  | n + 1, .obj o =>
    .obj {
      id := o.id.map (·.raw)
      schemaUri := o.schemaUri.map (·.raw)
      anchor := o.anchor.map (·.name)
      dynamicAnchor := o.dynamicAnchor.map (·.name)
      ref := o.ref.map (·.raw)
      dynamicRef := o.dynamicRef.map V1DynamicRef.toString
      defs := (o.defs.map (List.map fun p => (p.1, v1ToCoreFuel n p.2))).getD []
      vocabulary := none
      comment := o.comment
      allOf := o.allOf.map (fun nel => nel.toList.map (v1ToCoreFuel n))
      anyOf := o.anyOf.map (fun nel => nel.toList.map (v1ToCoreFuel n))
      oneOf := o.oneOf.map (fun nel => nel.toList.map (v1ToCoreFuel n))
      «not» := o.«not».map (v1ToCoreFuel n)
      «if» := o.«if».map (v1ToCoreFuel n)
      «then» := o.«then».map (v1ToCoreFuel n)
      «else» := o.«else».map (v1ToCoreFuel n)
      dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, v1ToCoreFuel n p.2))
      prefixItems := o.prefixItems.map (fun nel => nel.toList.map (v1ToCoreFuel n))
      items := o.items.map (v1ToCoreFuel n)
      contains := o.contains.map (v1ToCoreFuel n)
      maxContains := o.maxContains
      minContains := o.minContains
      properties := o.properties.map (List.map fun p => (p.1, v1ToCoreFuel n p.2))
      patternProperties := o.patternProperties.map (List.map fun p => (p.1.source, v1ToCoreFuel n p.2))
      additionalProperties := o.additionalProperties.map (v1ToCoreFuel n)
      propertyNames := o.propertyNames.map (v1ToCoreFuel n)
      unevaluatedItems := o.unevaluatedItems.map (v1ToCoreFuel n)
      unevaluatedProperties := o.unevaluatedProperties.map (v1ToCoreFuel n)
      «type» := o.«type».map TypeConstraint.toList
      «enum» := o.«enum»
      «const» := o.«const»
      multipleOf := o.multipleOf.map (·.val)
      maximum := o.maximum
      exclusiveMaximum := o.exclusiveMaximum
      minimum := o.minimum
      exclusiveMinimum := o.exclusiveMinimum
      maxLength := o.maxLength
      minLength := o.minLength
      pattern := o.pattern.map (·.source)
      maxItems := o.maxItems
      minItems := o.minItems
      uniqueItems := o.uniqueItems
      maxProperties := o.maxProperties
      minProperties := o.minProperties
      required := o.required.map (·.items)
      dependentRequired := o.dependentRequired.map (List.map fun (k, u) => (k, u.items))
      format := o.format
      contentEncoding := o.contentEncoding
      contentMediaType := o.contentMediaType
      contentSchema := none
      title := o.title
      description := o.description
      default := o.default
      deprecated := o.deprecated
      readOnly := o.readOnly
      writeOnly := o.writeOnly
      examples := o.examples
      unknown := o.unknown.entries
    }

/-- Kernel-reducible core `Schema` of the official Draft 2020-12 root meta-schema. -/
def d2020SchemaCore : Schema := d2020ToCoreFuel 6 draft202012SchemaTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 core vocabulary meta-schema. -/
def d2020CoreCore : Schema := d2020ToCoreFuel 6 draft202012CoreTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 applicator vocabulary meta-schema. -/
def d2020ApplicatorCore : Schema := d2020ToCoreFuel 6 draft202012ApplicatorTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 unevaluated vocabulary meta-schema. -/
def d2020UnevaluatedCore : Schema := d2020ToCoreFuel 6 draft202012UnevaluatedTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 validation vocabulary meta-schema. -/
def d2020ValidationCore : Schema := d2020ToCoreFuel 6 draft202012ValidationTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 meta-data vocabulary meta-schema. -/
def d2020MetaDataCore : Schema := d2020ToCoreFuel 6 draft202012MetaDataTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 format-annotation vocabulary meta-schema. -/
def d2020FormatAnnotCore : Schema := d2020ToCoreFuel 6 draft202012FormatAnnotationTyped
/-- Kernel-reducible core `Schema` of the official Draft 2020-12 content vocabulary meta-schema. -/
def d2020ContentCore : Schema := d2020ToCoreFuel 6 draft202012ContentTyped
/-- Kernel-reducible core `Schema` of the official JSON Schema v1 root meta-schema. -/
def v1SchemaCore : Schema := v1ToCoreFuel 6 v1SchemaTyped
/-- Kernel-reducible core `Schema` of the official JSON Schema v1 `$defs/extension` subschema. -/
def v1ExtensionCore : Schema := v1ToCoreFuel 6 v1ExtensionTyped

theorem d2020Schema_toCore_eq : draft202012SchemaTyped.toCore = d2020SchemaCore := by
  simp only [d2020SchemaCore, draft202012SchemaTyped, d2020Ref, d2020DynMeta,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map, NonEmptyList.toList]

theorem d2020Core_toCore_eq : draft202012CoreTyped.toCore = d2020CoreCore := by
  simp only [d2020CoreCore, draft202012CoreTyped, d2020Ref, d2020DynMeta, d2020Type,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map]

theorem d2020Applicator_toCore_eq : draft202012ApplicatorTyped.toCore = d2020ApplicatorCore := by
  simp only [d2020ApplicatorCore, draft202012ApplicatorTyped, d2020Ref, d2020DynMeta,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map]

theorem d2020Unevaluated_toCore_eq : draft202012UnevaluatedTyped.toCore = d2020UnevaluatedCore := by
  simp only [d2020UnevaluatedCore, draft202012UnevaluatedTyped, d2020DynMeta,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map]

theorem d2020Validation_toCore_eq : draft202012ValidationTyped.toCore = d2020ValidationCore := by
  simp only [d2020ValidationCore, draft202012ValidationTyped, d2020Ref, d2020Type,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj, Draft202012.Schema.toCore_bool,
    d2020ToCoreFuel, Option.map, List.map, NonEmptyList.toList]

theorem d2020MetaData_toCore_eq : draft202012MetaDataTyped.toCore = d2020MetaDataCore := by
  simp only [d2020MetaDataCore, draft202012MetaDataTyped, d2020Type,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj, Draft202012.Schema.toCore_bool,
    d2020ToCoreFuel, Option.map, List.map]

theorem d2020FormatAnnot_toCore_eq : draft202012FormatAnnotationTyped.toCore = d2020FormatAnnotCore := by
  simp only [d2020FormatAnnotCore, draft202012FormatAnnotationTyped, d2020Type,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map]

theorem d2020Content_toCore_eq : draft202012ContentTyped.toCore = d2020ContentCore := by
  simp only [d2020ContentCore, draft202012ContentTyped, d2020DynMeta, d2020Type,
    Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
    d2020ToCoreFuel, Option.map, List.map]

theorem v1Schema_toCore_eq : v1SchemaTyped.toCore = v1SchemaCore := by
  simp only [v1SchemaCore, v1SchemaTyped, v1ExtensionTyped, v1Ref, v1DynMeta, v1Type,
    V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj, V1.Schema.toCore_bool,
    v1ToCoreFuel, Option.map, List.map, NonEmptyList.toList]

theorem v1Extension_toCore_eq : v1ExtensionTyped.toCore = v1ExtensionCore := by
  simp only [v1ExtensionCore, v1ExtensionTyped,
    V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj, v1ToCoreFuel, Option.map]

/-- Concrete core `Schema` leaf targets reached via `$defs` / cross-resource pointer `$ref`s. -/
def d2020AnchorStringCore : Schema :=
  .obj { «type» := some [.string], pattern := some draft202012AnchorPattern }

/-- Core `Schema` for Draft 2020-12 `$defs/uriString`. -/
def d2020UriStringCore : Schema :=
  .obj { «type» := some [.string], format := some "uri" }

/-- Core `Schema` for Draft 2020-12 `$defs/uriReferenceString`. -/
def d2020UriRefStringCore : Schema :=
  .obj { «type» := some [.string], format := some "uri-reference" }

/-- Core `Schema` for Draft 2020-12 `$defs/schemaArray`. -/
def d2020SchemaArrayCore : Schema :=
  .obj { «type» := some [.array], minItems := some 1, items := some (.obj { dynamicRef := some "#meta" }) }

/-- Core `Schema` for Draft 2020-12 `$defs/nonNegativeInteger`. -/
def d2020NonNegIntCore : Schema :=
  .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 0) }

/-- Core `Schema` for Draft 2020-12 `$defs/nonNegativeIntegerDefault0`. -/
def d2020NonNegIntDef0Core : Schema :=
  .obj { ref := some "#/$defs/nonNegativeInteger", default := some (.num (Decimal.ofInt 0)) }

/-- Core `Schema` for Draft 2020-12 `$defs/simpleTypes`. -/
def d2020SimpleTypesCore : Schema :=
  .obj { «enum» := some [.str "array", .str "boolean", .str "integer", .str "null",
                         .str "number", .str "object", .str "string"] }

/-- Core `Schema` for Draft 2020-12 `$defs/stringArray`. -/
def d2020StringArrayCore : Schema :=
  .obj { «type» := some [.array], items := some (.obj { «type» := some [.string] }),
         uniqueItems := some true, default := some (.arr []) }

theorem draft202012AnchorRegex_source :
    draft202012AnchorRegex.source = draft202012AnchorPattern :=
  RegexPattern.ofValid_source _ _

theorem draft202012IdRegex_source :
    draft202012IdRegex.source = draft202012IdPattern :=
  RegexPattern.ofValid_source _ _

theorem v1NoFragmentRegex_source :
    v1NoFragmentRegex.source = v1NoFragmentPattern :=
  RegexPattern.ofValid_source _ _

theorem v1ExtensionPrefixRegex_source :
    v1ExtensionPrefixRegex.source = v1ExtensionPrefixPattern :=
  RegexPattern.ofValid_source _ _

theorem v1PropertyNamesRegex_source :
    v1PropertyNamesRegex.source = v1PropertyNamesPattern :=
  RegexPattern.ofValid_source _ _

theorem v1AnchorRegex_source :
    v1AnchorRegex.source = v1AnchorPattern :=
  RegexPattern.ofValid_source _ _

theorem fromValue_d2020AnchorString :
    Schema.fromValueForDialect? .draft202012
      (.obj [("type", .str "string"), ("pattern", .str draft202012AnchorPattern)]) =
      some d2020AnchorStringCore := by
  rw [Schema.fromValueForDialect?]; rfl

theorem fromValue_d2020UriRefString :
    Schema.fromValueForDialect? .draft202012
      (.obj [("type", .str "string"), ("format", .str "uri-reference")]) =
      some d2020UriRefStringCore := by
  rw [Schema.fromValueForDialect?]; rfl

theorem fromValue_d2020StringArray :
    Schema.fromValueForDialect? .draft202012
      (.obj [("items", .obj [("type", .str "string")]), ("type", .str "array"),
             ("uniqueItems", .bool true), ("default", .arr [])]) =
      some d2020StringArrayCore := by
  rw [Schema.fromValueForDialect?]
  have hstr : Schema.fromValueForDialect? .draft202012 (.obj [("type", .str "string")]) false =
      some (.obj { «type» := some [.string] }) := by
    rw [Schema.fromValueForDialect?]; rfl
  change some (Schema.obj {
    items := Schema.fromValueForDialect? .draft202012 (.obj [("type", .str "string")]) false
    «type» := some [.array]
    uniqueItems := some true
    default := some (.arr [])
  }) = some d2020StringArrayCore
  rw [hstr]; rfl

/-! ### Section 2: Theorem 4A — Official Meta-Schema Guardedness (Draft 2020-12 & v1) -/

/-- Exact reference map for all `$ref`s occurring in the official Draft 2020-12 meta-schema family. -/
def d2020MetaRefMap (curUri refStr : String) : Option (String × Schema) :=
  if curUri == draft202012MetaUri then
    match refStr with
    | "meta/core" => some (draft202012CoreUri, d2020CoreCore)
    | "meta/applicator" => some (draft202012ApplicatorUri, d2020ApplicatorCore)
    | "meta/unevaluated" => some (draft202012UnevaluatedUri, d2020UnevaluatedCore)
    | "meta/validation" => some (draft202012ValidationUri, d2020ValidationCore)
    | "meta/meta-data" => some (draft202012MetaDataUri, d2020MetaDataCore)
    | "meta/format-annotation" => some (draft202012FormatAnnotUri, d2020FormatAnnotCore)
    | "meta/content" => some (draft202012ContentUri, d2020ContentCore)
    | "meta/core#/$defs/anchorString" => some (draft202012CoreUri, d2020AnchorStringCore)
    | "meta/core#/$defs/uriReferenceString" => some (draft202012CoreUri, d2020UriRefStringCore)
    | "meta/validation#/$defs/stringArray" => some (draft202012ValidationUri, d2020StringArrayCore)
    | _ => none
  else if curUri == draft202012CoreUri then
    match refStr with
    | "#/$defs/anchorString" => some (draft202012CoreUri, d2020AnchorStringCore)
    | "#/$defs/uriString" => some (draft202012CoreUri, d2020UriStringCore)
    | "#/$defs/uriReferenceString" => some (draft202012CoreUri, d2020UriRefStringCore)
    | _ => none
  else if curUri == draft202012ApplicatorUri then
    match refStr with
    | "#/$defs/schemaArray" => some (draft202012ApplicatorUri, d2020SchemaArrayCore)
    | _ => none
  else if curUri == draft202012ValidationUri then
    match refStr with
    | "#/$defs/nonNegativeInteger" => some (draft202012ValidationUri, d2020NonNegIntCore)
    | "#/$defs/nonNegativeIntegerDefault0" => some (draft202012ValidationUri, d2020NonNegIntDef0Core)
    | "#/$defs/simpleTypes" => some (draft202012ValidationUri, d2020SimpleTypesCore)
    | "#/$defs/stringArray" => some (draft202012ValidationUri, d2020StringArrayCore)
    | _ => none
  else none

/-- Exact `$dynamicRef` target map for the official Draft 2020-12 meta-schema family. -/
def d2020MetaDynMap (curUri drefStr : String) : List (String × Schema) :=
  if drefStr == "#meta" &&
     [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
      draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
      draft202012FormatAnnotUri, draft202012ContentUri].contains curUri then
    [(draft202012MetaUri, d2020SchemaCore)]
  else []

/-- All `(baseUri, schema)` entries closed under Draft 2020-12 meta-schema `$ref` and `$dynamicRef`. -/
def d2020MetaEntries : List (String × Schema) :=
  [ (draft202012MetaUri, d2020SchemaCore)
  , (draft202012CoreUri, d2020CoreCore)
  , (draft202012ApplicatorUri, d2020ApplicatorCore)
  , (draft202012UnevaluatedUri, d2020UnevaluatedCore)
  , (draft202012ValidationUri, d2020ValidationCore)
  , (draft202012MetaDataUri, d2020MetaDataCore)
  , (draft202012FormatAnnotUri, d2020FormatAnnotCore)
  , (draft202012ContentUri, d2020ContentCore)
  , (draft202012CoreUri, d2020AnchorStringCore)
  , (draft202012CoreUri, d2020UriStringCore)
  , (draft202012CoreUri, d2020UriRefStringCore)
  , (draft202012ApplicatorUri, d2020SchemaArrayCore)
  , (draft202012ValidationUri, d2020NonNegIntCore)
  , (draft202012ValidationUri, d2020NonNegIntDef0Core)
  , (draft202012ValidationUri, d2020SimpleTypesCore)
  , (draft202012ValidationUri, d2020StringArrayCore)
  ]

/-- Decidable verification that every in-place chain in the entire Draft 2020-12 meta-schema
family terminates within `D = 5` steps. -/
theorem d2020Meta_isGuarded :
    isMultiResourceDynGuarded d2020MetaRefMap d2020MetaDynMap 5 d2020MetaEntries = true := by
  decide

theorem resolveRef_d2020_cross_root (refStr targetUri : String) {targetRes : Resource}
    {targetCore : Schema} {scope : DynamicScope}
    (hcur : scope.currentBaseUri = draft202012MetaUri)
    (hget : Registry.standardMetaschemas.resources.get? targetUri = some targetRes)
    (hnoHash : (refStr == "#") = false) (hnoDef : Registry.parseSimpleDefRef refStr = none)
    (hsplit : Url.RFC3986.splitFragment (Url.RFC3986.resolve draft202012MetaUri refStr) = (targetUri, none))
    (hbase : targetRes.baseUri = targetUri) (hspec : targetRes.spec = Specification.draft202012)
    (hsch : targetRes.schema = targetCore) :
    ∃ t, Registry.standardMetaschemas.resolveRef scope .draft202012 refStr = some t ∧
      t.schema = targetCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = targetUri ∧
      t.dynamicScope = scope.push targetUri Specification.draft202012 := by
  refine ⟨{ schema := targetCore, raw := targetRes.contents, baseUri := targetUri,
            pointer := JsonPointer.empty, spec := Specification.draft202012,
            dynamicScope := scope.push targetUri Specification.draft202012 }, ?_, rfl, rfl,
          DynamicScope.currentBaseUri_push scope targetUri Specification.draft202012, rfl⟩
  unfold Registry.resolveRef Registry.resolveRefGeneral
  simp only [hnoHash, Bool.false_eq_true, ↓reduceIte, hnoDef, hcur, hsplit, hget, hbase, hspec, hsch]

theorem resolveRef_d2020_localDef (curUri refStr defName : String) (target : Schema)
    {res : Resource} {scope : DynamicScope}
    (hcur : scope.currentBaseUri = curUri)
    (hget : Registry.standardMetaschemas.resources.get? curUri = some res)
    (hnoHash : (refStr == "#") = false)
    (hdef : Registry.parseSimpleDefRef refStr = some defName)
    (hbase : res.baseUri = curUri) (hspec : res.spec = Specification.draft202012)
    (hfind : (match res.schema with
      | .obj o =>
        match o.defs.find? (fun p => p.1 == defName) with
        | some (_, sub) => if (match sub with | .obj so => so.id.isNone | .bool _ => true) then some sub else none
        | none => none
      | .bool _ => none) = some target) :
    ∃ t, Registry.standardMetaschemas.resolveRef scope .draft202012 refStr = some t ∧
      t.schema = target ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = curUri ∧
      t.dynamicScope = scope.push curUri Specification.draft202012 := by
  unfold Registry.resolveRef
  simp only [hnoHash, Bool.false_eq_true, ↓reduceIte, hdef, hcur, hget]
  cases hsch : res.schema with
  | bool _ => rw [hsch] at hfind; cases hfind
  | obj o =>
    rw [hsch] at hfind
    dsimp only at hfind ⊢
    cases hf : o.defs.find? (fun p => p.1 == defName) with
    | none => rw [hf] at hfind; cases hfind
    | some pair =>
      rcases pair with ⟨k, sub⟩
      rw [hf] at hfind
      dsimp only at hfind ⊢
      cases sub with
      | bool b =>
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        simp only [↓reduceIte, hbase, hspec]
        exact ⟨_, rfl, rfl, rfl, DynamicScope.currentBaseUri_push scope curUri Specification.draft202012, rfl⟩
      | obj so =>
        cases hnid : so.id.isNone with
        | false => simp [hnid] at hfind
        | true =>
          simp only [hnid, ↓reduceIte, Option.some.injEq] at hfind
          subst hfind
          simp only [hnid, ↓reduceIte, hbase, hspec]
          exact ⟨_, rfl, rfl, rfl, DynamicScope.currentBaseUri_push scope curUri Specification.draft202012, rfl⟩

theorem lookupField_emitOptFields_cons_ne {k k' : String} {ov : Option Value}
    {rest : List (String × Option Value)} {extra : List (String × Value)} (hne : k' ≠ k) :
    Value.lookupField (emitOptFields ((k', ov) :: rest) ++ extra) k =
      Value.lookupField (emitOptFields rest ++ extra) k := by
  cases ov with
  | none => rfl
  | some v => exact Value.lookupField_cons_of_ne hne

theorem lookupField_emitOptFields_cons_some_eq {k : String} {v : Value}
    {rest : List (String × Option Value)} {extra : List (String × Value)} :
    Value.lookupField (emitOptFields ((k, some v) :: rest) ++ extra) k = some v := by
  simp [emitOptFields, Value.lookupField]

theorem d2020_lookupField_defs_some (o : Draft202012.SchemaObj) {ps : List (String × Draft202012.Schema)}
    (h : o.defs = some ps) :
    Value.lookupField (emitOptFields (Draft202012.Schema.toValueFields o) ++ o.unknown.entries) "$defs" =
      some (.obj (ps.map fun p => (p.1, p.2.toValue))) := by
  unfold Draft202012.Schema.toValueFields
  rw [lookupField_emitOptFields_cons_ne (by decide),
      lookupField_emitOptFields_cons_ne (by decide),
      lookupField_emitOptFields_cons_ne (by decide),
      lookupField_emitOptFields_cons_ne (by decide),
      lookupField_emitOptFields_cons_ne (by decide),
      lookupField_emitOptFields_cons_ne (by decide), h]
  exact lookupField_emitOptFields_cons_some_eq

theorem lookupField_core_defs_anchorString :
    ∃ fs dfs, draft202012CoreResource.contents = .obj fs ∧
      Value.lookupField fs "$defs" = some (.obj dfs) ∧
      Value.lookupField dfs "anchorString" =
        some (.obj [("type", .str "string"), ("pattern", .str draft202012AnchorPattern)]) := by
  change ∃ fs dfs, draft202012CoreTyped.toValue = .obj fs ∧ _
  unfold draft202012CoreTyped
  rw [Draft202012.Schema.toValue_obj_unfold]
  refine ⟨_, _, rfl, d2020_lookupField_defs_some _ rfl, ?_⟩
  simp only [List.map, Value.lookupField, Draft202012.Schema.toValue_obj_unfold,
    Draft202012.Schema.toValueFields, Option.map, emitOptFields, draft202012AnchorRegex_source,
    RegexPattern.toValue, TypeConstraint.toValue, SimpleType.toString]
  rfl

theorem lookupField_core_defs_uriRefString :
    ∃ fs dfs, draft202012CoreResource.contents = .obj fs ∧
      Value.lookupField fs "$defs" = some (.obj dfs) ∧
      Value.lookupField dfs "uriReferenceString" =
        some (.obj [("type", .str "string"), ("format", .str "uri-reference")]) := by
  change ∃ fs dfs, draft202012CoreTyped.toValue = .obj fs ∧ _
  unfold draft202012CoreTyped
  rw [Draft202012.Schema.toValue_obj_unfold]
  refine ⟨_, _, rfl, d2020_lookupField_defs_some _ rfl, ?_⟩
  simp only [List.map, Value.lookupField, Draft202012.Schema.toValue_obj_unfold,
    Draft202012.Schema.toValueFields, Option.map, emitOptFields,
    TypeConstraint.toValue, SimpleType.toString]
  rfl

theorem lookupField_validation_defs_stringArray :
    ∃ fs dfs, draft202012ValidationResource.contents = .obj fs ∧
      Value.lookupField fs "$defs" = some (.obj dfs) ∧
      Value.lookupField dfs "stringArray" =
        some (.obj [("items", .obj [("type", .str "string")]), ("type", .str "array"),
                    ("uniqueItems", .bool true), ("default", .arr [])]) := by
  change ∃ fs dfs, draft202012ValidationTyped.toValue = .obj fs ∧ _
  unfold draft202012ValidationTyped
  rw [Draft202012.Schema.toValue_obj_unfold]
  refine ⟨_, _, rfl, d2020_lookupField_defs_some _ rfl, ?_⟩
  simp only [List.map]
  rw [Value.lookupField_cons_of_ne (by decide),
      Value.lookupField_cons_of_ne (by decide),
      Value.lookupField_cons_of_ne (by decide)]
  simp only [Value.lookupField, d2020Type, Draft202012.Schema.toValue_obj_unfold,
    Draft202012.Schema.toValueFields, Option.map, emitOptFields,
    TypeConstraint.toValue, SimpleType.toString]
  rfl

theorem resolveRef_d2020_walkDef {reg : Registry} (refStr targetUri frag defName : String)
    {targetRes : Resource} {targetVal : Value} {targetSchema : Schema} {scope : DynamicScope}
    (hcur : scope.currentBaseUri = draft202012MetaUri)
    (hget : reg.resources.get? targetUri = some targetRes)
    (hnoHash : (refStr == "#") = false)
    (hnoDef : Registry.parseSimpleDefRef refStr = none)
    (hsplit : Url.RFC3986.splitFragment (Url.RFC3986.resolve draft202012MetaUri refStr) = (targetUri, some frag))
    (hstarts : frag.startsWith "/" = true)
    (hptr : JsonPointer.fromUriFragment frag = .ok ⟨["$defs", defName]⟩)
    (hbase : targetRes.baseUri = targetUri)
    (hspec : targetRes.spec = Specification.draft202012)
    (hdefs : ∃ fs dfs, targetRes.contents = .obj fs ∧
      Value.lookupField fs "$defs" = some (.obj dfs) ∧
      Value.lookupField dfs defName = some targetVal)
    (hnoId : Resource.getId? targetVal = none)
    (hparse : Schema.fromValueForDialect? .draft202012 targetVal = some targetSchema) :
    ∃ t, reg.resolveRef scope .draft202012 refStr = some t ∧
      t.schema = targetSchema ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = targetUri ∧
      t.dynamicScope = scope.push targetUri Specification.draft202012 := by
  have hfragNe : frag ≠ "" := by
    intro h; rw [h, String.startsWith_string_iff] at hstarts
    rcases hstarts with ⟨_, ht⟩; cases ht
  rcases hdefs with ⟨fs, dfs, hcont, hlk1, hlk2⟩
  unfold Registry.resolveRef Registry.resolveRefGeneral
  simp only [hnoHash, Bool.false_eq_true, ↓reduceIte, hnoDef, hcur, hsplit, hget,
    hstarts, Bool.true_or, hptr]
  unfold Registry.walkPointer
  rw [hcont, hbase, hspec]
  rw [Registry.walkPointer.go.eq_def]
  simp only [JsonPointer.empty, List.isEmpty_nil, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hlk1, JsonPointer.push, List.nil_append]
  have hnotS : Resource.singleSubschemaKeywords.contains "$defs" = false := rfl
  have hnotA : Resource.arraySubschemaKeywords.contains "$defs" = false := rfl
  have hisO : Resource.isObjectSubschemaKeyword Specification.draft202012.dialect "$defs" = true := rfl
  simp only [hnotS, hnotA, hisO, Bool.false_eq_true, ↓reduceIte]
  rw [Registry.walkPointer.go.eq_def]
  simp only [hlk2, JsonPointer.push]
  have hne : (Registry.SubschemaStepKind.mapOfSchemas == Registry.SubschemaStepKind.schema) = false := rfl
  simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [Registry.walkPointer.go.eq_def]
  simp only [hnoId, ite_self, List.cons_append, List.nil_append]
  have hfin : (match Schema.fromValueForDialect? Specification.draft202012.dialect targetVal with
      | some sch => some ({
          schema := sch, raw := targetVal, baseUri := targetUri,
          pointer := ⟨["$defs", defName]⟩, spec := Specification.draft202012,
          dynamicScope := scope.push targetUri Specification.draft202012 } : ResolvedTarget)
      | none => none) =
      some {
        schema := targetSchema, raw := targetVal, baseUri := targetUri,
        pointer := ⟨["$defs", defName]⟩, spec := Specification.draft202012,
        dynamicScope := scope.push targetUri Specification.draft202012 } := by
    change (match Schema.fromValueForDialect? .draft202012 targetVal with
      | some sch => some ({
          schema := sch, raw := targetVal, baseUri := targetUri,
          pointer := ⟨["$defs", defName]⟩, spec := Specification.draft202012,
          dynamicScope := scope.push targetUri Specification.draft202012 } : ResolvedTarget)
      | none => none) = _
    rw [hparse]
  exact ⟨_, hfin, rfl, rfl, DynamicScope.currentBaseUri_push scope targetUri Specification.draft202012, rfl⟩

/-- The `GuardedInvariant` underlying `draft202012_metaschema_guarded` (depth bound `D = 5`). -/
def draft202012MetaGuardedInvariant :
    GuardedInvariant Registry.standardMetaschemas 5 := by
  let ScopeInv : DynamicScope → Prop :=
    fun sc => sc.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩
  refine GuardedInvariant.of_multiResourceDyn (spec := Specification.draft202012)
    (entries := d2020MetaEntries) d2020MetaRefMap d2020MetaDynMap ScopeInv 5 ?_ ?_ d2020Meta_isGuarded
  -- 1. All `$ref` transitions in `d2020MetaRefMap`
  · intro curUri refStr nextUri target hlk
    unfold d2020MetaRefMap at hlk
    by_cases h1 : (curUri == draft202012MetaUri) = true
    · simp only [h1, ↓reduceIte] at hlk
      have hcurEq : curUri = draft202012MetaUri := beq_iff_eq.mp h1
      subst hcurEq
      split at hlk
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/core" draft202012CoreUri hcb stdMeta_get?_core (by decide) (by decide) (by decide) rfl rfl d2020Core_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/applicator" draft202012ApplicatorUri hcb stdMeta_get?_applicator (by decide) (by decide) (by decide) rfl rfl d2020Applicator_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/unevaluated" draft202012UnevaluatedUri hcb stdMeta_get?_unevaluated (by decide) (by decide) (by decide) rfl rfl d2020Unevaluated_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/validation" draft202012ValidationUri hcb stdMeta_get?_validation (by decide) (by decide) (by decide) rfl rfl d2020Validation_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/meta-data" draft202012MetaDataUri hcb stdMeta_get?_metaData (by decide) (by decide) (by decide) rfl rfl d2020MetaData_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/format-annotation" draft202012FormatAnnotUri hcb stdMeta_get?_formatAnnot (by decide) (by decide) (by decide) rfl rfl d2020FormatAnnot_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_cross_root "meta/content" draft202012ContentUri hcb stdMeta_get?_content (by decide) (by decide) (by decide) rfl rfl d2020Content_toCore_eq with
          ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_walkDef "meta/core#/$defs/anchorString" draft202012CoreUri "/$defs/anchorString" "anchorString" hcb stdMeta_get?_core
            (by decide) (by decide) (by decide)
            (by rw [String.startsWith_string_iff]; exact ⟨"$defs/anchorString".toList, rfl⟩) rfl
            rfl rfl lookupField_core_defs_anchorString rfl fromValue_d2020AnchorString with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_walkDef "meta/core#/$defs/uriReferenceString" draft202012CoreUri "/$defs/uriReferenceString" "uriReferenceString" hcb stdMeta_get?_core
            (by decide) (by decide) (by decide)
            (by rw [String.startsWith_string_iff]; exact ⟨"$defs/uriReferenceString".toList, rfl⟩) rfl
            rfl rfl lookupField_core_defs_uriRefString rfl fromValue_d2020UriRefString with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_d2020_walkDef "meta/validation#/$defs/stringArray" draft202012ValidationUri "/$defs/stringArray" "stringArray" hcb stdMeta_get?_validation
            (by decide) (by decide) (by decide)
            (by rw [String.startsWith_string_iff]; exact ⟨"$defs/stringArray".toList, rfl⟩) rfl
            rfl rfl lookupField_validation_defs_stringArray rfl fromValue_d2020StringArray with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · cases hlk
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlk
      by_cases h2 : (curUri == draft202012CoreUri) = true
      · simp only [h2, ↓reduceIte] at hlk
        have hcurEq : curUri = draft202012CoreUri := beq_iff_eq.mp h2; subst hcurEq
        split at hlk
        · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
          rcases resolveRef_d2020_localDef draft202012CoreUri "#/$defs/anchorString" "anchorString" d2020AnchorStringCore hcb stdMeta_get?_core (by decide) (by decide) rfl rfl (by
            change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
            rw [d2020Core_toCore_eq]
            simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020AnchorStringCore,
              draft202012AnchorRegex_source, Option.map, List.map, Option.getD, List.find?,
              TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
          exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
        · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
          rcases resolveRef_d2020_localDef draft202012CoreUri "#/$defs/uriString" "uriString" d2020UriStringCore hcb stdMeta_get?_core (by decide) (by decide) rfl rfl (by
            change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
            rw [d2020Core_toCore_eq]
            simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020UriStringCore,
              Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
          exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
        · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
          rcases resolveRef_d2020_localDef draft202012CoreUri "#/$defs/uriReferenceString" "uriReferenceString" d2020UriRefStringCore hcb stdMeta_get?_core (by decide) (by decide) rfl rfl (by
            change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
            rw [d2020Core_toCore_eq]
            simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020UriRefStringCore,
              Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
          exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
        · cases hlk
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hlk
        by_cases h3 : (curUri == draft202012ApplicatorUri) = true
        · simp only [h3, ↓reduceIte] at hlk
          have hcurEq : curUri = draft202012ApplicatorUri := beq_iff_eq.mp h3; subst hcurEq
          split at hlk
          · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
            rcases resolveRef_d2020_localDef draft202012ApplicatorUri "#/$defs/schemaArray" "schemaArray" d2020SchemaArrayCore hcb stdMeta_get?_applicator (by decide) (by decide) rfl rfl (by
              change (match draft202012ApplicatorTyped.toCore with | .obj o => _ | .bool _ => none) = _
              rw [d2020Applicator_toCore_eq]
              simp only [d2020ApplicatorCore, draft202012ApplicatorTyped, d2020ToCoreFuel, d2020SchemaArrayCore,
                d2020DynMeta, Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
            exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
          · cases hlk
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlk
          by_cases h4 : (curUri == draft202012ValidationUri) = true
          · simp only [h4, ↓reduceIte] at hlk
            have hcurEq : curUri = draft202012ValidationUri := beq_iff_eq.mp h4; subst hcurEq
            split at hlk
            · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
              rcases resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/nonNegativeInteger" "nonNegativeInteger" d2020NonNegIntCore hcb stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
                change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
                rw [d2020Validation_toCore_eq]
                simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020NonNegIntCore,
                  Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
              exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
            · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
              rcases resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/nonNegativeIntegerDefault0" "nonNegativeIntegerDefault0" d2020NonNegIntDef0Core hcb stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
                change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
                rw [d2020Validation_toCore_eq]
                simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020NonNegIntDef0Core,
                  Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
              exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
            · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
              rcases resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/simpleTypes" "simpleTypes" d2020SimpleTypesCore hcb stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
                change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
                rw [d2020Validation_toCore_eq]
                simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020SimpleTypesCore,
                  Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
              exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
            · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨fun sc hsc hcb => ?_, by simp only [d2020MetaEntries, List.mem_cons, true_or, or_true]⟩
              rcases resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/stringArray" "stringArray" d2020StringArrayCore hcb stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
                change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
                rw [d2020Validation_toCore_eq]
                simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020StringArrayCore,
                  d2020Type, Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
              exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
            · cases hlk
          · simp [h4] at hlk
  -- 2. All `$dynamicRef` transitions (`"#meta"` from any of the 8 Draft 2020-12 meta-schema URIs)
  · intro curUri drefStr hne
    unfold d2020MetaDynMap at hne ⊢
    by_cases hcond : (drefStr == "#meta" &&
        [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
         draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
         draft202012FormatAnnotUri, draft202012ContentUri].contains curUri) = true
    · simp only [hcond, ↓reduceIte]
      have ⟨hdref, hmemUri⟩ := Bool.and_eq_true _ _ |>.mp hcond
      have hdeq : drefStr = "#meta" := beq_iff_eq.mp hdref
      subst hdeq
      have huriIn : curUri ∈ [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
          draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
          draft202012FormatAnnotUri, draft202012ContentUri] := List.contains_iff_mem.mp hmemUri
      refine ⟨fun sc hsc hcb => ?_, fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact List.mem_cons_self⟩
      dsimp only [ScopeInv] at hsc
      have hcurLookup : ∃ initRes,
          Url.RFC3986.splitFragment (Url.RFC3986.resolve curUri "#meta") = (curUri, some "meta") ∧
          Registry.standardMetaschemas.resources.get? curUri = some initRes ∧
          initRes.dynamicAnchors.contains "meta" = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at huriIn
        rcases huriIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, rfl, stdMeta_get?_schema, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_core, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_applicator, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_unevaluated, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_validation, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_metaData, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_formatAnnot, mkDraft202012MetaResource_contains_meta _ _⟩
        · exact ⟨_, rfl, stdMeta_get?_content, mkDraft202012MetaResource_contains_meta _ _⟩
      rcases hcurLookup with ⟨initRes, hsp, hgetInit, hcont⟩
      cases hframes : sc.frames with
      | nil => rw [hframes] at hsc; cases hsc
      | cons hd tl =>
        rw [hframes] at hsc; injection hsc with hhd; subst hhd
        have hfind : Registry.findOutermostDynamicAnchor Registry.standardMetaschemas
            ((⟨draft202012MetaUri, Specification.draft202012⟩ :: tl) ++ [⟨initRes.baseUri, initRes.spec⟩]) "meta" =
            some (draft202012SchemaResource, ⟨JsonPointer.empty, draft202012SchemaTyped.toValue, draft202012SchemaTyped.toCore⟩) := by
          rw [List.cons_append]
          exact findOutermost_cons_some (f := ⟨draft202012MetaUri, Specification.draft202012⟩)
            stdMeta_get?_schema (mkDraft202012MetaResource_dynAnchor_meta _ _)
        unfold Registry.resolveDynamicRef
        have hpd : Url.percentDecode "meta" = "meta" := by decide
        have hpn : Url.RFC3986.isPlainNameFragment "meta" = true := by decide
        simp only [hcb, hsp, hpd, hpn, hgetInit, hcont, ↓reduceIte, hframes, hfind]
        refine ⟨_, rfl, ?_, rfl, ?_⟩
        · simp only [draft202012SchemaResource, mkDraft202012MetaResource,
            DynamicScope.currentBaseUri_push, d2020Schema_toCore_eq, List.mem_cons, List.not_mem_nil, or_false]
          rfl
        · exact dynamicScope_head?_push (by rw [hframes]; rfl) _ _
    · have hcf : (drefStr == "#meta" &&
          [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
           draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
           draft202012FormatAnnotUri, draft202012ContentUri].contains curUri) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcf] at hne
      simp at hne

/-- The root official Draft 2020-12 meta-schema satisfies `draft202012MetaGuardedInvariant.inv`. -/
theorem draft202012MetaGuardedInvariant_root :
    draft202012MetaGuardedInvariant.inv draft202012MetaCtx draft202012SchemaTyped.toCore := by
  rw [d2020Schema_toCore_eq]
  exact ⟨rfl, rfl, List.all_eq_true.mp d2020Meta_isGuarded (draft202012MetaUri, d2020SchemaCore)
    List.mem_cons_self⟩

/--
**Theorem 4A-1 — Official Draft 2020-12 Meta-Schema Guardedness**:
The official JSON Schema Draft 2020-12 meta-schema (`https://json-schema.org/draft/2020-12/schema`
together with all 7 vocabulary meta-schemas in `Registry.standardMetaschemas`) is `Guarded`
— evaluation terminates cleanly with a definite `EvalOutcome` on **every** finite JSON `Value`.
-/
def draft202012MetaschemaGuarded :
    Guarded Registry.standardMetaschemas draft202012MetaCtx draft202012SchemaTyped.toCore :=
  Guarded.of_invariant draft202012MetaGuardedInvariant draft202012MetaGuardedInvariant_root

/-- **Corollary**: The official Draft 2020-12 meta-schema terminates with a definite `EvalOutcome`
on **every** finite JSON `Value`. -/
theorem draft202012_metaschema_terminates (v : Value) :
    ∃ out : EvalOutcome,
      EvaluatesTo Registry.standardMetaschemas draft202012MetaCtx draft202012SchemaTyped.toCore v out :=
  let ⟨out, hout⟩ := draft202012MetaschemaGuarded.terminates v
  ⟨out, ⟨draft202012MetaschemaGuarded.fuelBound v, hout⟩⟩

/-! #### Official JSON Schema v1 Meta-Schema Guardedness -/

/-- Core `Schema` for JSON Schema v1 `$defs/anchorString`. -/
def v1AnchorStringCore : Schema :=
  .obj { «type» := some [.string], pattern := some v1AnchorPattern }

/-- Core `Schema` for JSON Schema v1 `$defs/iriString`. -/
def v1IriStringCore : Schema :=
  .obj { «type» := some [.string], format := some "iri" }

/-- Core `Schema` for JSON Schema v1 `$defs/iriReferenceString`. -/
def v1IriRefStringCore : Schema :=
  .obj { «type» := some [.string], format := some "iri-reference" }

/-- Core `Schema` for JSON Schema v1 `$defs/schemaArray`. -/
def v1SchemaArrayCore : Schema :=
  .obj { «type» := some [.array], minItems := some 1, items := some (.obj { dynamicRef := some "meta" }) }

/-- Exact `$ref` map for the official JSON Schema v1 meta-schema. -/
def v1MetaRefMap (curUri refStr : String) : Option (String × Schema) :=
  if curUri == v1MetaUri then
    match refStr with
    | "#/$defs/anchorString" => some (v1MetaUri, v1AnchorStringCore)
    | "#/$defs/iriString" => some (v1MetaUri, v1IriStringCore)
    | "#/$defs/iriReferenceString" => some (v1MetaUri, v1IriRefStringCore)
    | "#/$defs/nonNegativeInteger" => some (v1MetaUri, d2020NonNegIntCore)
    | "#/$defs/nonNegativeIntegerDefault0" => some (v1MetaUri, d2020NonNegIntDef0Core)
    | "#/$defs/schemaArray" => some (v1MetaUri, v1SchemaArrayCore)
    | "#/$defs/simpleTypes" => some (v1MetaUri, d2020SimpleTypesCore)
    | "#/$defs/stringArray" => some (v1MetaUri, d2020StringArrayCore)
    | _ => none
  else none

/-- Exact `$dynamicRef` map for the official JSON Schema v1 meta-schema (`"meta"` and in-place `"extension"`). -/
def v1MetaDynMap (curUri drefStr : String) : List (String × Schema) :=
  if curUri == v1MetaUri then
    match drefStr with
    | "meta" => [(v1MetaUri, v1SchemaCore)]
    | "extension" => [(v1MetaUri, v1ExtensionCore)]
    | _ => []
  else []

/-- All `(uri, schema)` entries tracked by the JSON Schema v1 meta-schema guardedness invariant. -/
def v1MetaEntries : List (String × Schema) :=
  [ (v1MetaUri, v1SchemaCore)
  , (v1MetaUri, v1ExtensionCore)
  , (v1MetaUri, v1AnchorStringCore)
  , (v1MetaUri, v1IriStringCore)
  , (v1MetaUri, v1IriRefStringCore)
  , (v1MetaUri, d2020NonNegIntCore)
  , (v1MetaUri, d2020NonNegIntDef0Core)
  , (v1MetaUri, v1SchemaArrayCore)
  , (v1MetaUri, d2020SimpleTypesCore)
  , (v1MetaUri, d2020StringArrayCore)
  ]

/-- Decidable verification that every in-place chain in the official JSON Schema v1 meta-schema
(including in-place `"$dynamicRef": "extension"` and child-guarded `"$dynamicRef": "meta"`)
terminates within `D = 4` steps. -/
theorem v1Meta_isGuarded :
    isMultiResourceDynGuarded v1MetaRefMap v1MetaDynMap 4 v1MetaEntries = true := by
  decide

theorem resolveRef_v1_localDef (refStr defName : String) (target : Schema)
    {scope : DynamicScope}
    (hcur : scope.currentBaseUri = v1MetaUri)
    (hnoHash : (refStr == "#") = false)
    (hdef : Registry.parseSimpleDefRef refStr = some defName)
    (hfind : (match v1MetaResource.schema with
      | .obj o =>
        match o.defs.find? (fun p => p.1 == defName) with
        | some (_, sub) => if (match sub with | .obj so => so.id.isNone | .bool _ => true) then some sub else none
        | none => none
      | .bool _ => none) = some target) :
    ∃ t, Registry.standardMetaschemas.resolveRef scope .v1 refStr = some t ∧
      t.schema = target ∧ t.spec = Specification.v1 ∧
      t.dynamicScope.currentBaseUri = v1MetaUri ∧
      t.dynamicScope = scope.push v1MetaUri Specification.v1 := by
  unfold Registry.resolveRef
  simp only [hnoHash, Bool.false_eq_true, ↓reduceIte, hdef, hcur, stdMeta_get?_v1]
  cases hsch : v1MetaResource.schema with
  | bool _ => rw [hsch] at hfind; cases hfind
  | obj o =>
    rw [hsch] at hfind
    dsimp only at hfind ⊢
    cases hf : o.defs.find? (fun p => p.1 == defName) with
    | none => rw [hf] at hfind; cases hfind
    | some pair =>
      rcases pair with ⟨k, sub⟩
      rw [hf] at hfind
      dsimp only at hfind ⊢
      cases sub with
      | bool b =>
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        simp only [↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, DynamicScope.currentBaseUri_push scope v1MetaUri Specification.v1, rfl⟩
      | obj so =>
        cases hnid : so.id.isNone with
        | false => simp [hnid] at hfind
        | true =>
          simp only [hnid, ↓reduceIte, Option.some.injEq] at hfind
          subst hfind
          simp only [hnid, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, DynamicScope.currentBaseUri_push scope v1MetaUri Specification.v1, rfl⟩

/-- The `GuardedInvariant` underlying `v1_metaschema_guarded` (depth bound `D = 4`). -/
def v1MetaGuardedInvariant :
    GuardedInvariant Registry.standardMetaschemas 4 := by
  let ScopeInv : DynamicScope → Prop :=
    fun sc => sc.frames.head? = some ⟨v1MetaUri, Specification.v1⟩
  refine GuardedInvariant.of_multiResourceDyn (spec := Specification.v1)
    (entries := v1MetaEntries) v1MetaRefMap v1MetaDynMap ScopeInv 4 ?_ ?_ v1Meta_isGuarded
  · intro curUri refStr nextUri target hlk
    unfold v1MetaRefMap at hlk
    by_cases h1 : (curUri == v1MetaUri) = true
    · simp only [h1, ↓reduceIte] at hlk
      have hcurEq : curUri = v1MetaUri := beq_iff_eq.mp h1; subst hcurEq
      split at hlk
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/anchorString" "anchorString" v1AnchorStringCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1AnchorStringCore, v1AnchorRegex_source,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/iriString" "iriString" v1IriStringCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1IriStringCore,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/iriReferenceString" "iriReferenceString" v1IriRefStringCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1IriRefStringCore,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/nonNegativeInteger" "nonNegativeInteger" d2020NonNegIntCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020NonNegIntCore,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/nonNegativeIntegerDefault0" "nonNegativeIntegerDefault0" d2020NonNegIntDef0Core hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020NonNegIntDef0Core,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/schemaArray" "schemaArray" v1SchemaArrayCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1SchemaArrayCore, v1DynMeta,
            V1DynamicRef.toString, Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/simpleTypes" "simpleTypes" d2020SimpleTypesCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020SimpleTypesCore,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · injection hlk with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨fun sc hsc hcb => ?_, by simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
        rcases resolveRef_v1_localDef "#/$defs/stringArray" "stringArray" d2020StringArrayCore hcb (by decide) (by decide) (by
          change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
          rw [v1Schema_toCore_eq]
          simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020StringArrayCore, v1Type,
            Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with ⟨t, ht1, ht2, ht3, ht4, ht5⟩
        exact ⟨t, ht1, ht2, ht3, ht4, ht5 ▸ dynamicScope_head?_push hsc _ _⟩
      · cases hlk
    · simp [h1] at hlk
  · intro curUri drefStr hne
    unfold v1MetaDynMap at hne ⊢
    by_cases h1 : (curUri == v1MetaUri) = true
    · simp only [h1, ↓reduceIte] at hne ⊢
      have hcurEq : curUri = v1MetaUri := beq_iff_eq.mp h1; subst hcurEq
      by_cases hm : drefStr = "meta"
      · subst hm
        refine ⟨fun sc hsc _ => ?_, fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact List.mem_cons_self⟩
        dsimp only [ScopeInv] at hsc
        cases hframes : sc.frames with
        | nil => rw [hframes] at hsc; cases hsc
        | cons hd tl =>
          rw [hframes] at hsc; injection hsc with hhd; subst hhd
          unfold Registry.resolveDynamicRef
          have hns : ("meta".startsWith "#") = false := by
            rw [String.startsWith_string_eq_false_iff]; decide
          have hfind := findOutermost_cons_some (f := ⟨v1MetaUri, Specification.v1⟩) (rest := tl)
            stdMeta_get?_v1 v1MetaResource_dynAnchor_meta
          simp only [hns, Bool.false_eq_true, ↓reduceIte, hframes, hfind]
          refine ⟨_, rfl, ?_, rfl, dynamicScope_head?_push (by rw [hframes]; rfl) _ _⟩
          simp only [v1MetaResource, DynamicScope.currentBaseUri_push, v1Schema_toCore_eq,
            List.mem_cons, List.not_mem_nil, or_false]
          rfl
      · by_cases he : drefStr = "extension"
        · subst he
          refine ⟨fun sc hsc _ => ?_, fun p hp => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            simp only [v1MetaEntries, List.mem_cons, true_or, or_true]⟩
          dsimp only [ScopeInv] at hsc
          cases hframes : sc.frames with
          | nil => rw [hframes] at hsc; cases hsc
          | cons hd tl =>
            rw [hframes] at hsc; injection hsc with hhd; subst hhd
            unfold Registry.resolveDynamicRef
            have hns : ("extension".startsWith "#") = false := by
              rw [String.startsWith_string_eq_false_iff]; decide
            have hfind := findOutermost_cons_some (f := ⟨v1MetaUri, Specification.v1⟩) (rest := tl)
              stdMeta_get?_v1 v1MetaResource_dynAnchor_extension
            simp only [hns, Bool.false_eq_true, ↓reduceIte, hframes, hfind]
            refine ⟨_, rfl, ?_, rfl, dynamicScope_head?_push (by rw [hframes]; rfl) _ _⟩
            simp only [v1MetaResource, DynamicScope.currentBaseUri_push, v1Extension_toCore_eq,
              List.mem_cons, List.not_mem_nil, or_false]
            rfl
        · split at hne
          · exact absurd rfl hm
          · exact absurd rfl he
          · simp at hne
    · simp [h1] at hne

/-- The root official JSON Schema v1 meta-schema satisfies `v1MetaGuardedInvariant.inv`. -/
theorem v1MetaGuardedInvariant_root :
    v1MetaGuardedInvariant.inv v1MetaCtx v1SchemaTyped.toCore := by
  rw [v1Schema_toCore_eq]
  exact ⟨rfl, rfl, List.all_eq_true.mp v1Meta_isGuarded (v1MetaUri, v1SchemaCore)
    List.mem_cons_self⟩

/--
**Theorem 4A-2 — Official JSON Schema v1 Meta-Schema Guardedness**:
The official JSON Schema v1 meta-schema (`https://json-schema.org/v1/2026` in
`Registry.standardMetaschemas`), including its in-place `"$dynamicRef": "extension"` and
recursive `"$dynamicRef": "meta"` cycle, is `Guarded` — evaluation terminates cleanly with
a definite `EvalOutcome` on **every** finite JSON `Value`.
-/
def v1MetaschemaGuarded :
    Guarded Registry.standardMetaschemas v1MetaCtx v1SchemaTyped.toCore :=
  Guarded.of_invariant v1MetaGuardedInvariant v1MetaGuardedInvariant_root

/-- **Corollary**: The official JSON Schema v1 meta-schema terminates with a definite `EvalOutcome`
on **every** finite JSON `Value`. -/
theorem v1_metaschema_terminates (v : Value) :
    ∃ out : EvalOutcome,
      EvaluatesTo Registry.standardMetaschemas v1MetaCtx v1SchemaTyped.toCore v out :=
  let ⟨out, hout⟩ := v1MetaschemaGuarded.terminates v
  ⟨out, ⟨v1MetaschemaGuarded.fuelBound v, hout⟩⟩

/-! ### Section 3: Verified Regex-to-Predicate Correspondences (via `RegexProofs`) -/

private theorem regex_test_of_regexMatches {rp : RegexPattern}
    (hnfa : rp.compiled.nfa?.isSome = true) {s : String}
    (hm : ∃ i j, i ≤ j ∧ j ≤ s.toList.length ∧
      Regex.RegexMatches s.toList.toArray rp.compiled.pattern i j) :
    Regex.test rp.source s = true := by
  rcases Option.isSome_iff_exists.mp hnfa with ⟨nfa, hne⟩
  exact (Regex.test_nfa_iff_regexMatches rp.valid hne s).mpr hm

private theorem repeatMatches_charClass_slice {chars : Array Char} {neg : Bool}
    {atoms : List Regex.CharAtom} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ chars.size)
    (hall : ∀ k (hk : k < chars.size), i ≤ k → k < j →
      Regex.matchCharClass neg atoms chars[k] = true) :
    Regex.RepeatMatches chars (.charClass neg atoms) (j - i) i j := by
  have haux : ∀ d i, i + d ≤ chars.size →
      (∀ k (hk : k < chars.size), i ≤ k → k < i + d →
        Regex.matchCharClass neg atoms chars[k] = true) →
      Regex.RepeatMatches chars (.charClass neg atoms) d i (i + d) := by
    intro d
    induction d with
    | zero => intro i hi _; exact .zero hi
    | succ d' ih =>
      intro i hid ha
      have h1 : Regex.RegexMatches chars (.charClass neg atoms) i (i + 1) :=
        .charClass (by omega) (ha i (by omega) (Nat.le_refl _) (by omega))
      have hrest : Regex.RepeatMatches chars (.charClass neg atoms) d' (i + 1) (i + 1 + d') :=
        ih (i + 1) (by omega) (fun k hk hlo hhi => ha k hk (by omega) (by omega))
      have heq : i + 1 + d' = i + (d' + 1) := by omega
      rw [heq] at hrest
      exact .succ h1 hrest
  have heq : i + (j - i) = j := by omega
  have h := haux (j - i) i (by omega) (fun k hk hlo hhi => hall k hk hlo (by omega))
  rw [heq] at h
  exact h

private theorem noNonEmptyFragmentChars_cons_ne {c : Char} (hc : c ≠ '#') (rest : List Char) :
    noNonEmptyFragmentChars (c :: rest) = noNonEmptyFragmentChars rest := by
  rw [noNonEmptyFragmentChars.eq_def]
  split
  · contradiction
  · rename_i heq; injection heq with h1; exact absurd h1 hc
  · rename_i heq; injection heq with h1; exact absurd h1 hc
  · rename_i _ _ _ heq; injection heq with _ h2; rw [h2]

private theorem noNonEmptyFragmentChars_split :
    ∀ (cs : List Char), noNonEmptyFragmentChars cs = true →
      (∀ c ∈ cs, c ≠ '#') ∨ (∃ pre, cs = pre ++ ['#'] ∧ ∀ c ∈ pre, c ≠ '#') := by
  intro cs
  induction cs with
  | nil => intro _; exact Or.inl (fun _ hm => by cases hm)
  | cons c rest ih =>
    intro h
    by_cases hc : c = '#'
    · subst hc
      cases rest with
      | nil => exact Or.inr ⟨[], rfl, fun _ hm => by cases hm⟩
      | cons _ _ => simp [noNonEmptyFragmentChars] at h
    · rw [noNonEmptyFragmentChars_cons_ne hc rest] at h
      rcases ih h with hall | ⟨pre, rfl, hpre⟩
      · exact Or.inl (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hc
          · exact hall x hx')
      · exact Or.inr ⟨c :: pre, rfl, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hc
          · exact hpre x hx'⟩

private theorem d2020IdRegex_nfa : draft202012IdRegex.compiled.nfa?.isSome = true := by decide
private theorem d2020IdRegex_pat :
    draft202012IdRegex.compiled.pattern =
      .seq [.anchorStart, .repeat (.charClass true [.single '#']) 0 none true,
            .repeat (.char '#') 0 (some 1) true, .anchorEnd] := rfl

/-- **Theorem 4B-1**: Every string satisfying `isValidDraft202012Id` matches the official
Draft 2020-12 `$id` meta-schema regex `^[^#]*#?$`. -/
theorem regex_test_draft202012Id {s : String} (h : isValidDraft202012Id s = true) :
    Regex.test draft202012IdPattern s = true := by
  rw [← draft202012IdRegex_source]
  apply regex_test_of_regexMatches d2020IdRegex_nfa
  rw [d2020IdRegex_pat]
  refine ⟨0, s.toList.length, Nat.zero_le _, Nat.le_refl _, ?_⟩
  rcases noNonEmptyFragmentChars_split s.toList h with hall | ⟨pre, hpreEq, hpre⟩
  · have hrep : Regex.RepeatMatches s.toList.toArray (.charClass true [.single '#'])
        s.toList.length 0 s.toList.length := by
      have h0 := repeatMatches_charClass_slice (chars := s.toList.toArray) (neg := true)
        (atoms := [.single '#']) (i := 0) (j := s.toList.length) (Nat.zero_le _) (by simp) (fun k hk _ _ => by
          have hmem : s.toList[k]'(by simpa using hk) ∈ s.toList := List.getElem_mem _
          have hne : s.toList[k]'(by simpa using hk) ≠ '#' := hall _ hmem
          simp [Regex.matchCharClass, Regex.matchAtom, hne])
      simpa using h0
    refine .seq_cons .anchorStart (.seq_cons (.repeat (Nat.zero_le _) (fun _ hm => by cases hm) hrep) ?_)
    refine .seq_cons (.repeat (Nat.zero_le _) (fun m hm => by cases hm; exact Nat.zero_le _)
      (.zero (by simp))) (.seq_cons ?_ (.seq_nil (by simp)))
    simpa using (Regex.RegexMatches.anchorEnd (chars := s.toList.toArray))
  · have hlen : s.toList.length = pre.length + 1 := by rw [hpreEq]; simp
    have hrep : Regex.RepeatMatches s.toList.toArray (.charClass true [.single '#'])
        pre.length 0 pre.length := by
      have h0 := repeatMatches_charClass_slice (chars := s.toList.toArray) (neg := true)
        (atoms := [.single '#']) (i := 0) (j := pre.length) (Nat.zero_le _) (by simp [hlen]) (fun k hk _ hlt => by
          have hkpre : k < pre.length := hlt
          have hget : s.toList[k]'(by simpa using hk) = pre[k] := by
            simp only [hpreEq, List.getElem_append_left hkpre]
          have hne : s.toList[k]'(by simpa using hk) ≠ '#' := by
            rw [hget]; exact hpre _ (List.getElem_mem hkpre)
          simp [Regex.matchCharClass, Regex.matchAtom, hne])
      simpa using h0
    have hhash : Regex.RegexMatches s.toList.toArray (.char '#') pre.length (pre.length + 1) := by
      refine .char (by simp [hlen]) ?_
      rw [List.getElem_toArray]
      simp [hpreEq]
    refine .seq_cons .anchorStart (.seq_cons (.repeat (Nat.zero_le _) (fun _ hm => by cases hm) hrep) ?_)
    refine .seq_cons (.repeat (k := 1) (Nat.zero_le _) (fun m hm => by cases hm; exact Nat.le_refl _)
      (.succ hhash (.zero (by simp [hlen])))) ?_
    rw [hlen]
    exact .seq_cons (by simpa [hlen] using (Regex.RegexMatches.anchorEnd (chars := s.toList.toArray)))
      (.seq_nil (by simp [hlen]))

private theorem d2020AnchorRegex_nfa : draft202012AnchorRegex.compiled.nfa?.isSome = true := by decide
private theorem d2020AnchorRegex_pat :
    draft202012AnchorRegex.compiled.pattern =
      .seq [.anchorStart,
            .charClass false [.range 'A' 'Z', .range 'a' 'z', .single '_'],
            .repeat (.charClass false [.single '-', .range 'A' 'Z', .range 'a' 'z',
                                       .range '0' '9', .single '.', .single '_']) 0 none true,
            .anchorEnd] := rfl

private theorem matchCharClass_d2020AnchorFirst {c : Char}
    (h : isDraft202012AnchorFirst c = true) :
    Regex.matchCharClass false [.range 'A' 'Z', .range 'a' 'z', .single '_'] c = true := by
  unfold isDraft202012AnchorFirst at h
  simp only [Regex.matchCharClass, Regex.matchAtom, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc] at h ⊢
  exact h

private theorem matchCharClass_d2020AnchorRest {c : Char}
    (h : isDraft202012AnchorRest c = true) :
    Regex.matchCharClass false [.single '-', .range 'A' 'Z', .range 'a' 'z',
                                .range '0' '9', .single '.', .single '_'] c = true := by
  unfold isDraft202012AnchorRest isDraft202012AnchorFirst at h
  simp only [Regex.matchCharClass, Regex.matchAtom, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inl h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))

/-- **Theorem 4B-2**: Every string satisfying `isValidDraft202012Anchor` matches the official
Draft 2020-12 `$anchor`/`$dynamicAnchor` regex `^[A-Za-z_][-A-Za-z0-9._]*$`. -/
theorem regex_test_draft202012Anchor {s : String} (h : isValidDraft202012Anchor s = true) :
    Regex.test draft202012AnchorPattern s = true := by
  rw [← draft202012AnchorRegex_source]
  apply regex_test_of_regexMatches d2020AnchorRegex_nfa
  rw [d2020AnchorRegex_pat]
  unfold isValidDraft202012Anchor at h
  cases hcs : s.toList with
  | nil => rw [hcs] at h; cases h
  | cons c cs =>
    rw [hcs, Bool.and_eq_true] at h
    rcases h with ⟨hfirst, hrest⟩
    refine ⟨0, (c :: cs).length, Nat.zero_le _, Nat.le_refl _, ?_⟩
    have h1 : Regex.RegexMatches (c :: cs).toArray
        (.charClass false [.range 'A' 'Z', .range 'a' 'z', .single '_']) 0 1 := by
      refine .charClass (by simp) ?_
      simpa using matchCharClass_d2020AnchorFirst hfirst
    have hrep : Regex.RepeatMatches (c :: cs).toArray
        (.charClass false [.single '-', .range 'A' 'Z', .range 'a' 'z',
                           .range '0' '9', .single '.', .single '_'])
        ((c :: cs).length - 1) 1 (c :: cs).length := by
      refine repeatMatches_charClass_slice (by simp) (by simp) (fun k hk hlo _ => ?_)
      cases k with
      | zero => omega
      | succ k' =>
        have hk' : k' < cs.length := by simp at hk; omega
        simpa using matchCharClass_d2020AnchorRest (List.all_eq_true.mp hrest _ (List.getElem_mem hk'))
    refine .seq_cons .anchorStart (.seq_cons h1
      (.seq_cons (.repeat (Nat.zero_le _) (fun _ hm => by cases hm) hrep)
        (.seq_cons ?_ (.seq_nil (by simp)))))
    simpa using (Regex.RegexMatches.anchorEnd (chars := (c :: cs).toArray))

private theorem v1NoFragRegex_nfa : v1NoFragmentRegex.compiled.nfa?.isSome = true := by decide
private theorem v1NoFragRegex_pat :
    v1NoFragmentRegex.compiled.pattern =
      .seq [.anchorStart, .repeat (.charClass true [.single '#']) 0 none true, .anchorEnd] := rfl

/-- **Theorem 4B-3**: Every string satisfying `isValidNoFragment` matches the official
JSON Schema v1 `$id`/`$schema` regex `^[^#]*$`. -/
theorem regex_test_v1NoFragment {s : String} (h : isValidNoFragment s = true) :
    Regex.test v1NoFragmentPattern s = true := by
  rw [← v1NoFragmentRegex_source]
  apply regex_test_of_regexMatches v1NoFragRegex_nfa
  rw [v1NoFragRegex_pat]
  unfold isValidNoFragment at h
  have hnoHash : s.toList.any (· == '#') = false := by
    cases hx : s.toList.any (· == '#') <;> simp [hx] at h ⊢
  refine ⟨0, s.toList.length, Nat.zero_le _, Nat.le_refl _, ?_⟩
  have hrep : Regex.RepeatMatches s.toList.toArray (.charClass true [.single '#'])
      s.toList.length 0 s.toList.length := by
    have h0 := repeatMatches_charClass_slice (chars := s.toList.toArray) (neg := true)
      (atoms := [.single '#']) (i := 0) (j := s.toList.length) (Nat.zero_le _) (by simp) (fun k hk _ _ => by
        have hmem : s.toList[k]'(by simpa using hk) ∈ s.toList := List.getElem_mem _
        have hne : s.toList[k]'(by simpa using hk) ≠ '#' := by
          intro heq
          have hany : s.toList.any (· == '#') = true :=
            List.any_eq_true.mpr ⟨_, hmem, beq_iff_eq.mpr heq⟩
          rw [hnoHash] at hany; cases hany
        simp [Regex.matchCharClass, Regex.matchAtom, hne])
    simpa using h0
  refine .seq_cons .anchorStart (.seq_cons (.repeat (Nat.zero_le _) (fun _ hm => by cases hm) hrep)
    (.seq_cons ?_ (.seq_nil (by simp))))
  simpa using (Regex.RegexMatches.anchorEnd (chars := s.toList.toArray))

/-- Allowed leading character-class atoms for JSON Schema v1 Unicode `$anchor` names. -/
def v1AnchorFirstAtoms : List Regex.CharAtom :=
  [.single '_', .range 'A' 'Z', .range 'a' 'z',
   .range (Char.ofNat 0x00C0) (Char.ofNat 0x00D6),
   .range (Char.ofNat 0x00D8) (Char.ofNat 0x00F6),
   .range (Char.ofNat 0x00F8) (Char.ofNat 0x02FF),
   .range (Char.ofNat 0x0370) (Char.ofNat 0x037D),
   .range (Char.ofNat 0x037F) (Char.ofNat 0x1FFF),
   .range (Char.ofNat 0x200C) (Char.ofNat 0x200D),
   .range (Char.ofNat 0x2070) (Char.ofNat 0x218F),
   .range (Char.ofNat 0x2C00) (Char.ofNat 0x2FEF),
   .range (Char.ofNat 0x3001) (Char.ofNat 0xD7FF),
   .range (Char.ofNat 0xF900) (Char.ofNat 0xFDCF),
   .range (Char.ofNat 0xFDF0) (Char.ofNat 0xFFFD),
   .range (Char.ofNat 0x10000) (Char.ofNat 0xEFFFF)]

/-- Allowed continuation character-class atoms for JSON Schema v1 Unicode `$anchor` names. -/
def v1AnchorRestAtoms : List Regex.CharAtom :=
  [.single '-', .single '_', .range 'A' 'Z', .range 'a' 'z', .range '0' '9', .single '.',
   .range (Char.ofNat 0x00C0) (Char.ofNat 0x00D6),
   .range (Char.ofNat 0x00D8) (Char.ofNat 0x00F6),
   .range (Char.ofNat 0x00F8) (Char.ofNat 0x02FF),
   .range (Char.ofNat 0x0370) (Char.ofNat 0x037D),
   .range (Char.ofNat 0x037F) (Char.ofNat 0x1FFF),
   .range (Char.ofNat 0x200C) (Char.ofNat 0x200D),
   .range (Char.ofNat 0x2070) (Char.ofNat 0x218F),
   .range (Char.ofNat 0x2C00) (Char.ofNat 0x2FEF),
   .range (Char.ofNat 0x3001) (Char.ofNat 0xD7FF),
   .range (Char.ofNat 0xF900) (Char.ofNat 0xFDCF),
   .range (Char.ofNat 0xFDF0) (Char.ofNat 0xFFFD),
   .range (Char.ofNat 0x10000) (Char.ofNat 0xEFFFF),
   .single (Char.ofNat 0x00B7),
   .range (Char.ofNat 0x0300) (Char.ofNat 0x036F),
   .range (Char.ofNat 0x203F) (Char.ofNat 0x2040)]

set_option maxRecDepth 8000 in
private theorem v1AnchorRegex_nfa : v1AnchorRegex.compiled.nfa?.isSome = true := by decide

set_option maxRecDepth 8000 in
private theorem v1AnchorRegex_pat :
    v1AnchorRegex.compiled.pattern =
      .seq [.anchorStart, .charClass false v1AnchorFirstAtoms,
            .repeat (.charClass false v1AnchorRestAtoms) 0 none true, .anchorEnd] := rfl

private theorem matchCharClass_v1AnchorFirst {c : Char} (h : isV1AnchorFirst c = true) :
    Regex.matchCharClass false v1AnchorFirstAtoms c = true := by
  unfold isV1AnchorFirst at h
  simp only [Regex.matchCharClass, v1AnchorFirstAtoms, Regex.matchAtom, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc] at h ⊢
  exact h

private theorem matchCharClass_v1AnchorRest {c : Char} (h : isV1AnchorRest c = true) :
    Regex.matchCharClass false v1AnchorRestAtoms c = true := by
  have h1 : ∀ a : Regex.CharAtom, a ∈ v1AnchorFirstAtoms → a ∈ v1AnchorRestAtoms := by decide
  unfold isV1AnchorRest at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((hf | hd) | hp) | hdig) | hmid) | hc1) | hc2
  · have hm := matchCharClass_v1AnchorFirst hf
    simp only [Regex.matchCharClass, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hm ⊢
    rcases hm with ⟨a, ha, hma⟩
    exact ⟨a, h1 a ha, hma⟩
  · simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte, hd, Bool.true_or]
  · simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte, hp, Bool.true_or, Bool.or_true]
  · simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hdig))))
  · have hceq : (c == Char.ofNat 0x00B7) = true := by
      have hv : c.val = 0x00B7 := eq_of_beq hmid
      exact beq_iff_eq.mpr (Char.ext hv)
    simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte, hceq, Bool.true_or, Bool.or_true]
  · simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte]
    simp [hc1]
  · simp only [Regex.matchCharClass, v1AnchorRestAtoms, Regex.matchAtom, List.any_cons,
      Bool.false_eq_true, ↓reduceIte]
    simp [hc2]

/-- **Theorem 4B-4**: Every string satisfying `isValidV1Anchor` matches the official
260-character Unicode JSON Schema v1 `$anchor`/`$dynamicAnchor`/`$dynamicRef` regex. -/
theorem regex_test_v1Anchor {s : String} (h : isValidV1Anchor s = true) :
    Regex.test v1AnchorPattern s = true := by
  rw [← v1AnchorRegex_source]
  apply regex_test_of_regexMatches v1AnchorRegex_nfa
  rw [v1AnchorRegex_pat]
  unfold isValidV1Anchor at h
  cases hcs : s.toList with
  | nil => rw [hcs] at h; cases h
  | cons c cs =>
    rw [hcs, Bool.and_eq_true] at h
    rcases h with ⟨hfirst, hrest⟩
    refine ⟨0, (c :: cs).length, Nat.zero_le _, Nat.le_refl _, ?_⟩
    have h1 : Regex.RegexMatches (c :: cs).toArray (.charClass false v1AnchorFirstAtoms) 0 1 := by
      refine .charClass (by simp) ?_
      simpa using matchCharClass_v1AnchorFirst hfirst
    have hrep : Regex.RepeatMatches (c :: cs).toArray (.charClass false v1AnchorRestAtoms)
        ((c :: cs).length - 1) 1 (c :: cs).length := by
      refine repeatMatches_charClass_slice (by simp) (by simp) (fun k hk hlo _ => ?_)
      cases k with
      | zero => omega
      | succ k' =>
        have hk' : k' < cs.length := by simp at hk; omega
        simpa using matchCharClass_v1AnchorRest (List.all_eq_true.mp hrest _ (List.getElem_mem hk'))
    refine .seq_cons .anchorStart (.seq_cons h1
      (.seq_cons (.repeat (Nat.zero_le _) (fun _ hm => by cases hm) hrep)
        (.seq_cons ?_ (.seq_nil (by simp)))))
    simpa using (Regex.RegexMatches.anchorEnd (chars := (c :: cs).toArray))

private theorem v1ExtPrefixRegex_nfa : v1ExtensionPrefixRegex.compiled.nfa?.isSome = true := by decide
private theorem v1ExtPrefixRegex_pat :
    v1ExtensionPrefixRegex.compiled.pattern = .seq [.anchorStart, .char 'x', .char '-'] := rfl

/-- **Theorem 4B-5**: Every `x-*` extension keyword matches the official v1
`patternProperties` regex `^x-`. -/
theorem regex_test_v1ExtPrefix {s : String} (h : s.startsWith "x-" = true) :
    Regex.test v1ExtensionPrefixPattern s = true := by
  rw [← v1ExtensionPrefixRegex_source]
  apply regex_test_of_regexMatches v1ExtPrefixRegex_nfa
  rw [v1ExtPrefixRegex_pat]
  rw [String.startsWith_string_iff] at h
  rcases h with ⟨rest, hlist⟩
  have hcs : s.toList = 'x' :: '-' :: rest := by simpa using hlist.symm
  have hlen : 2 ≤ s.toList.length := by rw [hcs]; simp
  refine ⟨0, 2, by omega, hlen, ?_⟩
  refine .seq_cons .anchorStart (.seq_cons (.char (by simp; omega) ?_)
    (.seq_cons (.char (by simp; omega) ?_) (.seq_nil (by simp; omega))))
  · rw [List.getElem_toArray]; simp [hcs]
  · rw [List.getElem_toArray]; simp [hcs]

private theorem v1PropNamesRegex_nfa : v1PropertyNamesRegex.compiled.nfa?.isSome = true := by decide

private theorem regexMatches_charSeq {chars : Array Char} {cs : List Char} {i : Nat}
    (hlen : i + cs.length ≤ chars.size)
    (hmatch : ∀ (k : Nat) (hk : k < cs.length), chars[i + k]'(by omega) = cs[k]) :
    Regex.RegexMatches chars (.seq (cs.map .char)) i (i + cs.length) := by
  induction cs generalizing i with
  | nil => exact .seq_nil (by simpa using hlen)
  | cons c rest ih =>
    simp only [List.map_cons, List.length_cons] at hlen ⊢
    have h1 : Regex.RegexMatches chars (.char c) i (i + 1) :=
      .char (by omega) (hmatch 0 (Nat.zero_lt_succ _))
    have h2 : Regex.RegexMatches chars (.seq (rest.map .char)) (i + 1) (i + 1 + rest.length) :=
      ih (by omega) (fun k hk => by
        have hm := hmatch (k + 1) (Nat.succ_lt_succ hk)
        have heq : i + (k + 1) = i + 1 + k := by omega
        simpa [heq] using hm)
    have heq : i + 1 + rest.length = i + (rest.length + 1) := by omega
    rw [heq] at h2
    exact .seq_cons h1 h2

private theorem regexMatches_v1PropNames_nonDollar {s : String} {c : Char} {rest : List Char}
    (hcs : s.toList = c :: rest) (hne : c ≠ '$') :
    Regex.RegexMatches s.toList.toArray v1PropertyNamesRegex.compiled.pattern 0 1 := by
  have hpat : ∃ r, v1PropertyNamesRegex.compiled.pattern =
      .alt (.seq [.anchorStart, .charClass true [.single '$']]) r := ⟨_, rfl⟩
  rcases hpat with ⟨r, hr⟩
  rw [hr]
  apply Regex.RegexMatches.alt_left
  refine .seq_cons .anchorStart (.seq_cons (.charClass (by simp [hcs]) ?_) (.seq_nil (by simp [hcs])))
  rw [List.getElem_toArray]
  have h0 : s.toList[0]'(by simp [hcs]) = c := by simp [hcs]
  rw [h0]
  simp [Regex.matchCharClass, Regex.matchAtom, beq_false_of_ne hne]

private theorem regexMatches_v1PropNames_dollarKW :
    ∀ s ∈ ["$id", "$schema", "$ref", "$anchor", "$dynamicRef", "$dynamicAnchor", "$comment", "$defs"],
      Regex.RegexMatches s.toList.toArray v1PropertyNamesRegex.compiled.pattern 0 s.toList.length := by
  have hmk : ∀ (tail : String) (altPat : Regex.Pattern),
      (∀ (chars : Array Char),
        Regex.RegexMatches chars (.seq (tail.toList.map .char)) 1 (1 + tail.toList.length) →
        Regex.RegexMatches chars altPat 1 (1 + tail.toList.length)) →
      let s := "$" ++ tail
      Regex.RegexMatches s.toList.toArray
        (.seq [.anchorStart, .char '$', .group (some 1) altPat, .anchorEnd]) 0 s.toList.length := by
    intro tail altPat hwrap
    dsimp only
    have hcs : ("$" ++ tail).toList = '$' :: tail.toList := by simp [String.toList_append]
    have hlen : ("$" ++ tail).toList.length = 1 + tail.toList.length := by rw [hcs]; simp; omega
    have hseq : Regex.RegexMatches ("$" ++ tail).toList.toArray
        (.seq (tail.toList.map .char)) 1 (1 + tail.toList.length) := by
      refine regexMatches_charSeq (by simp; omega) (fun k hk => ?_)
      rw [List.getElem_toArray]
      have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
      simp [hcs, hcomm]
    refine .seq_cons .anchorStart (.seq_cons (.char (by simp) ?_)
      (.seq_cons (.group (hwrap _ hseq)) (.seq_cons ?_ (.seq_nil (by simp)))))
    · rw [List.getElem_toArray]; simp [hcs]
    · rw [← hlen]; simpa using (Regex.RegexMatches.anchorEnd (chars := ("$" ++ tail).toList.toArray))
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .alt_right (hmk "id" _ fun _ h => .alt_left h)
  · exact .alt_right (hmk "schema" _ fun _ h => .alt_right (.alt_left h))
  · exact .alt_right (hmk "ref" _ fun _ h => .alt_right (.alt_right (.alt_left h)))
  · exact .alt_right (hmk "anchor" _ fun _ h => .alt_right (.alt_right (.alt_right (.alt_left h))))
  · exact .alt_right (hmk "dynamicRef" _ fun _ h => .alt_right (.alt_right (.alt_right (.alt_right (.alt_left h)))))
  · exact .alt_right (hmk "dynamicAnchor" _ fun _ h => .alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_left h))))))
  · exact .alt_right (hmk "comment" _ fun _ h => .alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_left h)))))))
  · exact .alt_right (hmk "defs" _ fun _ h => .alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_right (.alt_left h))))))))

private theorem v1_knownKeywords_classify :
    ∀ k ∈ V1.knownKeywords,
      (["$id", "$schema", "$ref", "$anchor", "$dynamicRef", "$dynamicAnchor", "$comment", "$defs"].contains k ||
       match k.toList with | c :: _ => c != '$' | [] => false) = true := by
  decide

/-- **Theorem 4B-6**: Every v1 known keyword and every `x-*` extension keyword matches the
official v1 `propertyNames` regex
`^[^$]|^\$(id|schema|ref|anchor|dynamicRef|dynamicAnchor|comment|defs|vocabulary)$`. -/
theorem regex_test_v1PropNames {s : String}
    (h : s ∈ V1.knownKeywords ∨ s.startsWith "x-" = true) :
    Regex.test v1PropertyNamesPattern s = true := by
  rw [← v1PropertyNamesRegex_source]
  apply regex_test_of_regexMatches v1PropNamesRegex_nfa
  rcases h with hkw | hext
  · have hcl := v1_knownKeywords_classify s hkw
    rw [Bool.or_eq_true] at hcl
    rcases hcl with hdol | hnd
    · exact ⟨0, s.toList.length, Nat.zero_le _, Nat.le_refl _,
        regexMatches_v1PropNames_dollarKW s (List.contains_iff_mem.mp hdol)⟩
    · have hex : ∃ c rest, s.toList = c :: rest ∧ c ≠ '$' := by
        cases hcs : s.toList with
        | nil => rw [hcs] at hnd; cases hnd
        | cons c rest =>
          rw [hcs] at hnd
          exact ⟨c, rest, rfl, fun heq => by subst heq; simp at hnd⟩
      rcases hex with ⟨c, rest, hcs, hne⟩
      exact ⟨0, 1, by omega, by rw [hcs]; simp, regexMatches_v1PropNames_nonDollar hcs hne⟩
  · rw [String.startsWith_string_iff] at hext
    rcases hext with ⟨rest, hlist⟩
    have hcs : s.toList = 'x' :: '-' :: rest := by simpa using hlist.symm
    exact ⟨0, 1, by omega, by rw [hcs]; simp, regexMatches_v1PropNames_nonDollar hcs (by decide)⟩

end Jsonschema.Spec
