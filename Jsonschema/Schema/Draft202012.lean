module

public import Lean.Data.Json.FromToJson
public import Jsonschema.Schema.Types

@[expose] public section

namespace Jsonschema.Draft202012

/-!
# Typed JSON Schema Draft 2020-12 AST, Strict Deserializer & Round-Trip Proof

Defines the dedicated Draft 2020-12 schema type (`Draft202012.Schema`) with refined,
spec-enforced keyword types:
- `$id : Option Draft202012Id` (forbids non-empty fragments)
- `$anchor`, `$dynamicAnchor : Option Draft202012Anchor` (ASCII plain-name anchors)
- `$schema`, `$ref`, `$dynamicRef : Option UriRef`
- `$vocabulary : Option (List (UriRef × Bool))` (Draft 2020-12 only)
- `allOf`, `anyOf`, `oneOf`, `prefixItems : Option (NonEmptyList Schema)`
- `multipleOf : Option PosDecimal` (strictly positive `> 0`)
- `type : Option TypeConstraint` (non-empty, duplicate-free `SimpleType` constraint)
- `pattern : Option RegexPattern`, `patternProperties : Option (List (RegexPattern × Schema))`
  (validated & pre-compiled ECMA-262 regular expressions)
- `required : Option UniqueStrings`, `dependentRequired : Option (List (String × UniqueStrings))`
- `contentSchema : Option Schema` (typed subschema)
- `unknown : UnknownFields knownKeywords` (disjoint extension keywords for Core §7.7 annotations)

Includes strict JSON/Value deserialization (`fromValue`, `fromJson`, `parse`, `Lean.FromJson`),
lossless serialization (`toValue`, `toJson`, `Lean.ToJson`), lowering (`toCore`), and the
unconditional machine-checked round-trip theorem:
`∀ s : Draft202012.Schema, Schema.fromValue s.toValue = .ok s`.
-/

/-- All 57 recognized Draft 2020-12 keywords (Core + Applicator + Unevaluated + Validation + Format + Content + Meta-Data). -/
def knownKeywords : List String :=
  [ "$id", "$schema", "$anchor", "$dynamicAnchor", "$ref", "$dynamicRef", "$defs",
    "$vocabulary", "$comment",
    "allOf", "anyOf", "oneOf", "not", "if", "then", "else", "dependentSchemas",
    "prefixItems", "items", "contains", "maxContains", "minContains",
    "properties", "patternProperties", "additionalProperties", "propertyNames",
    "unevaluatedItems", "unevaluatedProperties",
    "type", "enum", "const",
    "multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum",
    "maxLength", "minLength", "pattern",
    "maxItems", "minItems", "uniqueItems",
    "maxProperties", "minProperties", "required", "dependentRequired",
    "format",
    "contentEncoding", "contentMediaType", "contentSchema",
    "title", "description", "default", "deprecated", "readOnly", "writeOnly", "examples" ]

/-- Polymorphic Draft 2020-12 schema object fields (instantiated at `Schema`). -/
structure Obj (S : Type) where
  -- Core
  id : Option Draft202012Id := none
  schemaUri : Option UriRef := none
  anchor : Option Draft202012Anchor := none
  dynamicAnchor : Option Draft202012Anchor := none
  ref : Option UriRef := none
  dynamicRef : Option UriRef := none
  defs : Option (List (String × S)) := none
  vocabulary : Option (List (UriRef × Bool)) := none
  comment : Option String := none
  -- In-place applicators
  allOf : Option (NonEmptyList S) := none
  anyOf : Option (NonEmptyList S) := none
  oneOf : Option (NonEmptyList S) := none
  «not» : Option S := none
  «if» : Option S := none
  «then» : Option S := none
  «else» : Option S := none
  dependentSchemas : Option (List (String × S)) := none
  -- Child applicators
  prefixItems : Option (NonEmptyList S) := none
  items : Option S := none
  contains : Option S := none
  maxContains : Option Nat := none
  minContains : Option Nat := none
  properties : Option (List (String × S)) := none
  patternProperties : Option (List (RegexPattern × S)) := none
  additionalProperties : Option S := none
  propertyNames : Option S := none
  -- Unevaluated
  unevaluatedItems : Option S := none
  unevaluatedProperties : Option S := none
  -- Validation (general)
  «type» : Option TypeConstraint := none
  «enum» : Option (List Value) := none
  «const» : Option Value := none
  -- Validation (numeric)
  multipleOf : Option PosDecimal := none
  maximum : Option Decimal := none
  exclusiveMaximum : Option Decimal := none
  minimum : Option Decimal := none
  exclusiveMinimum : Option Decimal := none
  -- Validation (string)
  maxLength : Option Nat := none
  minLength : Option Nat := none
  pattern : Option RegexPattern := none
  -- Validation (array)
  maxItems : Option Nat := none
  minItems : Option Nat := none
  uniqueItems : Option Bool := none
  -- Validation (object)
  maxProperties : Option Nat := none
  minProperties : Option Nat := none
  required : Option UniqueStrings := none
  dependentRequired : Option (List (String × UniqueStrings)) := none
  -- Format
  format : Option String := none
  -- Content
  contentEncoding : Option String := none
  contentMediaType : Option String := none
  contentSchema : Option S := none
  -- Meta-data
  title : Option String := none
  description : Option String := none
  default : Option Value := none
  deprecated : Option Bool := none
  readOnly : Option Bool := none
  writeOnly : Option Bool := none
  examples : Option (List Value) := none
  -- Unknown extension keywords (guaranteed disjoint from `knownKeywords`)
  unknown : UnknownFields knownKeywords := {}
  deriving Repr, Inhabited

/-- Typed JSON Schema Draft 2020-12 AST. -/
inductive Schema where
  | bool (b : Bool)
  | obj (o : Obj Schema)
  deriving Repr, Inhabited

abbrev SchemaObj := Obj Schema

namespace Schema

def top : Schema := .bool true
def bot : Schema := .bool false
def emptyObj : Schema := .obj {}

/-! ### `sizeOf` Subschema Bounds -/

theorem sz_defs {o : SchemaObj} {ps : List (String × Schema)} {p : String × Schema}
    (h : o.defs = some ps) (hm : p ∈ ps) : sizeOf p.2 < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := assoc_snd_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ ps
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_allOf {o : SchemaObj} {nel : NonEmptyList Schema} {s : Schema}
    (h : o.allOf = some nel) (hm : s ∈ nel.toList) : sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := nel_mem_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ nel
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_anyOf {o : SchemaObj} {nel : NonEmptyList Schema} {s : Schema}
    (h : o.anyOf = some nel) (hm : s ∈ nel.toList) : sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := nel_mem_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ nel
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_oneOf {o : SchemaObj} {nel : NonEmptyList Schema} {s : Schema}
    (h : o.oneOf = some nel) (hm : s ∈ nel.toList) : sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := nel_mem_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ nel
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_not {o : SchemaObj} {s : Schema} (h : o.«not» = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_if {o : SchemaObj} {s : Schema} (h : o.«if» = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_then {o : SchemaObj} {s : Schema} (h : o.«then» = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_else {o : SchemaObj} {s : Schema} (h : o.«else» = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_dep {o : SchemaObj} {ps : List (String × Schema)} {p : String × Schema}
    (h : o.dependentSchemas = some ps) (hm : p ∈ ps) : sizeOf p.2 < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := assoc_snd_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ ps
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_prefix {o : SchemaObj} {nel : NonEmptyList Schema} {s : Schema}
    (h : o.prefixItems = some nel) (hm : s ∈ nel.toList) : sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := nel_mem_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ nel
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_items {o : SchemaObj} {s : Schema} (h : o.items = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_contains {o : SchemaObj} {s : Schema} (h : o.contains = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_props {o : SchemaObj} {ps : List (String × Schema)} {p : String × Schema}
    (h : o.properties = some ps) (hm : p ∈ ps) : sizeOf p.2 < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := assoc_snd_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ ps
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_patProps {o : SchemaObj} {ps : List (RegexPattern × Schema)} {p : RegexPattern × Schema}
    (h : o.patternProperties = some ps) (hm : p ∈ ps) : sizeOf p.2 < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := assoc_snd_sizeOf_lt hm
  have h2 := @opt_some_sizeOf_lt _ _ ps
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_addProps {o : SchemaObj} {s : Schema} (h : o.additionalProperties = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_propNames {o : SchemaObj} {s : Schema} (h : o.propertyNames = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_unevItems {o : SchemaObj} {s : Schema} (h : o.unevaluatedItems = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_unevProps {o : SchemaObj} {s : Schema} (h : o.unevaluatedProperties = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

theorem sz_contentSchema {o : SchemaObj} {s : Schema} (h : o.contentSchema = some s) :
    sizeOf s < sizeOf (Schema.obj o) := by
  cases o; simp only at h; subst h
  have h1 := @opt_some_sizeOf_lt _ _ s
  simp only [Schema.obj.sizeOf_spec, Obj.mk.sizeOf_spec]; omega

/-! ### Lossless Serialization (`toValue` / `toJson`) -/

/-- Serialize a Draft 2020-12 `Schema` losslessly to a `Value`. -/
def toValue : Schema → Value
  | .bool b => .bool b
  | .obj o =>
    let fields : List (String × Option Value) := [
      ("$id", o.id.map Draft202012Id.toValue),
      ("$schema", o.schemaUri.map UriRef.toValue),
      ("$anchor", o.anchor.map Draft202012Anchor.toValue),
      ("$dynamicAnchor", o.dynamicAnchor.map Draft202012Anchor.toValue),
      ("$ref", o.ref.map UriRef.toValue),
      ("$dynamicRef", o.dynamicRef.map UriRef.toValue),
      ("$defs", optMapSize o.defs fun ps h => .obj (listMapSize ps fun p hm => have := sz_defs h hm; (p.1, toValue p.2))),
      ("$vocabulary", o.vocabulary.map fun vs => .obj (vs.map fun (u, b) => (u.raw, .bool b))),
      ("$comment", o.comment.map Value.str),
      ("allOf", optMapSize o.allOf fun nel h => .arr (listMapSize nel.toList fun s hm => have := sz_allOf h hm; toValue s)),
      ("anyOf", optMapSize o.anyOf fun nel h => .arr (listMapSize nel.toList fun s hm => have := sz_anyOf h hm; toValue s)),
      ("oneOf", optMapSize o.oneOf fun nel h => .arr (listMapSize nel.toList fun s hm => have := sz_oneOf h hm; toValue s)),
      ("not", optMapSize o.«not» fun s h => have := sz_not h; toValue s),
      ("if", optMapSize o.«if» fun s h => have := sz_if h; toValue s),
      ("then", optMapSize o.«then» fun s h => have := sz_then h; toValue s),
      ("else", optMapSize o.«else» fun s h => have := sz_else h; toValue s),
      ("dependentSchemas", optMapSize o.dependentSchemas fun ps h => .obj (listMapSize ps fun p hm => have := sz_dep h hm; (p.1, toValue p.2))),
      ("prefixItems", optMapSize o.prefixItems fun nel h => .arr (listMapSize nel.toList fun s hm => have := sz_prefix h hm; toValue s)),
      ("items", optMapSize o.items fun s h => have := sz_items h; toValue s),
      ("contains", optMapSize o.contains fun s h => have := sz_contains h; toValue s),
      ("maxContains", o.maxContains.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("minContains", o.minContains.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("properties", optMapSize o.properties fun ps h => .obj (listMapSize ps fun p hm => have := sz_props h hm; (p.1, toValue p.2))),
      ("patternProperties", optMapSize o.patternProperties fun ps h => .obj (listMapSize ps fun p hm => have := sz_patProps h hm; (p.1.source, toValue p.2))),
      ("additionalProperties", optMapSize o.additionalProperties fun s h => have := sz_addProps h; toValue s),
      ("propertyNames", optMapSize o.propertyNames fun s h => have := sz_propNames h; toValue s),
      ("unevaluatedItems", optMapSize o.unevaluatedItems fun s h => have := sz_unevItems h; toValue s),
      ("unevaluatedProperties", optMapSize o.unevaluatedProperties fun s h => have := sz_unevProps h; toValue s),
      ("type", o.«type».map TypeConstraint.toValue),
      ("enum", o.«enum».map Value.arr),
      ("const", o.«const»),
      ("multipleOf", o.multipleOf.map PosDecimal.toValue),
      ("maximum", o.maximum.map Value.num),
      ("exclusiveMaximum", o.exclusiveMaximum.map Value.num),
      ("minimum", o.minimum.map Value.num),
      ("exclusiveMinimum", o.exclusiveMinimum.map Value.num),
      ("maxLength", o.maxLength.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("minLength", o.minLength.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("pattern", o.pattern.map RegexPattern.toValue),
      ("maxItems", o.maxItems.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("minItems", o.minItems.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("uniqueItems", o.uniqueItems.map Value.bool),
      ("maxProperties", o.maxProperties.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("minProperties", o.minProperties.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
      ("required", o.required.map UniqueStrings.toValue),
      ("dependentRequired", o.dependentRequired.map fun ds => .obj (ds.map fun (k, u) => (k, u.toValue))),
      ("format", o.format.map Value.str),
      ("contentEncoding", o.contentEncoding.map Value.str),
      ("contentMediaType", o.contentMediaType.map Value.str),
      ("contentSchema", optMapSize o.contentSchema fun s h => have := sz_contentSchema h; toValue s),
      ("title", o.title.map Value.str),
      ("description", o.description.map Value.str),
      ("default", o.default),
      ("deprecated", o.deprecated.map Value.bool),
      ("readOnly", o.readOnly.map Value.bool),
      ("writeOnly", o.writeOnly.map Value.bool),
      ("examples", o.examples.map Value.arr)
    ]
    .obj (emitOptFields fields ++ o.unknown.entries)
termination_by s => sizeOf s
decreasing_by all_goals exact this

/-- Clean non-dependent table of serialized Draft 2020-12 fields for proofs. -/
def toValueFields (o : SchemaObj) : List (String × Option Value) := [
  ("$id", o.id.map Draft202012Id.toValue),
  ("$schema", o.schemaUri.map UriRef.toValue),
  ("$anchor", o.anchor.map Draft202012Anchor.toValue),
  ("$dynamicAnchor", o.dynamicAnchor.map Draft202012Anchor.toValue),
  ("$ref", o.ref.map UriRef.toValue),
  ("$dynamicRef", o.dynamicRef.map UriRef.toValue),
  ("$defs", o.defs.map fun ps => .obj (ps.map fun p => (p.1, toValue p.2))),
  ("$vocabulary", o.vocabulary.map fun vs => .obj (vs.map fun (u, b) => (u.raw, .bool b))),
  ("$comment", o.comment.map Value.str),
  ("allOf", o.allOf.map fun nel => .arr (nel.toList.map toValue)),
  ("anyOf", o.anyOf.map fun nel => .arr (nel.toList.map toValue)),
  ("oneOf", o.oneOf.map fun nel => .arr (nel.toList.map toValue)),
  ("not", o.«not».map toValue),
  ("if", o.«if».map toValue),
  ("then", o.«then».map toValue),
  ("else", o.«else».map toValue),
  ("dependentSchemas", o.dependentSchemas.map fun ps => .obj (ps.map fun p => (p.1, toValue p.2))),
  ("prefixItems", o.prefixItems.map fun nel => .arr (nel.toList.map toValue)),
  ("items", o.items.map toValue),
  ("contains", o.contains.map toValue),
  ("maxContains", o.maxContains.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("minContains", o.minContains.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("properties", o.properties.map fun ps => .obj (ps.map fun p => (p.1, toValue p.2))),
  ("patternProperties", o.patternProperties.map fun ps => .obj (ps.map fun p => (p.1.source, toValue p.2))),
  ("additionalProperties", o.additionalProperties.map toValue),
  ("propertyNames", o.propertyNames.map toValue),
  ("unevaluatedItems", o.unevaluatedItems.map toValue),
  ("unevaluatedProperties", o.unevaluatedProperties.map toValue),
  ("type", o.«type».map TypeConstraint.toValue),
  ("enum", o.«enum».map Value.arr),
  ("const", o.«const»),
  ("multipleOf", o.multipleOf.map PosDecimal.toValue),
  ("maximum", o.maximum.map Value.num),
  ("exclusiveMaximum", o.exclusiveMaximum.map Value.num),
  ("minimum", o.minimum.map Value.num),
  ("exclusiveMinimum", o.exclusiveMinimum.map Value.num),
  ("maxLength", o.maxLength.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("minLength", o.minLength.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("pattern", o.pattern.map RegexPattern.toValue),
  ("maxItems", o.maxItems.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("minItems", o.minItems.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("uniqueItems", o.uniqueItems.map Value.bool),
  ("maxProperties", o.maxProperties.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("minProperties", o.minProperties.map fun n => .num (Decimal.ofInt (Int.ofNat n))),
  ("required", o.required.map UniqueStrings.toValue),
  ("dependentRequired", o.dependentRequired.map fun ds => .obj (ds.map fun (k, u) => (k, u.toValue))),
  ("format", o.format.map Value.str),
  ("contentEncoding", o.contentEncoding.map Value.str),
  ("contentMediaType", o.contentMediaType.map Value.str),
  ("contentSchema", o.contentSchema.map toValue),
  ("title", o.title.map Value.str),
  ("description", o.description.map Value.str),
  ("default", o.default),
  ("deprecated", o.deprecated.map Value.bool),
  ("readOnly", o.readOnly.map Value.bool),
  ("writeOnly", o.writeOnly.map Value.bool),
  ("examples", o.examples.map Value.arr)
]

theorem toValue_bool (b : Bool) : toValue (.bool b) = .bool b := by
  rw [toValue.eq_def]

theorem toValue_obj_unfold (o : SchemaObj) :
    toValue (.obj o) = .obj (emitOptFields (toValueFields o) ++ o.unknown.entries) := by
  rw [toValue.eq_def]
  simp only [toValueFields, optMapSize_eq, listMapSize_eq]

def toJson (s : Schema) : Lean.Json := s.toValue.toJson

instance : Lean.ToJson Schema := ⟨toJson⟩

/-! ### Lossless Lowering to Shared Verified Core AST (`toCore`) -/

/-- Lower a typed Draft 2020-12 `Schema` into the shared verified core `Jsonschema.Schema`. -/
def toCore : Schema → Jsonschema.Schema
  | .bool b => .bool b
  | .obj o =>
    .obj {
      id := o.id.map (·.raw)
      schemaUri := o.schemaUri.map (·.raw)
      anchor := o.anchor.map (·.name)
      dynamicAnchor := o.dynamicAnchor.map (·.name)
      ref := o.ref.map (·.raw)
      dynamicRef := o.dynamicRef.map (·.raw)
      defs := (optMapSize o.defs fun ps h => listMapSize ps fun p hm => have := sz_defs h hm; (p.1, toCore p.2)).getD []
      vocabulary := o.vocabulary.map (List.map fun (u, b) => (u.raw, b))
      comment := o.comment
      allOf := optMapSize o.allOf fun nel h => listMapSize nel.toList fun s hm => have := sz_allOf h hm; toCore s
      anyOf := optMapSize o.anyOf fun nel h => listMapSize nel.toList fun s hm => have := sz_anyOf h hm; toCore s
      oneOf := optMapSize o.oneOf fun nel h => listMapSize nel.toList fun s hm => have := sz_oneOf h hm; toCore s
      «not» := optMapSize o.«not» fun s h => have := sz_not h; toCore s
      «if» := optMapSize o.«if» fun s h => have := sz_if h; toCore s
      «then» := optMapSize o.«then» fun s h => have := sz_then h; toCore s
      «else» := optMapSize o.«else» fun s h => have := sz_else h; toCore s
      dependentSchemas := optMapSize o.dependentSchemas fun ps h => listMapSize ps fun p hm => have := sz_dep h hm; (p.1, toCore p.2)
      prefixItems := optMapSize o.prefixItems fun nel h => listMapSize nel.toList fun s hm => have := sz_prefix h hm; toCore s
      items := optMapSize o.items fun s h => have := sz_items h; toCore s
      contains := optMapSize o.contains fun s h => have := sz_contains h; toCore s
      maxContains := o.maxContains
      minContains := o.minContains
      properties := optMapSize o.properties fun ps h => listMapSize ps fun p hm => have := sz_props h hm; (p.1, toCore p.2)
      patternProperties := optMapSize o.patternProperties fun ps h => listMapSize ps fun p hm => have := sz_patProps h hm; (p.1.source, toCore p.2)
      additionalProperties := optMapSize o.additionalProperties fun s h => have := sz_addProps h; toCore s
      propertyNames := optMapSize o.propertyNames fun s h => have := sz_propNames h; toCore s
      unevaluatedItems := optMapSize o.unevaluatedItems fun s h => have := sz_unevItems h; toCore s
      unevaluatedProperties := optMapSize o.unevaluatedProperties fun s h => have := sz_unevProps h; toCore s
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
      contentSchema := o.contentSchema.map toValue
      title := o.title
      description := o.description
      default := o.default
      deprecated := o.deprecated
      readOnly := o.readOnly
      writeOnly := o.writeOnly
      examples := o.examples
      unknown := o.unknown.entries
    }
termination_by s => sizeOf s
decreasing_by all_goals exact this

theorem toCore_bool (b : Bool) : toCore (.bool b) = .bool b := by
  rw [toCore.eq_def]

def toCoreObj (o : SchemaObj) : Jsonschema.SchemaObj :=
  { id := o.id.map (·.raw)
    schemaUri := o.schemaUri.map (·.raw)
    anchor := o.anchor.map (·.name)
    dynamicAnchor := o.dynamicAnchor.map (·.name)
    ref := o.ref.map (·.raw)
    dynamicRef := o.dynamicRef.map (·.raw)
    defs := (o.defs.map (List.map fun p => (p.1, toCore p.2))).getD []
    vocabulary := o.vocabulary.map (List.map fun (u, b) => (u.raw, b))
    comment := o.comment
    allOf := o.allOf.map (fun nel => nel.toList.map toCore)
    anyOf := o.anyOf.map (fun nel => nel.toList.map toCore)
    oneOf := o.oneOf.map (fun nel => nel.toList.map toCore)
    «not» := o.«not».map toCore
    «if» := o.«if».map toCore
    «then» := o.«then».map toCore
    «else» := o.«else».map toCore
    dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, toCore p.2))
    prefixItems := o.prefixItems.map (fun nel => nel.toList.map toCore)
    items := o.items.map toCore
    contains := o.contains.map toCore
    maxContains := o.maxContains
    minContains := o.minContains
    properties := o.properties.map (List.map fun p => (p.1, toCore p.2))
    patternProperties := o.patternProperties.map (List.map fun p => (p.1.source, toCore p.2))
    additionalProperties := o.additionalProperties.map toCore
    propertyNames := o.propertyNames.map toCore
    unevaluatedItems := o.unevaluatedItems.map toCore
    unevaluatedProperties := o.unevaluatedProperties.map toCore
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
    contentSchema := o.contentSchema.map toValue
    title := o.title
    description := o.description
    default := o.default
    deprecated := o.deprecated
    readOnly := o.readOnly
    writeOnly := o.writeOnly
    examples := o.examples
    unknown := o.unknown.entries }

theorem toCore_obj_unfold (o : SchemaObj) : toCore (.obj o) = .obj (toCoreObj o) := by
  rw [toCore.eq_def]
  simp only [toCoreObj, optMapSize_eq, listMapSize_eq]

/-! ### Strict Draft 2020-12 Deserializer (`fromValue` / `fromJson` / `parse`) -/

/-- Strictly deserialize a `Value` at JSON Pointer `ptr` into a `Draft202012.Schema`. -/
def fromValueAux (ptr : JsonPointer) : (v : Value) → Except SchemaError Schema
  | .bool b => .ok (.bool b)
  | .obj fs => do
    let id ← parseOptField fs ptr "$id" Draft202012Id.ofValue
    let schemaUri ← parseOptField fs ptr "$schema" UriRef.ofValue
    let anchor ← parseOptField fs ptr "$anchor" Draft202012Anchor.ofValue
    let dynamicAnchor ← parseOptField fs ptr "$dynamicAnchor" Draft202012Anchor.ofValue
    let ref ← parseOptField fs ptr "$ref" UriRef.ofValue
    let dynamicRef ← parseOptField fs ptr "$dynamicRef" UriRef.ofValue
    let defs ← parseMapFieldH fs ptr "$defs" fun mfs h p hp p' =>
      have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' p.2
    let vocabulary ← parseOptField fs ptr "$vocabulary" parseVocabValue
    let comment ← parseOptField fs ptr "$comment" parseStrValue
    let allOf ← parseNelFieldH fs ptr "allOf" fun xs h x hx p' =>
      have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' x
    let anyOf ← parseNelFieldH fs ptr "anyOf" fun xs h x hx p' =>
      have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' x
    let oneOf ← parseNelFieldH fs ptr "oneOf" fun xs h x hx p' =>
      have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' x
    let snot ← parseSubFieldH fs ptr "not" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let sif ← parseSubFieldH fs ptr "if" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let sthen ← parseSubFieldH fs ptr "then" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let selse ← parseSubFieldH fs ptr "else" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let dependentSchemas ← parseMapFieldH fs ptr "dependentSchemas" fun mfs h p hp p' =>
      have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' p.2
    let prefixItems ← parseNelFieldH fs ptr "prefixItems" fun xs h x hx p' =>
      have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' x
    let items ← parseSubFieldH fs ptr "items" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let contains ← parseSubFieldH fs ptr "contains" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let maxContains ← parseOptField fs ptr "maxContains" parseNatValue
    let minContains ← parseOptField fs ptr "minContains" parseNatValue
    let properties ← parseMapFieldH fs ptr "properties" fun mfs h p hp p' =>
      have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' p.2
    let patternProperties ← parsePatMapFieldH fs ptr "patternProperties" fun mfs h p hp p' =>
      have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
      fromValueAux p' p.2
    let additionalProperties ← parseSubFieldH fs ptr "additionalProperties" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let propertyNames ← parseSubFieldH fs ptr "propertyNames" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let unevaluatedItems ← parseSubFieldH fs ptr "unevaluatedItems" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let unevaluatedProperties ← parseSubFieldH fs ptr "unevaluatedProperties" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let stype ← parseOptField fs ptr "type" TypeConstraint.ofValue
    let senum ← parseOptField fs ptr "enum" parseArrValue
    let sconst : Option Value := Value.lookupField fs "const"
    let multipleOf ← parseOptField fs ptr "multipleOf" PosDecimal.ofValue
    let maximum ← parseOptField fs ptr "maximum" parseDecValue
    let exclusiveMaximum ← parseOptField fs ptr "exclusiveMaximum" parseDecValue
    let minimum ← parseOptField fs ptr "minimum" parseDecValue
    let exclusiveMinimum ← parseOptField fs ptr "exclusiveMinimum" parseDecValue
    let maxLength ← parseOptField fs ptr "maxLength" parseNatValue
    let minLength ← parseOptField fs ptr "minLength" parseNatValue
    let pattern ← parseOptField fs ptr "pattern" RegexPattern.ofValue
    let maxItems ← parseOptField fs ptr "maxItems" parseNatValue
    let minItems ← parseOptField fs ptr "minItems" parseNatValue
    let uniqueItems ← parseOptField fs ptr "uniqueItems" parseBoolValue
    let maxProperties ← parseOptField fs ptr "maxProperties" parseNatValue
    let minProperties ← parseOptField fs ptr "minProperties" parseNatValue
    let required ← parseOptField fs ptr "required" UniqueStrings.ofValue
    let dependentRequired ← parseOptField fs ptr "dependentRequired" parseDepReqValue
    let format ← parseOptField fs ptr "format" parseStrValue
    let contentEncoding ← parseOptField fs ptr "contentEncoding" parseStrValue
    let contentMediaType ← parseOptField fs ptr "contentMediaType" parseStrValue
    let contentSchema ← parseSubFieldH fs ptr "contentSchema" fun sub h p' =>
      have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
      fromValueAux p' sub
    let title ← parseOptField fs ptr "title" parseStrValue
    let description ← parseOptField fs ptr "description" parseStrValue
    let default : Option Value := Value.lookupField fs "default"
    let deprecated ← parseOptField fs ptr "deprecated" parseBoolValue
    let readOnly ← parseOptField fs ptr "readOnly" parseBoolValue
    let writeOnly ← parseOptField fs ptr "writeOnly" parseBoolValue
    let examples ← parseOptField fs ptr "examples" parseArrValue
    let unknown := UnknownFields.filterFrom knownKeywords fs
    return .obj {
      id, schemaUri, anchor, dynamicAnchor, ref, dynamicRef, defs, vocabulary, comment,
      allOf, anyOf, oneOf, «not» := snot, «if» := sif, «then» := sthen, «else» := selse,
      dependentSchemas, prefixItems, items, contains, maxContains, minContains,
      properties, patternProperties, additionalProperties, propertyNames,
      unevaluatedItems, unevaluatedProperties,
      «type» := stype, «enum» := senum, «const» := sconst,
      multipleOf, maximum, exclusiveMaximum, minimum, exclusiveMinimum,
      maxLength, minLength, pattern, maxItems, minItems, uniqueItems,
      maxProperties, minProperties, required, dependentRequired,
      format, contentEncoding, contentMediaType, contentSchema,
      title, description, default, deprecated, readOnly, writeOnly, examples, unknown
    }
  | _ => .error (SchemaError.atPtr ptr "JSON Schema must be a boolean or an object")
termination_by v => v.size

/-- Strictly deserialize a `Value` into a `Draft202012.Schema`. -/
def fromValue (v : Value) : Except SchemaError Schema :=
  fromValueAux JsonPointer.empty v

/-- Strictly deserialize a `Lean.Json` into a `Draft202012.Schema`. -/
def fromJson (j : Lean.Json) : Except SchemaError Schema :=
  fromValue (Value.ofJson j)

/-- Parse a JSON string and strictly deserialize it into a `Draft202012.Schema`. -/
def parse (s : String) : Except SchemaError Schema :=
  match Value.parse s with
  | .error e => .error (SchemaError.atPtr JsonPointer.empty s!"JSON parse error: {e}")
  | .ok v => fromValue v

instance : Lean.FromJson Schema where
  fromJson? j :=
    match fromJson j with
    | .ok s => .ok s
    | .error e => .error (toString e)

/-! ### Unconditional Machine-Checked Round-Trip Theorem -/

private theorem toValueFields_distinct (o : SchemaObj) :
    allDistinct ((toValueFields o).map Prod.fst) = true := by
  simp only [toValueFields, List.map_cons, List.map_nil]
  decide

private theorem toValueFields_all_known (o : SchemaObj) :
    (toValueFields o).all (fun p => knownKeywords.contains p.1) = true := by
  simp only [toValueFields, List.all_cons, List.all_nil]
  decide

/--
**Master Serialization Round-Trip Theorem (Draft 2020-12)**:
For EVERY `Draft202012.Schema`, serializing to `Value` and strictly deserializing back
succeeds and recovers the exact original typed schema!
-/
theorem fromValueAux_toValue (ptr : JsonPointer) (s : Schema) :
    fromValueAux ptr s.toValue = .ok s := by
  have hstrong : ∀ (n : Nat) (s : Schema) (ptr : JsonPointer), sizeOf s ≤ n →
      fromValueAux ptr s.toValue = .ok s := by
    intro n
    induction n with
    | zero =>
      intro s _ hle
      cases s with
      | bool _ => simp only [Schema.bool.sizeOf_spec] at hle; omega
      | obj _ => simp only [Schema.obj.sizeOf_spec] at hle; omega
    | succ k ih =>
      intro s ptr hle
      cases s with
      | bool b =>
        rw [toValue_bool, fromValueAux.eq_def]
      | obj o =>
        rw [toValue_obj_unfold, fromValueAux.eq_def]
        dsimp only
        let fields := toValueFields o
        let fs := emitOptFields fields ++ o.unknown.entries
        change (do
          let id ← parseOptField fs ptr "$id" Draft202012Id.ofValue
          let schemaUri ← parseOptField fs ptr "$schema" UriRef.ofValue
          let anchor ← parseOptField fs ptr "$anchor" Draft202012Anchor.ofValue
          let dynamicAnchor ← parseOptField fs ptr "$dynamicAnchor" Draft202012Anchor.ofValue
          let ref ← parseOptField fs ptr "$ref" UriRef.ofValue
          let dynamicRef ← parseOptField fs ptr "$dynamicRef" UriRef.ofValue
          let defs ← parseMapFieldH fs ptr "$defs" fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2
          let vocabulary ← parseOptField fs ptr "$vocabulary" parseVocabValue
          let comment ← parseOptField fs ptr "$comment" parseStrValue
          let allOf ← parseNelFieldH fs ptr "allOf" fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x
          let anyOf ← parseNelFieldH fs ptr "anyOf" fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x
          let oneOf ← parseNelFieldH fs ptr "oneOf" fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x
          let snot ← parseSubFieldH fs ptr "not" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let sif ← parseSubFieldH fs ptr "if" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let sthen ← parseSubFieldH fs ptr "then" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let selse ← parseSubFieldH fs ptr "else" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let dependentSchemas ← parseMapFieldH fs ptr "dependentSchemas" fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2
          let prefixItems ← parseNelFieldH fs ptr "prefixItems" fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x
          let items ← parseSubFieldH fs ptr "items" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let contains ← parseSubFieldH fs ptr "contains" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let maxContains ← parseOptField fs ptr "maxContains" parseNatValue
          let minContains ← parseOptField fs ptr "minContains" parseNatValue
          let properties ← parseMapFieldH fs ptr "properties" fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2
          let patternProperties ← parsePatMapFieldH fs ptr "patternProperties" fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2
          let additionalProperties ← parseSubFieldH fs ptr "additionalProperties" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let propertyNames ← parseSubFieldH fs ptr "propertyNames" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let unevaluatedItems ← parseSubFieldH fs ptr "unevaluatedItems" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let unevaluatedProperties ← parseSubFieldH fs ptr "unevaluatedProperties" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let stype ← parseOptField fs ptr "type" TypeConstraint.ofValue
          let senum ← parseOptField fs ptr "enum" parseArrValue
          let sconst : Option Value := Value.lookupField fs "const"
          let multipleOf ← parseOptField fs ptr "multipleOf" PosDecimal.ofValue
          let maximum ← parseOptField fs ptr "maximum" parseDecValue
          let exclusiveMaximum ← parseOptField fs ptr "exclusiveMaximum" parseDecValue
          let minimum ← parseOptField fs ptr "minimum" parseDecValue
          let exclusiveMinimum ← parseOptField fs ptr "exclusiveMinimum" parseDecValue
          let maxLength ← parseOptField fs ptr "maxLength" parseNatValue
          let minLength ← parseOptField fs ptr "minLength" parseNatValue
          let pattern ← parseOptField fs ptr "pattern" RegexPattern.ofValue
          let maxItems ← parseOptField fs ptr "maxItems" parseNatValue
          let minItems ← parseOptField fs ptr "minItems" parseNatValue
          let uniqueItems ← parseOptField fs ptr "uniqueItems" parseBoolValue
          let maxProperties ← parseOptField fs ptr "maxProperties" parseNatValue
          let minProperties ← parseOptField fs ptr "minProperties" parseNatValue
          let required ← parseOptField fs ptr "required" UniqueStrings.ofValue
          let dependentRequired ← parseOptField fs ptr "dependentRequired" parseDepReqValue
          let format ← parseOptField fs ptr "format" parseStrValue
          let contentEncoding ← parseOptField fs ptr "contentEncoding" parseStrValue
          let contentMediaType ← parseOptField fs ptr "contentMediaType" parseStrValue
          let contentSchema ← parseSubFieldH fs ptr "contentSchema" fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub
          let title ← parseOptField fs ptr "title" parseStrValue
          let description ← parseOptField fs ptr "description" parseStrValue
          let default : Option Value := Value.lookupField fs "default"
          let deprecated ← parseOptField fs ptr "deprecated" parseBoolValue
          let readOnly ← parseOptField fs ptr "readOnly" parseBoolValue
          let writeOnly ← parseOptField fs ptr "writeOnly" parseBoolValue
          let examples ← parseOptField fs ptr "examples" parseArrValue
          let unknown := UnknownFields.filterFrom knownKeywords fs
          return Schema.obj {
            id, schemaUri, anchor, dynamicAnchor, ref, dynamicRef, defs, vocabulary, comment,
            allOf, anyOf, oneOf, «not» := snot, «if» := sif, «then» := sthen, «else» := selse,
            dependentSchemas, prefixItems, items, contains, maxContains, minContains,
            properties, patternProperties, additionalProperties, propertyNames,
            unevaluatedItems, unevaluatedProperties,
            «type» := stype, «enum» := senum, «const» := sconst,
            multipleOf, maximum, exclusiveMaximum, minimum, exclusiveMinimum,
            maxLength, minLength, pattern, maxItems, minItems, uniqueItems,
            maxProperties, minProperties, required, dependentRequired,
            format, contentEncoding, contentMediaType, contentSchema,
            title, description, default, deprecated, readOnly, writeOnly, examples, unknown
          }) = .ok (.obj o)
        have hdist : allDistinct (fields.map Prod.fst) = true := toValueFields_distinct o
        have hknown : fields.all (fun p => knownKeywords.contains p.1) = true := toValueFields_all_known o
        have hlk : ∀ (key : String) (ov : Option Value),
            (key, ov) ∈ fields → knownKeywords.contains key = true →
            Value.lookupField fs key = ov := fun key ov hmem hk =>
          lookupField_emitOptFields_mem fields hdist hmem (UnknownFields.lookupField_entries_none o.unknown hk)
        have ihSub : ∀ (sub : Schema) (p : JsonPointer), sizeOf sub < sizeOf (Schema.obj o) →
            fromValueAux p sub.toValue = .ok sub := fun sub p hlt => ih sub p (by omega)
        have h_id : parseOptField fs ptr "$id" Draft202012Id.ofValue = .ok o.id :=
          parseOptField_eq_ok (hlk "$id" _ (by simp [fields, toValueFields]) rfl) (Draft202012Id.ofValue_toValue _)
        have h_schema : parseOptField fs ptr "$schema" UriRef.ofValue = .ok o.schemaUri :=
          parseOptField_eq_ok (hlk "$schema" _ (by simp [fields, toValueFields]) rfl) (UriRef.ofValue_toValue _)
        have h_anchor : parseOptField fs ptr "$anchor" Draft202012Anchor.ofValue = .ok o.anchor :=
          parseOptField_eq_ok (hlk "$anchor" _ (by simp [fields, toValueFields]) rfl) (Draft202012Anchor.ofValue_toValue _)
        have h_danchor : parseOptField fs ptr "$dynamicAnchor" Draft202012Anchor.ofValue = .ok o.dynamicAnchor :=
          parseOptField_eq_ok (hlk "$dynamicAnchor" _ (by simp [fields, toValueFields]) rfl) (Draft202012Anchor.ofValue_toValue _)
        have h_ref : parseOptField fs ptr "$ref" UriRef.ofValue = .ok o.ref :=
          parseOptField_eq_ok (hlk "$ref" _ (by simp [fields, toValueFields]) rfl) (UriRef.ofValue_toValue _)
        have h_dref : parseOptField fs ptr "$dynamicRef" UriRef.ofValue = .ok o.dynamicRef :=
          parseOptField_eq_ok (hlk "$dynamicRef" _ (by simp [fields, toValueFields]) rfl) (UriRef.ofValue_toValue _)
        have h_defs : parseMapFieldH fs ptr "$defs" (fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2) = .ok o.defs :=
          parseMapFieldH_eq_ok (hlk "$defs" _ (by simp [fields, toValueFields]) rfl) _
            (fun ps hps _ p hp p' => ihSub p.2 p' (sz_defs hps hp))
        have h_vocab : parseOptField fs ptr "$vocabulary" parseVocabValue = .ok o.vocabulary :=
          parseOptField_eq_ok (hlk "$vocabulary" _ (by simp [fields, toValueFields]) rfl) (parseVocabValue_toValue _)
        have h_comment : parseOptField fs ptr "$comment" parseStrValue = .ok o.comment :=
          parseOptField_eq_ok (hlk "$comment" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_allOf : parseNelFieldH fs ptr "allOf" (fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x) = .ok o.allOf :=
          parseNelFieldH_eq_ok (hlk "allOf" _ (by simp [fields, toValueFields]) rfl) _
            (fun nel hnel _ a ha p' => ihSub a p' (sz_allOf hnel ha))
        have h_anyOf : parseNelFieldH fs ptr "anyOf" (fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x) = .ok o.anyOf :=
          parseNelFieldH_eq_ok (hlk "anyOf" _ (by simp [fields, toValueFields]) rfl) _
            (fun nel hnel _ a ha p' => ihSub a p' (sz_anyOf hnel ha))
        have h_oneOf : parseNelFieldH fs ptr "oneOf" (fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x) = .ok o.oneOf :=
          parseNelFieldH_eq_ok (hlk "oneOf" _ (by simp [fields, toValueFields]) rfl) _
            (fun nel hnel _ a ha p' => ihSub a p' (sz_oneOf hnel ha))
        have h_not : parseSubFieldH fs ptr "not" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.«not» :=
          parseSubFieldH_eq_ok (hlk "not" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_not hsub))
        have h_if : parseSubFieldH fs ptr "if" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.«if» :=
          parseSubFieldH_eq_ok (hlk "if" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_if hsub))
        have h_then : parseSubFieldH fs ptr "then" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.«then» :=
          parseSubFieldH_eq_ok (hlk "then" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_then hsub))
        have h_else : parseSubFieldH fs ptr "else" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.«else» :=
          parseSubFieldH_eq_ok (hlk "else" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_else hsub))
        have h_dep : parseMapFieldH fs ptr "dependentSchemas" (fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2) = .ok o.dependentSchemas :=
          parseMapFieldH_eq_ok (hlk "dependentSchemas" _ (by simp [fields, toValueFields]) rfl) _
            (fun ps hps _ p hp p' => ihSub p.2 p' (sz_dep hps hp))
        have h_pre : parseNelFieldH fs ptr "prefixItems" (fun xs h x hx p' =>
            have _ := Nat.lt_trans (Value.size_lt_arr hx) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' x) = .ok o.prefixItems :=
          parseNelFieldH_eq_ok (hlk "prefixItems" _ (by simp [fields, toValueFields]) rfl) _
            (fun nel hnel _ a ha p' => ihSub a p' (sz_prefix hnel ha))
        have h_items : parseSubFieldH fs ptr "items" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.items :=
          parseSubFieldH_eq_ok (hlk "items" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_items hsub))
        have h_contains : parseSubFieldH fs ptr "contains" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.contains :=
          parseSubFieldH_eq_ok (hlk "contains" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_contains hsub))
        have h_maxC : parseOptField fs ptr "maxContains" parseNatValue = .ok o.maxContains :=
          parseOptField_eq_ok (hlk "maxContains" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_minC : parseOptField fs ptr "minContains" parseNatValue = .ok o.minContains :=
          parseOptField_eq_ok (hlk "minContains" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_props : parseMapFieldH fs ptr "properties" (fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2) = .ok o.properties :=
          parseMapFieldH_eq_ok (hlk "properties" _ (by simp [fields, toValueFields]) rfl) _
            (fun ps hps _ p hp p' => ihSub p.2 p' (sz_props hps hp))
        have h_patProps : parsePatMapFieldH fs ptr "patternProperties" (fun mfs h p hp p' =>
            have _ := Nat.lt_trans (Value.size_lt_obj_val hp) (Value.size_lt_obj_val (Value.mem_of_lookupField h))
            fromValueAux p' p.2) = .ok o.patternProperties :=
          parsePatMapFieldH_eq_ok (hlk "patternProperties" _ (by simp [fields, toValueFields]) rfl) _
            (fun ps hps _ p hp p' => ihSub p.2 p' (sz_patProps hps hp))
        have h_addProps : parseSubFieldH fs ptr "additionalProperties" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.additionalProperties :=
          parseSubFieldH_eq_ok (hlk "additionalProperties" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_addProps hsub))
        have h_propNames : parseSubFieldH fs ptr "propertyNames" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.propertyNames :=
          parseSubFieldH_eq_ok (hlk "propertyNames" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_propNames hsub))
        have h_unevI : parseSubFieldH fs ptr "unevaluatedItems" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.unevaluatedItems :=
          parseSubFieldH_eq_ok (hlk "unevaluatedItems" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_unevItems hsub))
        have h_unevP : parseSubFieldH fs ptr "unevaluatedProperties" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.unevaluatedProperties :=
          parseSubFieldH_eq_ok (hlk "unevaluatedProperties" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_unevProps hsub))
        have h_type : parseOptField fs ptr "type" TypeConstraint.ofValue = .ok o.«type» :=
          parseOptField_eq_ok (hlk "type" _ (by simp [fields, toValueFields]) rfl) (TypeConstraint.ofValue_toValue _)
        have h_enum : parseOptField fs ptr "enum" parseArrValue = .ok o.«enum» :=
          parseOptField_eq_ok (hlk "enum" _ (by simp [fields, toValueFields]) rfl) (parseArrValue_arr _)
        have h_const : Value.lookupField fs "const" = o.«const» :=
          hlk "const" _ (by simp [fields, toValueFields]) rfl
        have h_mof : parseOptField fs ptr "multipleOf" PosDecimal.ofValue = .ok o.multipleOf :=
          parseOptField_eq_ok (hlk "multipleOf" _ (by simp [fields, toValueFields]) rfl) (PosDecimal.ofValue_toValue _)
        have h_max : parseOptField fs ptr "maximum" parseDecValue = .ok o.maximum :=
          parseOptField_eq_ok (hlk "maximum" _ (by simp [fields, toValueFields]) rfl) (parseDecValue_num _)
        have h_emax : parseOptField fs ptr "exclusiveMaximum" parseDecValue = .ok o.exclusiveMaximum :=
          parseOptField_eq_ok (hlk "exclusiveMaximum" _ (by simp [fields, toValueFields]) rfl) (parseDecValue_num _)
        have h_min : parseOptField fs ptr "minimum" parseDecValue = .ok o.minimum :=
          parseOptField_eq_ok (hlk "minimum" _ (by simp [fields, toValueFields]) rfl) (parseDecValue_num _)
        have h_emin : parseOptField fs ptr "exclusiveMinimum" parseDecValue = .ok o.exclusiveMinimum :=
          parseOptField_eq_ok (hlk "exclusiveMinimum" _ (by simp [fields, toValueFields]) rfl) (parseDecValue_num _)
        have h_maxL : parseOptField fs ptr "maxLength" parseNatValue = .ok o.maxLength :=
          parseOptField_eq_ok (hlk "maxLength" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_minL : parseOptField fs ptr "minLength" parseNatValue = .ok o.minLength :=
          parseOptField_eq_ok (hlk "minLength" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_pat : parseOptField fs ptr "pattern" RegexPattern.ofValue = .ok o.pattern :=
          parseOptField_eq_ok (hlk "pattern" _ (by simp [fields, toValueFields]) rfl) (RegexPattern.ofValue_toValue _)
        have h_maxI : parseOptField fs ptr "maxItems" parseNatValue = .ok o.maxItems :=
          parseOptField_eq_ok (hlk "maxItems" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_minI : parseOptField fs ptr "minItems" parseNatValue = .ok o.minItems :=
          parseOptField_eq_ok (hlk "minItems" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_uniq : parseOptField fs ptr "uniqueItems" parseBoolValue = .ok o.uniqueItems :=
          parseOptField_eq_ok (hlk "uniqueItems" _ (by simp [fields, toValueFields]) rfl) (parseBoolValue_bool _)
        have h_maxP : parseOptField fs ptr "maxProperties" parseNatValue = .ok o.maxProperties :=
          parseOptField_eq_ok (hlk "maxProperties" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_minP : parseOptField fs ptr "minProperties" parseNatValue = .ok o.minProperties :=
          parseOptField_eq_ok (hlk "minProperties" _ (by simp [fields, toValueFields]) rfl) (parseNatValue_ofNat _)
        have h_req : parseOptField fs ptr "required" UniqueStrings.ofValue = .ok o.required :=
          parseOptField_eq_ok (hlk "required" _ (by simp [fields, toValueFields]) rfl) (UniqueStrings.ofValue_toValue _)
        have h_depReq : parseOptField fs ptr "dependentRequired" parseDepReqValue = .ok o.dependentRequired :=
          parseOptField_eq_ok (hlk "dependentRequired" _ (by simp [fields, toValueFields]) rfl) (parseDepReqValue_toValue _)
        have h_fmt : parseOptField fs ptr "format" parseStrValue = .ok o.format :=
          parseOptField_eq_ok (hlk "format" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_cenc : parseOptField fs ptr "contentEncoding" parseStrValue = .ok o.contentEncoding :=
          parseOptField_eq_ok (hlk "contentEncoding" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_cmt : parseOptField fs ptr "contentMediaType" parseStrValue = .ok o.contentMediaType :=
          parseOptField_eq_ok (hlk "contentMediaType" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_cs : parseSubFieldH fs ptr "contentSchema" (fun sub h p' =>
            have _ := Value.size_lt_obj_val (Value.mem_of_lookupField h)
            fromValueAux p' sub) = .ok o.contentSchema :=
          parseSubFieldH_eq_ok (hlk "contentSchema" _ (by simp [fields, toValueFields]) rfl) _
            (fun sub hsub _ => ihSub sub _ (sz_contentSchema hsub))
        have h_title : parseOptField fs ptr "title" parseStrValue = .ok o.title :=
          parseOptField_eq_ok (hlk "title" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_desc : parseOptField fs ptr "description" parseStrValue = .ok o.description :=
          parseOptField_eq_ok (hlk "description" _ (by simp [fields, toValueFields]) rfl) (parseStrValue_str _)
        have h_def : Value.lookupField fs "default" = o.default :=
          hlk "default" _ (by simp [fields, toValueFields]) rfl
        have h_depr : parseOptField fs ptr "deprecated" parseBoolValue = .ok o.deprecated :=
          parseOptField_eq_ok (hlk "deprecated" _ (by simp [fields, toValueFields]) rfl) (parseBoolValue_bool _)
        have h_ro : parseOptField fs ptr "readOnly" parseBoolValue = .ok o.readOnly :=
          parseOptField_eq_ok (hlk "readOnly" _ (by simp [fields, toValueFields]) rfl) (parseBoolValue_bool _)
        have h_wo : parseOptField fs ptr "writeOnly" parseBoolValue = .ok o.writeOnly :=
          parseOptField_eq_ok (hlk "writeOnly" _ (by simp [fields, toValueFields]) rfl) (parseBoolValue_bool _)
        have h_ex : parseOptField fs ptr "examples" parseArrValue = .ok o.examples :=
          parseOptField_eq_ok (hlk "examples" _ (by simp [fields, toValueFields]) rfl) (parseArrValue_arr _)
        have h_unk : UnknownFields.filterFrom knownKeywords fs = o.unknown :=
          UnknownFields.filterFrom_append_known (emitOptFields fields) (emitOptFields_all_known fields hknown) o.unknown
        simp only [h_id, h_schema, h_anchor, h_danchor, h_ref, h_dref, h_defs, h_vocab, h_comment,
          h_allOf, h_anyOf, h_oneOf, h_not, h_if, h_then, h_else, h_dep, h_pre, h_items, h_contains,
          h_maxC, h_minC, h_props, h_patProps, h_addProps, h_propNames, h_unevI, h_unevP,
          h_type, h_enum, h_const, h_mof, h_max, h_emax, h_min, h_emin,
          h_maxL, h_minL, h_pat, h_maxI, h_minI, h_uniq, h_maxP, h_minP, h_req, h_depReq,
          h_fmt, h_cenc, h_cmt, h_cs, h_title, h_desc, h_def, h_depr, h_ro, h_wo, h_ex, h_unk,
          bind, Except.bind, pure, Except.pure]
  exact hstrong (sizeOf s) s ptr (Nat.le_refl _)

/-- **Serialization Round-Trip Theorem (Draft 2020-12)**: `fromValue s.toValue = .ok s`. -/
theorem fromValue_toValue (s : Schema) : fromValue s.toValue = .ok s :=
  fromValueAux_toValue JsonPointer.empty s

/-- `toValue` is injective on `Draft202012.Schema`! -/
theorem toValue_injective {s1 s2 : Schema} (h : s1.toValue = s2.toValue) : s1 = s2 := by
  have h1 := fromValue_toValue s1
  have h2 := fromValue_toValue s2
  rw [h] at h1
  rw [h1] at h2
  exact Except.ok.inj h2

instance : DecidableEq Schema := fun a b =>
  decidable_of_iff (a.toValue = b.toValue) ⟨toValue_injective, congrArg toValue⟩

end Schema

end Jsonschema.Draft202012
