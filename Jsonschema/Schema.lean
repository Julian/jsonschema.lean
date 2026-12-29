module

public import Jsonschema.Data.Value
public import Url.RFC3986
public import Jsonschema.Dialect

@[expose] public section

namespace Jsonschema

/-- The seven JSON Schema primitive/numeric types (Validation §6.1.1). -/
inductive SimpleType where
  | null
  | boolean
  | object
  | array
  | number
  | string
  | integer
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace SimpleType

def ofString? : String → Option SimpleType
  | "null" => some .null
  | "boolean" => some .boolean
  | "object" => some .object
  | "array" => some .array
  | "number" => some .number
  | "string" => some .string
  | "integer" => some .integer
  | _ => none

def toString : SimpleType → String
  | .null => "null"
  | .boolean => "boolean"
  | .object => "object"
  | .array => "array"
  | .number => "number"
  | .string => "string"
  | .integer => "integer"

instance : ToString SimpleType := ⟨toString⟩
instance : LawfulBEq SimpleType where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl
instance : Lean.ToJson SimpleType := ⟨fun t => .str t.toString⟩
instance : Lean.FromJson SimpleType where
  fromJson?
    | .str s =>
      match ofString? s with
      | some t => .ok t
      | none => .error s!"invalid JSON Schema type: '{s}'"
    | j => .error s!"expected JSON Schema type string, got {j.compress}"

/-- Declarative type membership predicate. -/
def matchesProp : SimpleType → Value → Prop
  | .null, .null => True
  | .boolean, .bool _ => True
  | .object, .obj _ => True
  | .array, .arr _ => True
  | .number, .num _ => True
  | .string, .str _ => True
  | .integer, .num n => n.isInteger
  | _, _ => False

/-- Executable type membership check. -/
def matchesB : SimpleType → Value → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .object, .obj _ => true
  | .array, .arr _ => true
  | .number, .num _ => true
  | .string, .str _ => true
  | .integer, .num n => n.isIntegerB
  | _, _ => false

theorem matchesB_iff (t : SimpleType) (v : Value) :
    t.matchesB v = true ↔ t.matchesProp v := by
  cases t <;> cases v <;> simp [matchesB, matchesProp, Decimal.isIntegerB_iff]

theorem integer_implies_number (v : Value) :
    SimpleType.integer.matchesProp v → SimpleType.number.matchesProp v := by
  cases v <;> simp [matchesProp]

theorem matchesProp_eqv {t : SimpleType} {v1 v2 : Value} (heqv : v1.eqv v2) :
    t.matchesProp v1 ↔ t.matchesProp v2 := by
  cases t <;> cases v1 <;> cases v2 <;> simp [matchesProp, Value.eqv] at heqv ⊢
  exact Decimal.eqv_isInteger heqv

end SimpleType

/-!
Typed JSON Schema AST covering Draft 2020-12 and v1 Core + Applicator + Unevaluated +
Validation + Meta-Data + Format + Content + Unknown annotation keywords.
-/
mutual
inductive Schema where
  | bool (b : Bool)
  | obj (s : SchemaObj)
  deriving Repr, Inhabited

structure SchemaObj where
  -- Core
  id : Option String := none
  schemaUri : Option String := none
  anchor : Option String := none
  dynamicAnchor : Option String := none
  ref : Option String := none
  dynamicRef : Option String := none
  defs : List (String × Schema) := []
  vocabulary : Option (List (String × Bool)) := none
  comment : Option String := none
  -- In-place applicators
  allOf : Option (List Schema) := none
  anyOf : Option (List Schema) := none
  oneOf : Option (List Schema) := none
  «not» : Option Schema := none
  «if» : Option Schema := none
  «then» : Option Schema := none
  «else» : Option Schema := none
  dependentSchemas : Option (List (String × Schema)) := none
  -- Child applicators
  prefixItems : Option (List Schema) := none
  items : Option Schema := none
  contains : Option Schema := none
  maxContains : Option Nat := none
  minContains : Option Nat := none
  properties : Option (List (String × Schema)) := none
  patternProperties : Option (List (String × Schema)) := none
  additionalProperties : Option Schema := none
  propertyNames : Option Schema := none
  -- Unevaluated
  unevaluatedItems : Option Schema := none
  unevaluatedProperties : Option Schema := none
  -- Validation (general)
  «type» : Option (List SimpleType) := none
  «enum» : Option (List Value) := none
  «const» : Option Value := none
  -- Validation (numeric)
  multipleOf : Option Decimal := none
  maximum : Option Decimal := none
  exclusiveMaximum : Option Decimal := none
  minimum : Option Decimal := none
  exclusiveMinimum : Option Decimal := none
  -- Validation (string)
  maxLength : Option Nat := none
  minLength : Option Nat := none
  pattern : Option String := none
  -- Validation (array)
  maxItems : Option Nat := none
  minItems : Option Nat := none
  uniqueItems : Option Bool := none
  -- Validation (object)
  maxProperties : Option Nat := none
  minProperties : Option Nat := none
  required : Option (List String) := none
  dependentRequired : Option (List (String × List String)) := none
  -- Format
  format : Option String := none
  -- Content annotations
  contentEncoding : Option String := none
  contentMediaType : Option String := none
  contentSchema : Option Value := none
  -- Meta-data annotations
  title : Option String := none
  description : Option String := none
  default : Option Value := none
  deprecated : Option Bool := none
  readOnly : Option Bool := none
  writeOnly : Option Bool := none
  examples : Option (List Value) := none
  -- Unknown keywords preserved for annotation collection (Core §7.7)
  unknown : List (String × Value) := []
  deriving Repr, Inhabited
end

namespace Schema

/-- Empty object schema `{}` (accepts every instance). -/
def emptyObj : Schema := .obj {}

/-- Boolean `true` schema. -/
def top : Schema := .bool true

/-- Boolean `false` schema. -/
def bot : Schema := .bool false

/-! ### Structural Size Measure for Termination & Induction -/

mutual
def size : Schema → Nat
  | .bool _ => 1
  | .obj o => 1 + objSize o

def objSize : SchemaObj → Nat
  | { defs, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    1 +
    optListSize allOf +
    optListSize anyOf +
    optListSize oneOf +
    optSize «not» +
    optSize «if» +
    optSize «then» +
    optSize «else» +
    optAssocSize dependentSchemas +
    optListSize prefixItems +
    optSize items +
    optSize contains +
    optAssocSize properties +
    optAssocSize patternProperties +
    optSize additionalProperties +
    optSize propertyNames +
    optSize unevaluatedItems +
    optSize unevaluatedProperties +
    assocSize defs

def optSize : Option Schema → Nat
  | none => 0
  | some s => size s

def listSize : List Schema → Nat
  | [] => 0
  | s :: rest => size s + listSize rest

def optListSize : Option (List Schema) → Nat
  | none => 0
  | some ss => listSize ss

def assocSize : List (String × Schema) → Nat
  | [] => 0
  | (_, s) :: rest => size s + assocSize rest

def optAssocSize : Option (List (String × Schema)) → Nat
  | none => 0
  | some ps => assocSize ps
end

theorem size_pos (s : Schema) : 0 < s.size := by
  cases s <;> simp [size] <;> omega

theorem size_le_listSize {s : Schema} {ss : List Schema} (h : s ∈ ss) :
    s.size ≤ listSize ss := by
  induction ss with
  | nil => cases h
  | cons x rest ih =>
    simp only [listSize]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem size_le_assocSize {k : String} {s : Schema} {ps : List (String × Schema)}
    (h : (k, s) ∈ ps) : s.size ≤ assocSize ps := by
  induction ps with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    simp only [assocSize]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-! ### Parsing `Value` / `Lean.Json` into `Schema` -/

/-- Parse a non-negative mathematical integer (`2`, `2.0`, `0e-1000000`, etc.) from a `Value`. -/
def parseNonNegNat? : Value → Option Nat
  | .num d =>
    if d.mantissa < 0 then none
    else if d.scale == 0 then some d.mantissa.toNat
    else if d.mantissa == 0 then some 0
    else if d.isIntegerB then
      some (d.mantissa / Decimal.pow10Fast d.scale).toNat
    else
      none
  | _ => none

def parseStringList? : Value → Option (List String)
  | .arr xs =>
    xs.foldr (fun v acc =>
      match v, acc with
      | .str s, some rest => some (s :: rest)
      | _, _ => none) (some [])
  | _ => none

def parseType? : Value → Option (List SimpleType)
  | .str s => (SimpleType.ofString? s).map fun t => [t]
  | .arr xs =>
    xs.foldr (fun v acc =>
      match v, acc with
      | .str s, some rest => (SimpleType.ofString? s).map (· :: rest)
      | _, _ => none) (some [])
  | _ => none

def parseVocabMap? : Value → Option (List (String × Bool))
  | .obj fs =>
    fs.foldr (fun (k, v) acc =>
      match v, acc with
      | .bool b, some rest => some ((k, b) :: rest)
      | _, _ => none) (some [])
  | _ => none

def parseDepRequired? : Value → Option (List (String × List String))
  | .obj fs =>
    fs.foldr (fun (k, v) acc =>
      match parseStringList? v, acc with
      | some ss, some rest => some ((k, ss) :: rest)
      | _, _ => none) (some [])
  | _ => none

/-- Keywords recognized by Draft 2020-12 & v1 (all other keys become unknown annotations). -/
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

/-- Keywords recognized by JSON Schema v1 (`$vocabulary` is removed in v1, so it is treated as an unknown annotation). -/
def knownKeywordsV1 : List String :=
  knownKeywords.filter (· != "$vocabulary")

/-- Parse a `Value` into a core `Schema` with dialect-aware handling of `$vocabulary`.
In Draft 2020-12, `$vocabulary` is parsed into `SchemaObj.vocabulary`; in v1, `$vocabulary`
is removed from core keywords and preserved in `SchemaObj.unknown` (matching `V1.Schema.toCore`).
Respects standard `$schema` dialect switches at the root and at embedded resource roots (`$id`). -/
def fromValueForDialect? (dialect : Dialect) (v : Value) (isRoot : Bool := true) : Option Schema :=
  match v with
  | .bool b => some (.bool b)
  | .obj fs =>
    let get := Value.lookupField fs
    let getStr (k : String) : Option String :=
      match get k with | some (.str s) => some s | _ => none
    let effDialect : Dialect :=
      let hasNewResource :=
        isRoot || match getStr "$id" with
          | some idStr => !(Url.RFC3986.stripFragment idStr).isEmpty
          | none => false
      if hasNewResource then
        match getStr "$schema" with
        | some u => (Dialect.fromStandardUri? u).getD dialect
        | none => dialect
      else dialect
    let getBool (k : String) : Option Bool :=
      match get k with | some (.bool b) => some b | _ => none
    let getDec (k : String) : Option Decimal :=
      match get k with | some (.num d) => some d | _ => none
    let getNat (k : String) : Option Nat :=
      match get k with | some x => parseNonNegNat? x | _ => none
    let getSub (k : String) : Option Schema :=
      match h : get k with
      | some sub =>
        have _ : sub.size < (Value.obj fs).size := Value.size_lt_obj_val (Value.mem_of_lookupField h)
        fromValueForDialect? effDialect sub false
      | none => none
    let getSubList (k : String) : Option (List Schema) :=
      match h : get k with
      | some (.arr xs) =>
        have hlt : (Value.arr xs).size < (Value.obj fs).size :=
          Value.size_lt_obj_val (Value.mem_of_lookupField h)
        let parsed := xs.attach.filterMap fun ⟨x, hx⟩ =>
          have _ : x.size < (Value.obj fs).size := Nat.lt_trans (Value.size_lt_arr hx) hlt
          fromValueForDialect? effDialect x false
        some parsed
      | _ => none
    let getSubMap (k : String) : Option (List (String × Schema)) :=
      match h : get k with
      | some (.obj mfs) =>
        have hlt : (Value.obj mfs).size < (Value.obj fs).size :=
          Value.size_lt_obj_val (Value.mem_of_lookupField h)
        let parsed := mfs.attach.filterMap fun ⟨(mk, mv), hmv⟩ =>
          have _ : mv.size < (Value.obj fs).size := Nat.lt_trans (Value.size_lt_obj_val hmv) hlt
          (fromValueForDialect? effDialect mv false).map (mk, ·)
        some parsed
      | _ => none
    let kws := match effDialect with | .draft202012 => knownKeywords | .v1 => knownKeywordsV1
    let vocab? := match effDialect with
      | .draft202012 => (get "$vocabulary").bind parseVocabMap?
      | .v1 => none
    let unknown := fs.filter fun (k, _) => !(kws.contains k)
    some <| .obj {
      id := getStr "$id"
      schemaUri := getStr "$schema"
      anchor := getStr "$anchor"
      dynamicAnchor := getStr "$dynamicAnchor"
      ref := getStr "$ref"
      dynamicRef := getStr "$dynamicRef"
      defs := (getSubMap "$defs").getD []
      vocabulary := vocab?
      comment := getStr "$comment"
      allOf := getSubList "allOf"
      anyOf := getSubList "anyOf"
      oneOf := getSubList "oneOf"
      «not» := getSub "not"
      «if» := getSub "if"
      «then» := getSub "then"
      «else» := getSub "else"
      dependentSchemas := getSubMap "dependentSchemas"
      prefixItems := getSubList "prefixItems"
      items := getSub "items"
      contains := getSub "contains"
      maxContains := getNat "maxContains"
      minContains := getNat "minContains"
      properties := getSubMap "properties"
      patternProperties := getSubMap "patternProperties"
      additionalProperties := getSub "additionalProperties"
      propertyNames := getSub "propertyNames"
      unevaluatedItems := getSub "unevaluatedItems"
      unevaluatedProperties := getSub "unevaluatedProperties"
      «type» := (get "type").bind parseType?
      «enum» := match get "enum" with | some (.arr xs) => some xs | _ => none
      «const» := get "const"
      multipleOf := getDec "multipleOf"
      maximum := getDec "maximum"
      exclusiveMaximum := getDec "exclusiveMaximum"
      minimum := getDec "minimum"
      exclusiveMinimum := getDec "exclusiveMinimum"
      maxLength := getNat "maxLength"
      minLength := getNat "minLength"
      pattern := getStr "pattern"
      maxItems := getNat "maxItems"
      minItems := getNat "minItems"
      uniqueItems := getBool "uniqueItems"
      maxProperties := getNat "maxProperties"
      minProperties := getNat "minProperties"
      required := (get "required").bind parseStringList?
      dependentRequired := (get "dependentRequired").bind parseDepRequired?
      format := getStr "format"
      contentEncoding := getStr "contentEncoding"
      contentMediaType := getStr "contentMediaType"
      contentSchema := get "contentSchema"
      title := getStr "title"
      description := getStr "description"
      default := get "default"
      deprecated := getBool "deprecated"
      readOnly := getBool "readOnly"
      writeOnly := getBool "writeOnly"
      examples := match get "examples" with | some (.arr xs) => some xs | _ => none
      unknown := unknown
    }
  | _ => none
termination_by v.size

/-- Parse a `Value` into a typed `Schema`. Non-boolean/non-object values return `none`. -/
def fromValue? (v : Value) : Option Schema :=
  fromValueForDialect? .draft202012 v

/-- Parse a `Lean.Json` into a `Schema`. -/
def fromJson? (j : Lean.Json) : Option Schema :=
  fromValue? (Value.ofJson j)

/-- Parse a JSON string into a `Schema`. -/
def parse (s : String) : Except String Schema := do
  let v ← Value.parse s
  match fromValue? v with
  | some sch => .ok sch
  | none => .error "JSON Schema must be a boolean or an object"

/-! Static check: does this schema (or any lexical subschema) mention `unevaluatedItems`,
`unevaluatedProperties`, `$ref`, or `$dynamicRef`? (Used for annotation elision.) -/
mutual
def mayNeedAnnotations : Schema → Bool
  | .bool _ => false
  | .obj o => objMayNeedAnnotations o

def objMayNeedAnnotations : SchemaObj → Bool
  | { ref, dynamicRef, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    unevaluatedItems.isSome ||
    unevaluatedProperties.isSome ||
    ref.isSome ||
    dynamicRef.isSome ||
    optListMayNeed allOf ||
    optListMayNeed anyOf ||
    optListMayNeed oneOf ||
    optMayNeed «not» ||
    optMayNeed «if» ||
    optMayNeed «then» ||
    optMayNeed «else» ||
    optAssocMayNeed dependentSchemas ||
    optListMayNeed prefixItems ||
    optMayNeed items ||
    optMayNeed contains ||
    optAssocMayNeed properties ||
    optAssocMayNeed patternProperties ||
    optMayNeed additionalProperties ||
    optMayNeed propertyNames

def optMayNeed : Option Schema → Bool
  | none => false
  | some s => mayNeedAnnotations s

def listMayNeed : List Schema → Bool
  | [] => false
  | s :: rest => mayNeedAnnotations s || listMayNeed rest

def optListMayNeed : Option (List Schema) → Bool
  | none => false
  | some ss => listMayNeed ss

def assocMayNeed : List (String × Schema) → Bool
  | [] => false
  | (_, s) :: rest => mayNeedAnnotations s || assocMayNeed rest

def optAssocMayNeed : Option (List (String × Schema)) → Bool
  | none => false
  | some ps => assocMayNeed ps
end

/-! Static check: does this schema (or any lexical subschema) contain any `$ref` or `$dynamicRef`? -/
mutual
def isSelfContained : Schema → Bool
  | .bool _ => true
  | .obj o => objIsSelfContained o

def objIsSelfContained : SchemaObj → Bool
  | { ref, dynamicRef, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    ref.isNone &&
    dynamicRef.isNone &&
    optListSC allOf &&
    optListSC anyOf &&
    optListSC oneOf &&
    optSC «not» &&
    optSC «if» &&
    optSC «then» &&
    optSC «else» &&
    optAssocSC dependentSchemas &&
    optListSC prefixItems &&
    optSC items &&
    optSC contains &&
    optAssocSC properties &&
    optAssocSC patternProperties &&
    optSC additionalProperties &&
    optSC propertyNames &&
    optSC unevaluatedItems &&
    optSC unevaluatedProperties

def optSC : Option Schema → Bool
  | none => true
  | some s => isSelfContained s

def listSC : List Schema → Bool
  | [] => true
  | s :: rest => isSelfContained s && listSC rest

def optListSC : Option (List Schema) → Bool
  | none => true
  | some ss => listSC ss

def assocSC : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => isSelfContained s && assocSC rest

def optAssocSC : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => assocSC ps
end

/-- True iff the schema does not declare a non-empty fragment-stripped root `$id`
(so entering it as a subschema does not push a new resource / base URI onto `dynamicScope`). -/
def noRootId : Schema → Bool
  | .bool _ => true
  | .obj o =>
    match o.id with
    | none => true
    | some idStr => (Url.RFC3986.stripFragment idStr).isEmpty

/-! ### Exact Syntactic Equality (`structEq`) -/

def optStructEq {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

def listStructEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: xs, b :: ys => eq a b && listStructEq eq xs ys
  | _, _ => false

def assocStructEq {α : Type} (eq : α → α → Bool) :
    List (String × α) → List (String × α) → Bool
  | [], [] => true
  | (k1, v1) :: xs, (k2, v2) :: ys => (k1 == k2) && eq v1 v2 && assocStructEq eq xs ys
  | _, _ => false

private theorem optStructEq_iff {α : Type} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true ↔ a = b) (x y : Option α) :
    optStructEq eq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [optStructEq, heq]

private theorem listStructEq_iff {α : Type} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true ↔ a = b) (xs ys : List α) :
    listStructEq eq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listStructEq]
  | cons a rest ih =>
    cases ys with
    | nil => simp [listStructEq]
    | cons b rest2 => simp [listStructEq, heq, ih]

private theorem assocStructEq_iff {α : Type} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true ↔ a = b) (xs ys : List (String × α)) :
    assocStructEq eq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [assocStructEq]
  | cons kv1 rest1 ih =>
    rcases kv1 with ⟨k1, v1⟩
    cases ys with
    | nil => simp [assocStructEq]
    | cons kv2 rest2 =>
      rcases kv2 with ⟨k2, v2⟩
      simp [assocStructEq, heq, ih, and_assoc]

mutual
/-- Exact syntactic equality on `Schema` (comparing every keyword field structurally). -/
def structEq : Schema → Schema → Bool
  | .bool b1, .bool b2 => b1 == b2
  | .obj o1, .obj o2 => objStructEq o1 o2
  | _, _ => false
termination_by a _ => a.size * 3
decreasing_by
  simp [size]; omega

def objStructEq (a b : SchemaObj) : Bool :=
  (a.id == b.id) &&
  (a.schemaUri == b.schemaUri) &&
  (a.anchor == b.anchor) &&
  (a.dynamicAnchor == b.dynamicAnchor) &&
  (a.ref == b.ref) &&
  (a.dynamicRef == b.dynamicRef) &&
  assocSchemaStructEq a.defs b.defs &&
  (a.vocabulary == b.vocabulary) &&
  (a.comment == b.comment) &&
  optListSchemaStructEq a.allOf b.allOf &&
  optListSchemaStructEq a.anyOf b.anyOf &&
  optListSchemaStructEq a.oneOf b.oneOf &&
  optSchemaStructEq a.«not» b.«not» &&
  optSchemaStructEq a.«if» b.«if» &&
  optSchemaStructEq a.«then» b.«then» &&
  optSchemaStructEq a.«else» b.«else» &&
  optAssocSchemaStructEq a.dependentSchemas b.dependentSchemas &&
  optListSchemaStructEq a.prefixItems b.prefixItems &&
  optSchemaStructEq a.items b.items &&
  optSchemaStructEq a.contains b.contains &&
  (a.maxContains == b.maxContains) &&
  (a.minContains == b.minContains) &&
  optAssocSchemaStructEq a.properties b.properties &&
  optAssocSchemaStructEq a.patternProperties b.patternProperties &&
  optSchemaStructEq a.additionalProperties b.additionalProperties &&
  optSchemaStructEq a.propertyNames b.propertyNames &&
  optSchemaStructEq a.unevaluatedItems b.unevaluatedItems &&
  optSchemaStructEq a.unevaluatedProperties b.unevaluatedProperties &&
  decide (a.«type» = b.«type») &&
  optStructEq (listStructEq Value.structEq) a.«enum» b.«enum» &&
  optStructEq Value.structEq a.«const» b.«const» &&
  decide (a.multipleOf = b.multipleOf) &&
  decide (a.maximum = b.maximum) &&
  decide (a.exclusiveMaximum = b.exclusiveMaximum) &&
  decide (a.minimum = b.minimum) &&
  decide (a.exclusiveMinimum = b.exclusiveMinimum) &&
  (a.maxLength == b.maxLength) &&
  (a.minLength == b.minLength) &&
  (a.pattern == b.pattern) &&
  (a.maxItems == b.maxItems) &&
  (a.minItems == b.minItems) &&
  (a.uniqueItems == b.uniqueItems) &&
  (a.maxProperties == b.maxProperties) &&
  (a.minProperties == b.minProperties) &&
  (a.required == b.required) &&
  (a.dependentRequired == b.dependentRequired) &&
  (a.format == b.format) &&
  (a.contentEncoding == b.contentEncoding) &&
  (a.contentMediaType == b.contentMediaType) &&
  optStructEq Value.structEq a.contentSchema b.contentSchema &&
  (a.title == b.title) &&
  (a.description == b.description) &&
  optStructEq Value.structEq a.default b.default &&
  (a.deprecated == b.deprecated) &&
  (a.readOnly == b.readOnly) &&
  (a.writeOnly == b.writeOnly) &&
  optStructEq (listStructEq Value.structEq) a.examples b.examples &&
  assocStructEq Value.structEq a.unknown b.unknown
termination_by objSize a * 3 + 2
decreasing_by
  all_goals (cases a; simp [objSize]; omega)

def optSchemaStructEq : Option Schema → Option Schema → Bool
  | none, none => true
  | some s1, some s2 => structEq s1 s2
  | _, _ => false
termination_by x _ => optSize x * 3 + 1
decreasing_by
  simp [optSize]

def listSchemaStructEq : List Schema → List Schema → Bool
  | [], [] => true
  | s1 :: xs, s2 :: ys => structEq s1 s2 && listSchemaStructEq xs ys
  | _, _ => false
termination_by xs _ => listSize xs * 3 + 1
decreasing_by
  · simp [listSize]; omega
  · have := size_pos s1; simp [listSize]; omega

def optListSchemaStructEq : Option (List Schema) → Option (List Schema) → Bool
  | none, none => true
  | some xs, some ys => listSchemaStructEq xs ys
  | _, _ => false
termination_by x _ => optListSize x * 3 + 2
decreasing_by
  simp [optListSize]

def assocSchemaStructEq : List (String × Schema) → List (String × Schema) → Bool
  | [], [] => true
  | (k1, s1) :: xs, (k2, s2) :: ys => (k1 == k2) && structEq s1 s2 && assocSchemaStructEq xs ys
  | _, _ => false
termination_by xs _ => assocSize xs * 3 + 1
decreasing_by
  · simp [assocSize]; omega
  · have := size_pos s1; simp [assocSize]; omega

def optAssocSchemaStructEq : Option (List (String × Schema)) → Option (List (String × Schema)) → Bool
  | none, none => true
  | some xs, some ys => assocSchemaStructEq xs ys
  | _, _ => false
termination_by x _ => optAssocSize x * 3 + 2
decreasing_by
  simp [optAssocSize]
end

theorem structEq_iff (a b : Schema) : structEq a b = true ↔ a = b := by
  have hstrong : ∀ (n : Nat) (a b : Schema), a.size ≤ n → (structEq a b = true ↔ a = b) := by
    intro n
    induction n with
    | zero => intro a _ hle; have := size_pos a; omega
    | succ k ih =>
      intro a b hle
      have hopt : ∀ (x y : Option Schema), optSize x ≤ k →
          (optSchemaStructEq x y = true ↔ x = y) := by
        intro x y hsz
        rw [optSchemaStructEq.eq_def]
        cases x with
        | none => cases y <;> simp
        | some s1 =>
          cases y with
          | none => simp
          | some s2 =>
            simp only [Option.some.injEq]
            exact ih s1 s2 (by simpa [optSize] using hsz)
      have hlist : ∀ (xs ys : List Schema), listSize xs ≤ k →
          (listSchemaStructEq xs ys = true ↔ xs = ys) := by
        intro xs
        induction xs with
        | nil => intro ys _; rw [listSchemaStructEq.eq_def]; cases ys <;> simp
        | cons s1 rest1 ihr =>
          intro ys hsz
          rw [listSchemaStructEq.eq_def]
          cases ys with
          | nil => simp
          | cons s2 rest2 =>
            simp only [listSize] at hsz
            simp only [Bool.and_eq_true, List.cons.injEq]
            rw [ih s1 s2 (by omega), ihr rest2 (by omega)]
      have hoptList : ∀ (x y : Option (List Schema)), optListSize x ≤ k →
          (optListSchemaStructEq x y = true ↔ x = y) := by
        intro x y hsz
        rw [optListSchemaStructEq.eq_def]
        cases x with
        | none => cases y <;> simp
        | some xs =>
          cases y with
          | none => simp
          | some ys =>
            simp only [Option.some.injEq]
            exact hlist xs ys (by simpa [optListSize] using hsz)
      have hassoc : ∀ (xs ys : List (String × Schema)), assocSize xs ≤ k →
          (assocSchemaStructEq xs ys = true ↔ xs = ys) := by
        intro xs
        induction xs with
        | nil => intro ys _; rw [assocSchemaStructEq.eq_def]; cases ys <;> simp
        | cons kv1 rest1 ihr =>
          rcases kv1 with ⟨k1, s1⟩
          intro ys hsz
          rw [assocSchemaStructEq.eq_def]
          cases ys with
          | nil => simp
          | cons kv2 rest2 =>
            rcases kv2 with ⟨k2, s2⟩
            simp only [assocSize] at hsz
            simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
            rw [ih s1 s2 (by omega), ihr rest2 (by omega)]
      have hoptAssoc : ∀ (x y : Option (List (String × Schema))), optAssocSize x ≤ k →
          (optAssocSchemaStructEq x y = true ↔ x = y) := by
        intro x y hsz
        rw [optAssocSchemaStructEq.eq_def]
        cases x with
        | none => cases y <;> simp
        | some xs =>
          cases y with
          | none => simp
          | some ys =>
            simp only [Option.some.injEq]
            exact hassoc xs ys (by simpa [optAssocSize] using hsz)
      rw [structEq.eq_def]
      cases a with
      | bool b1 =>
        cases b with
        | bool b2 => simp
        | obj _ => simp
      | obj o1 =>
        cases b with
        | bool _ => simp
        | obj o2 =>
          dsimp only
          rw [objStructEq.eq_def]
          rcases o1 with ⟨id1, su1, an1, da1, ref1, dref1, defs1, voc1, cmt1,
            all1, any1, one1, not1, if1, then1, else1, dep1,
            pre1, it1, cont1, maxC1, minC1, prop1, pat1, add1, pn1,
            ui1, up1, ty1, en1, co1, mof1, max1, emax1, min1, emin1,
            maxL1, minL1, patS1, maxI1, minI1, uniq1, maxP1, minP1, req1, dreq1,
            fmt1, ce1, cmt2_1, cs1, ti1, de1, df1, depB1, ro1, wo1, ex1, unk1⟩
          rcases o2 with ⟨id2, su2, an2, da2, ref2, dref2, defs2, voc2, cmt2,
            all2, any2, one2, not2, if2, then2, else2, dep2,
            pre2, it2, cont2, maxC2, minC2, prop2, pat2, add2, pn2,
            ui2, up2, ty2, en2, co2, mof2, max2, emax2, min2, emin2,
            maxL2, minL2, patS2, maxI2, minI2, uniq2, maxP2, minP2, req2, dreq2,
            fmt2, ce2, cmt2_2, cs2, ti2, de2, df2, depB2, ro2, wo2, ex2, unk2⟩
          simp only [size, objSize] at hle
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Schema.obj.injEq, SchemaObj.mk.injEq,
            optStructEq_iff Value.structEq_iff,
            optStructEq_iff (listStructEq_iff Value.structEq_iff),
            assocStructEq_iff Value.structEq_iff,
            hassoc defs1 defs2 (by omega),
            hoptList all1 all2 (by omega),
            hoptList any1 any2 (by omega),
            hoptList one1 one2 (by omega),
            hopt not1 not2 (by omega),
            hopt if1 if2 (by omega),
            hopt then1 then2 (by omega),
            hopt else1 else2 (by omega),
            hoptAssoc dep1 dep2 (by omega),
            hoptList pre1 pre2 (by omega),
            hopt it1 it2 (by omega),
            hopt cont1 cont2 (by omega),
            hoptAssoc prop1 prop2 (by omega),
            hoptAssoc pat1 pat2 (by omega),
            hopt add1 add2 (by omega),
            hopt pn1 pn2 (by omega),
            hopt ui1 ui2 (by omega),
            hopt up1 up2 (by omega),
            and_assoc, iff_self]
  exact hstrong a.size a b (Nat.le_refl _)

instance : DecidableEq Schema := fun a b =>
  decidable_of_iff (structEq a b = true) (structEq_iff a b)

instance : DecidableEq SchemaObj := fun a b =>
  decidable_of_iff (Schema.obj a = Schema.obj b) ⟨Schema.obj.inj, congrArg Schema.obj⟩

instance : Lean.FromJson Schema where
  fromJson? j :=
    match fromValue? (Value.ofJson j) with
    | some s => .ok s
    | none => .error "invalid JSON Schema: expected boolean or object"

end Schema

end Jsonschema
