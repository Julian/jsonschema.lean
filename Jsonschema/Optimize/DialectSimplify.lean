module

public import Jsonschema.Schema.Draft202012
public import Jsonschema.Schema.V1
public import Jsonschema.Optimize.Simplify

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec

/-!
# Type-Preserving Dialect-Native Schema Optimizers (`Draft202012.simplify` & `V1.simplify`)

Mirrors the verified multi-pass core optimizer (`Optimize.simplify`) directly on the
strictly typed dialect ASTs `Draft202012.Schema` and `V1.Schema`, preserving **every**
refined keyword invariant by construction (`PosDecimal`, `NonEmptyList`, `TypeConstraint`,
`RegexPattern`, `UniqueStrings`, `Draft202012Id`/`V1Id`, `UnknownFields`, etc.) and
preserving `$ref`/`$dynamicRef`/`unevaluated*` safely even if invoked on schemas that use them.

**Key Simulation Theorems**:
- `Draft202012.simplify_toCore`: when `s.toCore.mayNeedAnnotations = false`,
  `noSubVocabSwitch s.toCore = true`, and `rootSchemaIsStandard s.toCore = true`,
  `(Draft202012.simplify s).toCore = Optimize.simplify s.toCore`.
- `V1.simplify_toCore`: when `s.toCore.mayNeedAnnotations = false`,
  `noSubVocabSwitch s.toCore = true`, and `rootSchemaIsStandard s.toCore = true`,
  `(V1.simplify s).toCore = Optimize.simplify s.toCore`.

Because `Draft202012.simplify` and `V1.simplify` guard the bottom-up rewrite with
`c.mayNeedAnnotations == false && noSubVocabSwitch c && rootSchemaIsStandard c` (returning
`s` unchanged otherwise), `Draft202012.simplify_equiv` and `V1.simplify_equiv` hold
**unconditionally** for every dialect schema, and schemas using `$ref`, `$dynamicRef`,
`unevaluated*`, embedded vocabulary switches, or custom root `$schema` metaschemas are
always left untouched. Note that closed-validity simplification may drop unused `$defs`,
`$anchor`, `$id`, or metadata annotations on self-contained schemas.
-/

/-! ### 1. Shared Helpers -/

/-- True iff `s` does not declare a non-standard root `$schema` URI (which might disable
validation or applicator vocabularies via a custom metaschema in a `Registry`). -/
def rootSchemaIsStandard : Schema → Bool
  | .bool _ => true
  | .obj o =>
    match o.schemaUri with
    | none => true
    | some u => (Dialect.fromStandardUri? u).isSome

theorem nelMapSize_toList_eq {α β : Type} (nel : NonEmptyList α) (f : α → β) :
    (Jsonschema.nelMapSize nel (fun a _ => f a)).toList = nel.toList.map f := by
  simp [Jsonschema.nelMapSize, NonEmptyList.toList, listMapSize_eq]

private theorem listMayNeed_mem_of_map {α : Type} {f : α → Schema} {xs : List α}
    (h : Schema.listMayNeed (xs.map f) = false) {x : α} (hm : x ∈ xs) :
    (f x).mayNeedAnnotations = false := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, Schema.listMayNeed, Bool.or_eq_false_iff] at h
    cases hm with
    | head => exact h.1
    | tail _ hmr => exact ih h.2 hmr

private theorem assocMayNeed_mem_of_map {α β : Type} {k : α → String} {f : β → Schema}
    {ps : List (α × β)}
    (h : Schema.assocMayNeed (ps.map fun p => (k p.1, f p.2)) = false)
    {p : α × β} (hm : p ∈ ps) :
    (f p.2).mayNeedAnnotations = false := by
  induction ps with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, Schema.assocMayNeed, Bool.or_eq_false_iff] at h
    cases hm with
    | head => exact h.1
    | tail _ hmr => exact ih h.2 hmr

private theorem list_any_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ x, q x = p (f x)) :
    xs.any q = (xs.map f).any p := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [hpq, ih]

private theorem list_filter_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ x, q x = p (f x)) :
    (xs.filter q).map f = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, hpq]
    cases p (f a) <;> simp [ih]

private theorem list_countP_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ x, q x = p (f x)) :
    xs.countP q = (xs.map f).countP p := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [List.countP_cons, hpq, ih]

private theorem map_fromList?_toCore {α : Type} (f : α → Schema) (xs : List α) :
    (NonEmptyList.fromList? xs).map (fun nel => nel.toList.map f) =
      if (xs.map f).isEmpty then none else some (xs.map f) := by
  cases xs with
  | nil => rfl
  | cons a rest => rfl

private theorem opt_map_ite_none {α β : Type} (b : Bool) (x : Option α) (f : α → β) :
    (if b then x else none).map f = if b then x.map f else none := by
  cases b <;> rfl

end Jsonschema.Optimize

/-! ### 2. Type-Preserving Draft 2020-12 Simplifier (`Draft202012.simplify`) -/

namespace Jsonschema.Draft202012

open Jsonschema.Optimize Jsonschema.Spec

def isBoolTrue : Schema → Bool | .bool true => true | _ => false
def isBoolFalse : Schema → Bool | .bool false => true | _ => false

private theorem isBoolTrue_eq (s : Schema) : isBoolTrue s = Optimize.isBoolTrue s.toCore := by
  cases s with
  | bool b => cases b <;> simp [isBoolTrue, Optimize.isBoolTrue, Schema.toCore_bool]
  | obj o => simp [isBoolTrue, Optimize.isBoolTrue, Schema.toCore_obj_unfold]

private theorem isBoolFalse_eq (s : Schema) : isBoolFalse s = Optimize.isBoolFalse s.toCore := by
  cases s with
  | bool b => cases b <;> simp [isBoolFalse, Optimize.isBoolFalse, Schema.toCore_bool]
  | obj o => simp [isBoolFalse, Optimize.isBoolFalse, Schema.toCore_obj_unfold]

/-- Drop validation & applicator keywords provably vacuous under `o.«type»` (preserving refined types). -/
def pruneDeadKeywordsObj (o : SchemaObj) : SchemaObj :=
  if o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome then o
  else
    match o.«type» with
    | none => o
    | some tc =>
      let ts := tc.toList
      let allowsNum := ts.any fun t => t == .number || t == .integer
      let allowsStr := ts.any (· == .string)
      let allowsArr := ts.any (· == .array)
      let allowsObj := ts.any (· == .object)
      { o with
        multipleOf := if allowsNum then o.multipleOf else none
        maximum := if allowsNum then o.maximum else none
        exclusiveMaximum := if allowsNum then o.exclusiveMaximum else none
        minimum := if allowsNum then o.minimum else none
        exclusiveMinimum := if allowsNum then o.exclusiveMinimum else none
        maxLength := if allowsStr then o.maxLength else none
        minLength := if allowsStr then o.minLength else none
        pattern := if allowsStr then o.pattern else none
        maxItems := if allowsArr then o.maxItems else none
        minItems := if allowsArr then o.minItems else none
        uniqueItems := if allowsArr then o.uniqueItems else none
        prefixItems := if allowsArr then o.prefixItems else none
        items := if allowsArr then o.items else none
        contains := if allowsArr then o.contains else none
        maxContains := if allowsArr then o.maxContains else none
        minContains := if allowsArr then o.minContains else none
        maxProperties := if allowsObj then o.maxProperties else none
        minProperties := if allowsObj then o.minProperties else none
        required := if allowsObj then o.required else none
        dependentRequired := if allowsObj then o.dependentRequired else none
        dependentSchemas := if allowsObj then o.dependentSchemas else none
        properties := if allowsObj then o.properties else none
        patternProperties := if allowsObj then o.patternProperties else none
        additionalProperties := if allowsObj then o.additionalProperties else none
        propertyNames := if allowsObj then o.propertyNames else none }

def pruneDeadKeywordsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => .obj (pruneDeadKeywordsObj o)

/-- Tighten numeric bounds on a single `Draft202012.SchemaObj`. -/
def mergeNumBounds (o : SchemaObj) : SchemaObj :=
  let (min', emin') :=
    match o.minimum, o.exclusiveMinimum with
    | some lo, some elo =>
      if lo.bleFast elo then (none, some elo) else (some lo, none)
    | a, b => (a, b)
  let (max', emax') :=
    match o.maximum, o.exclusiveMaximum with
    | some hi, some ehi =>
      if ehi.bleFast hi then (none, some ehi) else (some hi, none)
    | a, b => (a, b)
  { o with minimum := min', exclusiveMinimum := emin', maximum := max', exclusiveMaximum := emax' }

/-- Check whether `o`'s validation constraints are provably unsatisfiable for every `Value`. -/
def isProvablyUnsat (o : SchemaObj) : Bool :=
  let typeList? := o.«type».map TypeConstraint.toList
  (match typeList? with | some [] => true | _ => false) ||
  (match o.«enum» with | some [] => true | _ => false) ||
  (match o.«const», typeList? with
   | some c, some ts => !(checkTypeB ts c)
   | _, _ => false) ||
  (match o.«const», o.«enum» with
   | some c, some es => !(checkEnumB es c)
   | _, _ => false) ||
  (match typeList? with
   | some ts =>
     if onlyAllowsNumbers ts then
       (match o.minimum, o.maximum with | some lo, some hi => hi.bltFast lo | _, _ => false) ||
       (match o.minimum, o.exclusiveMaximum with | some lo, some ehi => ehi.bleFast lo | _, _ => false) ||
       (match o.exclusiveMinimum, o.maximum with | some elo, some hi => hi.bleFast elo | _, _ => false) ||
       (match o.exclusiveMinimum, o.exclusiveMaximum with | some elo, some ehi => ehi.bleFast elo | _, _ => false)
     else false
   | none => false) ||
  (match typeList?, o.minLength, o.maxLength with
   | some ts, some lo, some hi => onlyAllowsType .string ts && decide (hi < lo)
   | _, _, _ => false) ||
  (match typeList?, o.minItems, o.maxItems with
   | some ts, some lo, some hi => onlyAllowsType .array ts && decide (hi < lo)
   | _, _, _ => false) ||
  (match typeList?, o.minProperties, o.maxProperties with
   | some ts, some lo, some hi => onlyAllowsType .object ts && decide (hi < lo)
   | _, _, _ => false)

def tightenBoundsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o =>
    let o1 := mergeNumBounds o
    if isProvablyUnsat o1 then .bool false
    else .obj o1

def isTrivialObj (o : SchemaObj) : Bool :=
  o.ref.isNone && o.dynamicRef.isNone &&
  o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone &&
  o.«type».isNone && o.«enum».isNone && o.«const».isNone &&
  o.multipleOf.isNone && o.maximum.isNone && o.exclusiveMaximum.isNone &&
  o.minimum.isNone && o.exclusiveMinimum.isNone &&
  o.maxLength.isNone && o.minLength.isNone && o.pattern.isNone &&
  o.maxItems.isNone && o.minItems.isNone && o.uniqueItems.isNone &&
  o.maxProperties.isNone && o.minProperties.isNone && o.required.isNone && o.dependentRequired.isNone &&
  o.allOf.isNone && o.anyOf.isNone && o.oneOf.isNone && o.«not».isNone && o.«if».isNone &&
  o.dependentSchemas.isNone && o.prefixItems.isNone && o.items.isNone && o.contains.isNone &&
  o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
  o.propertyNames.isNone

def simplifyNotObj (o : SchemaObj) : Option SchemaObj :=
  match o.«not» with
  | some (.bool true) => none
  | some (.bool false) => some { o with «not» := none }
  | _ => some o

def simplifyAllOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.allOf with
  | none => some o
  | some nel =>
    let subs := nel.toList
    if subs.any isBoolFalse then none
    else
      let filtered := subs.filter (fun s => !isBoolTrue s)
      some { o with allOf := NonEmptyList.fromList? filtered }

def simplifyAnyOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.anyOf with
  | none => some o
  | some nel =>
    let subs := nel.toList
    if subs.any isBoolTrue then some { o with anyOf := none }
    else
      match NonEmptyList.fromList? (subs.filter (fun s => !isBoolFalse s)) with
      | none => none
      | some nel' => some { o with anyOf := some nel' }

def simplifyOneOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.oneOf with
  | none => some o
  | some nel =>
    let filtered := nel.toList.filter (fun s => !isBoolFalse s)
    match NonEmptyList.fromList? filtered with
    | none => none
    | some nel' =>
      if filtered.countP isBoolTrue ≥ 2 then none
      else some { o with oneOf := some nel' }

def simplifyIteObj (o : SchemaObj) : SchemaObj :=
  match o.«if», o.«then», o.«else» with
  | some _, none, none => { o with «if» := none }
  | some (.bool true), none, some _ => { o with «if» := none, «else» := none }
  | some (.bool false), some _, none => { o with «if» := none, «then» := none }
  | _, _, _ => o

def collapseDoubleNot? (o : SchemaObj) : Option Schema :=
  match o.«not» with
  | some (.obj inner) =>
    if isTrivialObj { o with «not» := none } && isTrivialObj { inner with «not» := none } then
      inner.«not»
    else none
  | _ => none

def collapseSingletonAllOf? (o : SchemaObj) : Option Schema :=
  match o.allOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with allOf := none } then some s else none
  | _ => none

def collapseSingletonAnyOf? (o : SchemaObj) : Option Schema :=
  match o.anyOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with anyOf := none } then some s else none
  | _ => none

def collapseSingletonOneOf? (o : SchemaObj) : Option Schema :=
  match o.oneOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with oneOf := none } then some s else none
  | _ => none

def collapseConstIte? (o : SchemaObj) : Option Schema :=
  match o.«if», o.«then», o.«else» with
  | some (.bool true), some t, _ => if isTrivialObj { o with «if» := none } then some t else none
  | some (.bool false), _, some e => if isTrivialObj { o with «if» := none } then some e else none
  | _, _, _ => none

def collapseWrapperObj (o : SchemaObj) : Schema :=
  if isTrivialObj o then .bool true
  else
    match collapseDoubleNot? o with
    | some s => s
    | none =>
      match collapseSingletonAllOf? o with
      | some s => s
      | none =>
        match collapseSingletonAnyOf? o with
        | some s => s
        | none =>
          match collapseSingletonOneOf? o with
          | some s => s
          | none =>
            match collapseConstIte? o with
            | some s => s
            | none => .obj o

def simplifyBoolObj (o : SchemaObj) : Schema :=
  match simplifyNotObj o with
  | none => .bool false
  | some o1 =>
    match simplifyAllOfObj o1 with
    | none => .bool false
    | some o2 =>
      match simplifyAnyOfObj o2 with
      | none => .bool false
      | some o3 =>
        match simplifyOneOfObj o3 with
        | none => .bool false
        | some o4 => collapseWrapperObj (simplifyIteObj o4)

def simplifyBoolLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => simplifyBoolObj o

/-- Fused single-node local simplifier for `Draft202012.Schema`. -/
def simplifyLocal (s : Schema) : Schema :=
  simplifyBoolLocal (tightenBoundsLocal (pruneDeadKeywordsLocal s))

/-- Bottom-up structural traversal on `Draft202012.Schema` (preserving all refined types). -/
def bottomUp (f : Schema → Schema) : Schema → Schema
  | .bool b => f (.bool b)
  | .obj o =>
    let o' : SchemaObj :=
      { o with
        allOf := optMapSize o.allOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_allOf h hm; bottomUp f sub
        anyOf := optMapSize o.anyOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_anyOf h hm; bottomUp f sub
        oneOf := optMapSize o.oneOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_oneOf h hm; bottomUp f sub
        «not» := optMapSize o.«not» fun sub h => have := Schema.sz_not h; bottomUp f sub
        «if» := optMapSize o.«if» fun sub h => have := Schema.sz_if h; bottomUp f sub
        «then» := optMapSize o.«then» fun sub h => have := Schema.sz_then h; bottomUp f sub
        «else» := optMapSize o.«else» fun sub h => have := Schema.sz_else h; bottomUp f sub
        dependentSchemas := optMapSize o.dependentSchemas fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_dep h hm; (p.1, bottomUp f p.2)
        prefixItems := optMapSize o.prefixItems fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_prefix h hm; bottomUp f sub
        items := optMapSize o.items fun sub h => have := Schema.sz_items h; bottomUp f sub
        contains := optMapSize o.contains fun sub h => have := Schema.sz_contains h; bottomUp f sub
        properties := optMapSize o.properties fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_props h hm; (p.1, bottomUp f p.2)
        patternProperties := optMapSize o.patternProperties fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_patProps h hm; (p.1, bottomUp f p.2)
        additionalProperties := optMapSize o.additionalProperties fun sub h => have := Schema.sz_addProps h; bottomUp f sub
        propertyNames := optMapSize o.propertyNames fun sub h => have := Schema.sz_propNames h; bottomUp f sub }
    f (.obj o')
termination_by s => sizeOf s
decreasing_by all_goals exact this

/--
**Type-Preserving Draft 2020-12 Schema Simplifier**:
Fuses dead-keyword pruning, numeric bound tightening, unsatisfiability folding, and
boolean algebra simplification directly on `Draft202012.Schema` whenever
`c.mayNeedAnnotations == false && noSubVocabSwitch c && rootSchemaIsStandard c`
(where `c = s.toCore`); otherwise returns `s` unchanged so `$ref`/`$dynamicRef`/
`unevaluated*`/custom-metaschema vocabulary switches are always preserved soundly!
-/
def simplify (s : Schema) : Schema :=
  let c := s.toCore
  if c.mayNeedAnnotations == false && noSubVocabSwitch c && rootSchemaIsStandard c then
    bottomUp simplifyLocal s
  else s

/-! #### Simulation Proofs: `(Draft202012.simplify s).toCore = Optimize.simplify s.toCore` -/

private theorem pruneDeadKeywordsObj_toCore (o : SchemaObj)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none) :
    Schema.toCoreObj (pruneDeadKeywordsObj o) = Optimize.pruneDeadKeywordsObj (Schema.toCoreObj o) := by
  unfold pruneDeadKeywordsObj Optimize.pruneDeadKeywordsObj
  simp only [hui, hup, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Schema.toCoreObj]
  cases h : o.«type» with
  | none => simp [h, hui, hup]
  | some tc =>
    cases h1 : (tc.toList.any fun t => t == .number || t == .integer) <;>
    cases h2 : tc.toList.any (· == .string) <;>
    cases h3 : tc.toList.any (· == .array) <;>
    cases h4 : tc.toList.any (· == .object) <;>
    simp [h1, h2, h3, h4]

private theorem mergeNumBounds_toCore (o : SchemaObj) :
    Schema.toCoreObj (mergeNumBounds o) = Optimize.mergeNumBounds (Schema.toCoreObj o) := by
  unfold mergeNumBounds Optimize.mergeNumBounds Schema.toCoreObj
  rfl

private theorem isProvablyUnsat_toCore (o : SchemaObj) :
    isProvablyUnsat o = Optimize.isProvablyUnsat (Schema.toCoreObj o) := by
  rfl

private theorem simplifyNotObj_toCore (o : SchemaObj) :
    (simplifyNotObj o).map Schema.toCoreObj = Optimize.simplifyNotObj (Schema.toCoreObj o) := by
  unfold simplifyNotObj Optimize.simplifyNotObj
  cases h : o.«not» with
  | none => simp [Schema.toCoreObj, h]
  | some sub =>
    cases sub with
    | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h]
    | obj o' => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h]

private theorem simplifyAllOfObj_toCore (o : SchemaObj) :
    (simplifyAllOfObj o).map Schema.toCoreObj = Optimize.simplifyAllOfObj (Schema.toCoreObj o) := by
  unfold simplifyAllOfObj Optimize.simplifyAllOfObj
  cases h : o.allOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hany : nel.toList.any isBoolFalse = (nel.toList.map Schema.toCore).any Optimize.isBoolFalse :=
      list_any_map _ _ _ _ isBoolFalse_eq
    rw [hany]
    cases (nel.toList.map Schema.toCore).any Optimize.isBoolFalse with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt : (nel.toList.filter fun s => !isBoolTrue s).map Schema.toCore =
          (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolTrue s :=
        list_filter_map _ _ _ _ (fun s => by rw [isBoolTrue_eq])
      have hfl := map_fromList?_toCore Schema.toCore (nel.toList.filter fun s => !isBoolTrue s)
      rw [hfilt] at hfl
      congr 2

private theorem simplifyAnyOfObj_toCore (o : SchemaObj) :
    (simplifyAnyOfObj o).map Schema.toCoreObj = Optimize.simplifyAnyOfObj (Schema.toCoreObj o) := by
  unfold simplifyAnyOfObj Optimize.simplifyAnyOfObj
  cases h : o.anyOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hany : nel.toList.any isBoolTrue = (nel.toList.map Schema.toCore).any Optimize.isBoolTrue :=
      list_any_map _ _ _ _ isBoolTrue_eq
    rw [hany]
    cases (nel.toList.map Schema.toCore).any Optimize.isBoolTrue with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt : (nel.toList.filter fun s => !isBoolFalse s).map Schema.toCore =
          (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s :=
        list_filter_map _ _ _ _ (fun s => by rw [isBoolFalse_eq])
      cases hfl : nel.toList.filter (fun s => !isBoolFalse s) with
      | nil =>
        rw [hfl] at hfilt
        simp [NonEmptyList.fromList?, ← hfilt]
      | cons a rest =>
        rw [hfl] at hfilt
        have hne : (List.filter (fun s => !Optimize.isBoolFalse s) (List.map Schema.toCore nel.toList)).isEmpty = false := by
          rw [← hfilt]; rfl
        simp only [NonEmptyList.fromList?]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2
        exact congrArg some hfilt

private theorem simplifyOneOfObj_toCore (o : SchemaObj) :
    (simplifyOneOfObj o).map Schema.toCoreObj = Optimize.simplifyOneOfObj (Schema.toCoreObj o) := by
  unfold simplifyOneOfObj Optimize.simplifyOneOfObj
  cases h : o.oneOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hfilt : (nel.toList.filter fun s => !isBoolFalse s).map Schema.toCore =
        (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s :=
      list_filter_map _ _ _ _ (fun s => by rw [isBoolFalse_eq])
    have hcnt : (nel.toList.filter fun s => !isBoolFalse s).countP isBoolTrue =
        ((nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s).countP Optimize.isBoolTrue := by
      rw [← hfilt]; exact list_countP_map _ _ _ _ isBoolTrue_eq
    rw [← hcnt]
    cases hfl : nel.toList.filter (fun s => !isBoolFalse s) with
    | nil =>
      rw [hfl] at hfilt
      simp [NonEmptyList.fromList?, ← hfilt]
    | cons a rest =>
      rw [hfl] at hfilt
      simp only [NonEmptyList.fromList?, ← hfilt, List.map_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hge : (a :: rest).countP isBoolTrue ≥ 2
      · simp [hge]
      · simp [hge, NonEmptyList.toList]

private theorem simplifyIteObj_toCore (o : SchemaObj) :
    Schema.toCoreObj (simplifyIteObj o) = Optimize.simplifyIteObj (Schema.toCoreObj o) := by
  unfold simplifyIteObj Optimize.simplifyIteObj
  cases h1 : o.«if» with
  | none => simp [Schema.toCoreObj, h1]
  | some ifS =>
    cases h2 : o.«then» <;> cases h3 : o.«else»
    · simp [Schema.toCoreObj, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]

private theorem isTrivialObj_toCore (o : SchemaObj)
    (hr : o.ref = none) (hdr : o.dynamicRef = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none) :
    isTrivialObj o = Optimize.isTrivialObj (Schema.toCoreObj o) := by
  unfold isTrivialObj Optimize.isTrivialObj Schema.toCoreObj
  simp [hr, hdr, hui, hup]

private def LocalNoAnnot (o : SchemaObj) : Prop :=
  o.ref = none ∧ o.dynamicRef = none ∧ o.unevaluatedItems = none ∧ o.unevaluatedProperties = none ∧
  (∀ inner, o.«not» = some (.obj inner) →
    inner.ref = none ∧ inner.dynamicRef = none ∧
    inner.unevaluatedItems = none ∧ inner.unevaluatedProperties = none)

private theorem collapseDoubleNot?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseDoubleNot? o).map Schema.toCore = Optimize.collapseDoubleNot? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, hnotIn⟩
  unfold collapseDoubleNot? Optimize.collapseDoubleNot?
  cases hn : o.«not» with
  | none => simp [Schema.toCoreObj, hn]
  | some sn =>
    cases sn with
    | bool b => simp [Schema.toCoreObj, Schema.toCore_bool, hn]
    | obj inner =>
      rcases hnotIn inner hn with ⟨ir, idr, iui, iup⟩
      have htr1 : isTrivialObj { o with «not» := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with «not» := none } :=
        isTrivialObj_toCore { o with «not» := none } hr hdr hui hup
      have htr2 : isTrivialObj { inner with «not» := none } =
          Optimize.isTrivialObj { Schema.toCoreObj inner with «not» := none } :=
        isTrivialObj_toCore { inner with «not» := none } ir idr iui iup
      have hnotEq : (Schema.toCoreObj o).«not» = some (.obj (Schema.toCoreObj inner)) := by
        simp [Schema.toCoreObj, Schema.toCore_obj_unfold, hn]
      rw [hnotEq]
      dsimp only
      rw [htr1, htr2]
      cases (Optimize.isTrivialObj { Schema.toCoreObj o with «not» := none } &&
          Optimize.isTrivialObj { Schema.toCoreObj inner with «not» := none }) <;> rfl

private theorem collapseSingletonAllOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonAllOf? o).map Schema.toCore = Optimize.collapseSingletonAllOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonAllOf? Optimize.collapseSingletonAllOf?
  cases ha : o.allOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with allOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with allOf := none } :=
        isTrivialObj_toCore { o with allOf := none } hr hdr hui hup
      have hallEq : (Schema.toCoreObj o).allOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [hallEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with allOf := none } <;> rfl

private theorem collapseSingletonAnyOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonAnyOf? o).map Schema.toCore = Optimize.collapseSingletonAnyOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonAnyOf? Optimize.collapseSingletonAnyOf?
  cases ha : o.anyOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with anyOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with anyOf := none } :=
        isTrivialObj_toCore { o with anyOf := none } hr hdr hui hup
      have hanyEq : (Schema.toCoreObj o).anyOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [hanyEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with anyOf := none } <;> rfl

private theorem collapseSingletonOneOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonOneOf? o).map Schema.toCore = Optimize.collapseSingletonOneOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonOneOf? Optimize.collapseSingletonOneOf?
  cases ha : o.oneOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with oneOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with oneOf := none } :=
        isTrivialObj_toCore { o with oneOf := none } hr hdr hui hup
      have honeEq : (Schema.toCoreObj o).oneOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [honeEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with oneOf := none } <;> rfl

private theorem collapseConstIte?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseConstIte? o).map Schema.toCore = Optimize.collapseConstIte? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseConstIte? Optimize.collapseConstIte?
  cases hi : o.«if» with
  | none => simp [Schema.toCoreObj, hi]
  | some ifS =>
    cases ifS with
    | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, hi]
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => simp [Schema.toCoreObj, Schema.toCore_bool, hi, ht]
        | some t =>
          have hifEq : (Schema.toCoreObj o).«if» = some (.bool true) := by
            simp [Schema.toCoreObj, Schema.toCore_bool, hi]
          have htEq : (Schema.toCoreObj o).«then» = some t.toCore := by
            simp [Schema.toCoreObj, ht]
          have htr : isTrivialObj { o with «if» := none } =
              Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none } :=
            isTrivialObj_toCore { o with «if» := none } hr hdr hui hup
          rw [hifEq, htEq]
          dsimp only at htr ⊢
          rw [ht, htEq] at htr
          rw [htr]
          cases Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none, «then» := some t.toCore } <;> rfl
      | false =>
        cases he : o.«else» with
        | none => simp [Schema.toCoreObj, Schema.toCore_bool, hi, he]
        | some e =>
          have hifEq : (Schema.toCoreObj o).«if» = some (.bool false) := by
            simp [Schema.toCoreObj, Schema.toCore_bool, hi]
          have heEq : (Schema.toCoreObj o).«else» = some e.toCore := by
            simp [Schema.toCoreObj, he]
          have htr : isTrivialObj { o with «if» := none } =
              Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none } :=
            isTrivialObj_toCore { o with «if» := none } hr hdr hui hup
          rw [hifEq, heEq]
          dsimp only at htr ⊢
          rw [he, heEq] at htr
          rw [htr]
          cases Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none, «else» := some e.toCore } <;> rfl

private theorem collapseWrapperObj_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseWrapperObj o).toCore = Optimize.collapseWrapperObj (Schema.toCoreObj o) := by
  unfold collapseWrapperObj Optimize.collapseWrapperObj
  rw [isTrivialObj_toCore o hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1]
  cases Optimize.isTrivialObj (Schema.toCoreObj o) with
  | true => simp [Schema.toCore_bool]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := collapseDoubleNot?_toCore o hno
    cases hd : collapseDoubleNot? o with
    | some s => rw [hd] at h1; simp [← h1]
    | none =>
      rw [hd] at h1; simp only [Option.map] at h1; rw [← h1]
      have h2 := collapseSingletonAllOf?_toCore o hno
      cases ha : collapseSingletonAllOf? o with
      | some s => rw [ha] at h2; simp [← h2]
      | none =>
        rw [ha] at h2; simp only [Option.map] at h2; rw [← h2]
        have h3 := collapseSingletonAnyOf?_toCore o hno
        cases hy : collapseSingletonAnyOf? o with
        | some s => rw [hy] at h3; simp [← h3]
        | none =>
          rw [hy] at h3; simp only [Option.map] at h3; rw [← h3]
          have h4 := collapseSingletonOneOf?_toCore o hno
          cases ho : collapseSingletonOneOf? o with
          | some s => rw [ho] at h4; simp [← h4]
          | none =>
            rw [ho] at h4; simp only [Option.map] at h4; rw [← h4]
            have h5 := collapseConstIte?_toCore o hno
            cases hi : collapseConstIte? o with
            | some s => rw [hi] at h5; simp [← h5]
            | none => rw [hi] at h5; simp only [Option.map] at h5; rw [← h5, Schema.toCore_obj_unfold]

private theorem simplifyBoolLocal_toCore (s : Schema)
    (hno : match s with | .bool _ => True | .obj o => LocalNoAnnot o) :
    (simplifyBoolLocal s).toCore = Optimize.simplifyBoolLocal s.toCore := by
  cases s with
  | bool b => simp [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
  | obj o =>
    simp only [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_obj_unfold]
    unfold simplifyBoolObj Optimize.simplifyBoolObj
    have h1 := simplifyNotObj_toCore o
    cases hn : simplifyNotObj o with
    | none => rw [hn] at h1; simp [← h1, Schema.toCore_bool]
    | some o1 =>
      have hr1 : LocalNoAnnot o1 := by
        unfold simplifyNotObj at hn
        cases h : o.«not» with
        | none => rw [h] at hn; injection hn with he; subst he; exact hno
        | some sub =>
          cases sub with
          | bool b =>
            cases b with
            | true => rw [h] at hn; cases hn
            | false =>
              rw [h] at hn; injection hn with he; subst he
              exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, fun _ hc => by cases hc⟩
          | obj _ => rw [h] at hn; injection hn with he; subst he; exact hno
      rw [hn] at h1; rw [← h1]; simp only [Option.map]
      have h2 := simplifyAllOfObj_toCore o1
      cases ha : simplifyAllOfObj o1 with
      | none => rw [ha] at h2; simp [← h2, Schema.toCore_bool]
      | some o2 =>
        have hr2 : LocalNoAnnot o2 := by
          unfold simplifyAllOfObj at ha
          cases h : o1.allOf with
          | none => rw [h] at ha; injection ha with he; subst he; exact hr1
          | some nel =>
            rw [h] at ha; dsimp only at ha
            split at ha
            · cases ha
            · injection ha with he; subst he; exact hr1
        rw [ha] at h2; rw [← h2]; simp only [Option.map]
        have h3 := simplifyAnyOfObj_toCore o2
        cases hy : simplifyAnyOfObj o2 with
        | none => rw [hy] at h3; simp [← h3, Schema.toCore_bool]
        | some o3 =>
          have hr3 : LocalNoAnnot o3 := by
            unfold simplifyAnyOfObj at hy
            cases h : o2.anyOf with
            | none => rw [h] at hy; injection hy with he; subst he; exact hr2
            | some nel =>
              rw [h] at hy; dsimp only at hy
              split at hy
              · injection hy with he; subst he; exact hr2
              · split at hy
                · cases hy
                · injection hy with he; subst he; exact hr2
          rw [hy] at h3; rw [← h3]; simp only [Option.map]
          have h4 := simplifyOneOfObj_toCore o3
          cases ho : simplifyOneOfObj o3 with
          | none => rw [ho] at h4; simp [← h4, Schema.toCore_bool]
          | some o4 =>
            have hr4 : LocalNoAnnot o4 := by
              unfold simplifyOneOfObj at ho
              cases h : o3.oneOf with
              | none => rw [h] at ho; injection ho with he; subst he; exact hr3
              | some nel =>
                rw [h] at ho; dsimp only at ho
                split at ho
                · cases ho
                · split at ho
                  · cases ho
                  · injection ho with he; subst he; exact hr3
            rw [ho] at h4; rw [← h4]; simp only [Option.map]
            have h5 := simplifyIteObj_toCore o4
            have hr5 : LocalNoAnnot (simplifyIteObj o4) := by
              unfold simplifyIteObj
              cases o4.«if» with
              | none => exact hr4
              | some s =>
                cases s with
                | bool b => cases b <;> cases o4.«then» <;> cases o4.«else» <;> exact hr4
                | obj _ => cases o4.«then» <;> cases o4.«else» <;> exact hr4
            rw [← h5]
            exact collapseWrapperObj_toCore _ hr5

private theorem simplifyLocal_toCore (s : Schema)
    (hno : match s with | .bool _ => True | .obj o => LocalNoAnnot o) :
    (simplifyLocal s).toCore = Optimize.simplifyLocal s.toCore := by
  unfold simplifyLocal Optimize.simplifyLocal
  cases s with
  | bool b =>
    simp [pruneDeadKeywordsLocal, Optimize.pruneDeadKeywordsLocal,
          tightenBoundsLocal, Optimize.tightenBoundsLocal,
          simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
  | obj o =>
    rcases hno with ⟨hr, hdr, hui, hup, hnotIn⟩
    simp only [pruneDeadKeywordsLocal, Optimize.pruneDeadKeywordsLocal,
               tightenBoundsLocal, Optimize.tightenBoundsLocal, Schema.toCore_obj_unfold]
    have hp := pruneDeadKeywordsObj_toCore o hui hup
    have hpr : LocalNoAnnot (pruneDeadKeywordsObj o) := by
      unfold pruneDeadKeywordsObj
      simp only [hui, hup, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases o.«type» <;> (dsimp only; exact ⟨hr, hdr, by simp [hui], by simp [hup], hnotIn⟩)
    rw [← hp, ← mergeNumBounds_toCore, ← isProvablyUnsat_toCore]
    cases isProvablyUnsat (mergeNumBounds (pruneDeadKeywordsObj o)) with
    | true => simp [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Schema.toCore_obj_unfold]
      exact simplifyBoolLocal_toCore (.obj (mergeNumBounds (pruneDeadKeywordsObj o)))
        (by unfold mergeNumBounds; exact hpr)

private theorem toCore_simplify_aux (n : Nat) :
    ∀ s : Schema, sizeOf s ≤ n → s.toCore.mayNeedAnnotations = false →
      (bottomUp simplifyLocal s).toCore = Optimize.simplify s.toCore := by
  induction n with
  | zero => intro s hle; cases s <;> simp at hle
  | succ k ih =>
    intro s hle hno
    cases s with
    | bool b =>
      unfold Optimize.simplify
      rw [bottomUp.eq_def, Schema.toCore_bool, Optimize.bottomUp_bool]
      dsimp only
      rw [← Schema.toCore_bool]
      exact simplifyLocal_toCore (.bool b) trivial
    | obj o =>
      unfold Optimize.simplify
      rw [bottomUp.eq_def, Schema.toCore_obj_unfold, Optimize.bottomUp_obj_unfold]
      simp only [optMapSize_eq, listMapSize_eq]
      -- Extract `mayNeedAnnotations = false` for `o` and all children
      rw [Schema.toCore_obj_unfold] at hno
      simp only [Jsonschema.Schema.mayNeedAnnotations, Jsonschema.Schema.objMayNeedAnnotations,
        Schema.toCoreObj, Bool.or_eq_false_iff, Option.isSome_map] at hno
      rcases hno with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrB, hdrB⟩, huiB⟩, hupB⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, hIf⟩, hThen⟩, hElse⟩, hDep⟩, hPre⟩, hIt⟩, hCont⟩, hProp⟩, hPat⟩, hAdd⟩, hPn⟩
      have hr : o.ref = none := by cases h : o.ref <;> simp_all
      have hdr : o.dynamicRef = none := by cases h : o.dynamicRef <;> simp_all
      have hui : o.unevaluatedItems = none := by cases h : o.unevaluatedItems <;> simp_all
      have hup : o.unevaluatedProperties = none := by cases h : o.unevaluatedProperties <;> simp_all
      -- Rewrite `simplifyLocal` at outer node, then show inner `toCoreObj` matches!
      have hnotIn : ∀ inner, o.«not».map (bottomUp simplifyLocal) = some (.obj inner) →
          inner.ref = none ∧ inner.dynamicRef = none ∧
          inner.unevaluatedItems = none ∧ inner.unevaluatedProperties = none := by
        intro inner hmap
        cases hn : o.«not» with
        | none => rw [hn] at hmap; cases hmap
        | some sub =>
          rw [hn] at hmap hNot
          simp only [Option.map, Option.some.injEq] at hmap
          have hsubEq : (bottomUp simplifyLocal sub).toCore = Optimize.simplify sub.toCore :=
            ih sub (by have := Schema.sz_not hn; omega) hNot
          have hmn : (bottomUp simplifyLocal sub).toCore.mayNeedAnnotations = false := by
            rw [hsubEq]; exact Optimize.simplify_preserves_mayNeed sub.toCore hNot
          rw [hmap, Schema.toCore_obj_unfold] at hmn
          simp only [Jsonschema.Schema.mayNeedAnnotations, Jsonschema.Schema.objMayNeedAnnotations,
            Schema.toCoreObj, Bool.or_eq_false_iff, Option.isSome_map] at hmn
          rcases hmn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨irB, idrB⟩, iuiB⟩, iupB⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          exact ⟨by cases h : inner.ref <;> simp_all,
                 by cases h : inner.dynamicRef <;> simp_all,
                 by cases h : inner.unevaluatedItems <;> simp_all,
                 by cases h : inner.unevaluatedProperties <;> simp_all⟩
      have houter := simplifyLocal_toCore (.obj { o with
        allOf := o.allOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        anyOf := o.anyOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        oneOf := o.oneOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        «not» := o.«not».map (bottomUp simplifyLocal)
        «if» := o.«if».map (bottomUp simplifyLocal)
        «then» := o.«then».map (bottomUp simplifyLocal)
        «else» := o.«else».map (bottomUp simplifyLocal)
        dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        prefixItems := o.prefixItems.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        items := o.items.map (bottomUp simplifyLocal)
        contains := o.contains.map (bottomUp simplifyLocal)
        properties := o.properties.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        patternProperties := o.patternProperties.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        additionalProperties := o.additionalProperties.map (bottomUp simplifyLocal)
        propertyNames := o.propertyNames.map (bottomUp simplifyLocal) }) ⟨hr, hdr, hui, hup, hnotIn⟩
      rw [houter]; congr 1
      rw [Schema.toCore_obj_unfold]; congr 1
      -- Compare all 15 child fields!
      have hlistEq : ∀ (xs : List Schema),
          (∀ sub ∈ xs, sizeOf sub < sizeOf (Schema.obj o)) →
          (∀ sub ∈ xs, sub.toCore.mayNeedAnnotations = false) →
          (xs.map (bottomUp simplifyLocal)).map Schema.toCore =
            (xs.map Schema.toCore).map (Optimize.bottomUp Optimize.simplifyLocal) := by
        intro xs hsz hmn
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
          simp only [List.map_cons]
          congr 1
          · exact ih x (by have := hsz x List.mem_cons_self; omega) (hmn x List.mem_cons_self)
          · exact ihx (fun y hy => hsz y (List.mem_cons_of_mem _ hy))
                      (fun y hy => hmn y (List.mem_cons_of_mem _ hy))
      have hassocEq : ∀ {α : Type} (kf : α → String) (ps : List (α × Schema)),
          (∀ p ∈ ps, sizeOf p.2 < sizeOf (Schema.obj o)) →
          (∀ p ∈ ps, p.2.toCore.mayNeedAnnotations = false) →
          (ps.map fun p => (p.1, bottomUp simplifyLocal p.2)).map (fun p => (kf p.1, Schema.toCore p.2)) =
            (ps.map fun p => (kf p.1, Schema.toCore p.2)).map (fun p => (p.1, Optimize.bottomUp Optimize.simplifyLocal p.2)) := by
        intro α kf ps hsz hmn
        induction ps with
        | nil => rfl
        | cons p rest ihp =>
          simp only [List.map_cons]
          congr 1
          · congr 1
            exact ih p.2 (by have := hsz p List.mem_cons_self; omega) (hmn p List.mem_cons_self)
          · exact ihp (fun q hq => hsz q (List.mem_cons_of_mem _ hq))
                      (fun q hq => hmn q (List.mem_cons_of_mem _ hq))
      have hoptEq : ∀ (x : Option Schema),
          (∀ sub, x = some sub → sizeOf sub < sizeOf (Schema.obj o)) →
          (∀ sub, x = some sub → sub.toCore.mayNeedAnnotations = false) →
          (x.map (bottomUp simplifyLocal)).map Schema.toCore =
            (x.map Schema.toCore).map (Optimize.bottomUp Optimize.simplifyLocal) := by
        intro x hsz hmn
        cases x with
        | none => rfl
        | some sub =>
          simp only [Option.map]
          congr 1
          exact ih sub (by have := hsz sub rfl; omega) (hmn sub rfl)
      simp only [Schema.toCoreObj]
      congr 1
      · -- allOf
        cases h : o.allOf with
        | none => rfl
        | some nel =>
          rw [h] at hAll; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_allOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hAll hm)
      · -- anyOf
        cases h : o.anyOf with
        | none => rfl
        | some nel =>
          rw [h] at hAny; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_anyOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hAny hm)
      · -- oneOf
        cases h : o.oneOf with
        | none => rfl
        | some nel =>
          rw [h] at hOne; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_oneOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hOne hm)
      · -- not
        exact hoptEq o.«not» (fun _ h => Schema.sz_not h) (fun _ h => by rw [h] at hNot; exact hNot)
      · -- if
        exact hoptEq o.«if» (fun _ h => Schema.sz_if h) (fun _ h => by rw [h] at hIf; exact hIf)
      · -- then
        exact hoptEq o.«then» (fun _ h => Schema.sz_then h) (fun _ h => by rw [h] at hThen; exact hThen)
      · -- else
        exact hoptEq o.«else» (fun _ h => Schema.sz_else h) (fun _ h => by rw [h] at hElse; exact hElse)
      · -- dependentSchemas
        cases h : o.dependentSchemas with
        | none => rfl
        | some ps =>
          rw [h] at hDep; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hDep
          congr 1
          exact hassocEq (fun x => x) ps (fun p hm => Schema.sz_dep h hm)
            (fun p hm => assocMayNeed_mem_of_map (k := fun x => x) hDep hm)
      · -- prefixItems
        cases h : o.prefixItems with
        | none => rfl
        | some nel =>
          rw [h] at hPre; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_prefix h hm)
            (fun sub hm => listMayNeed_mem_of_map hPre hm)
      · -- items
        exact hoptEq o.items (fun _ h => Schema.sz_items h) (fun _ h => by rw [h] at hIt; exact hIt)
      · -- contains
        exact hoptEq o.contains (fun _ h => Schema.sz_contains h) (fun _ h => by rw [h] at hCont; exact hCont)
      · -- properties
        cases h : o.properties with
        | none => rfl
        | some ps =>
          rw [h] at hProp; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hProp
          congr 1
          exact hassocEq (fun x => x) ps (fun p hm => Schema.sz_props h hm)
            (fun p hm => assocMayNeed_mem_of_map (k := fun x => x) hProp hm)
      · -- patternProperties
        cases h : o.patternProperties with
        | none => rfl
        | some ps =>
          rw [h] at hPat; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hPat
          congr 1
          exact hassocEq (·.source) ps (fun p hm => Schema.sz_patProps h hm) (fun p hm => assocMayNeed_mem_of_map hPat hm)
      · -- additionalProperties
        exact hoptEq o.additionalProperties (fun _ h => Schema.sz_addProps h) (fun _ h => by rw [h] at hAdd; exact hAdd)
      · -- propertyNames
        exact hoptEq o.propertyNames (fun _ h => Schema.sz_propNames h) (fun _ h => by rw [h] at hPn; exact hPn)

/-- **Exact Simulation Theorem**: `Draft202012.simplify` agrees bit-for-bit with `Optimize.simplify` on `toCore`. -/
theorem simplify_toCore (s : Schema) (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true)
    (hstd : rootSchemaIsStandard s.toCore = true) :
    (simplify s).toCore = Optimize.simplify s.toCore := by
  unfold simplify
  simp only [hno, hns, hstd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact toCore_simplify_aux (sizeOf s) s (Nat.le_refl _) hno

end Jsonschema.Draft202012

/-! ### 3. Type-Preserving JSON Schema v1 Simplifier (`V1.simplify`) -/

namespace Jsonschema.V1

open Jsonschema.Optimize Jsonschema.Spec

def isBoolTrue : Schema → Bool | .bool true => true | _ => false
def isBoolFalse : Schema → Bool | .bool false => true | _ => false

private theorem isBoolTrue_eq (s : Schema) : isBoolTrue s = Optimize.isBoolTrue s.toCore := by
  cases s with
  | bool b => cases b <;> simp [isBoolTrue, Optimize.isBoolTrue, Schema.toCore_bool]
  | obj o => simp [isBoolTrue, Optimize.isBoolTrue, Schema.toCore_obj_unfold]

private theorem isBoolFalse_eq (s : Schema) : isBoolFalse s = Optimize.isBoolFalse s.toCore := by
  cases s with
  | bool b => cases b <;> simp [isBoolFalse, Optimize.isBoolFalse, Schema.toCore_bool]
  | obj o => simp [isBoolFalse, Optimize.isBoolFalse, Schema.toCore_obj_unfold]

/-- Drop validation & applicator keywords provably vacuous under `o.«type»` (preserving v1 refined types). -/
def pruneDeadKeywordsObj (o : SchemaObj) : SchemaObj :=
  if o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome then o
  else
    match o.«type» with
    | none => o
    | some tc =>
      let ts := tc.toList
      let allowsNum := ts.any fun t => t == .number || t == .integer
      let allowsStr := ts.any (· == .string)
      let allowsArr := ts.any (· == .array)
      let allowsObj := ts.any (· == .object)
      { o with
        multipleOf := if allowsNum then o.multipleOf else none
        maximum := if allowsNum then o.maximum else none
        exclusiveMaximum := if allowsNum then o.exclusiveMaximum else none
        minimum := if allowsNum then o.minimum else none
        exclusiveMinimum := if allowsNum then o.exclusiveMinimum else none
        maxLength := if allowsStr then o.maxLength else none
        minLength := if allowsStr then o.minLength else none
        pattern := if allowsStr then o.pattern else none
        maxItems := if allowsArr then o.maxItems else none
        minItems := if allowsArr then o.minItems else none
        uniqueItems := if allowsArr then o.uniqueItems else none
        prefixItems := if allowsArr then o.prefixItems else none
        items := if allowsArr then o.items else none
        contains := if allowsArr then o.contains else none
        maxContains := if allowsArr then o.maxContains else none
        minContains := if allowsArr then o.minContains else none
        maxProperties := if allowsObj then o.maxProperties else none
        minProperties := if allowsObj then o.minProperties else none
        required := if allowsObj then o.required else none
        dependentRequired := if allowsObj then o.dependentRequired else none
        dependentSchemas := if allowsObj then o.dependentSchemas else none
        properties := if allowsObj then o.properties else none
        patternProperties := if allowsObj then o.patternProperties else none
        additionalProperties := if allowsObj then o.additionalProperties else none
        propertyNames := if allowsObj then o.propertyNames else none }

def pruneDeadKeywordsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => .obj (pruneDeadKeywordsObj o)

/-- Tighten numeric bounds on a single `V1.SchemaObj`. -/
def mergeNumBounds (o : SchemaObj) : SchemaObj :=
  let (min', emin') :=
    match o.minimum, o.exclusiveMinimum with
    | some lo, some elo =>
      if lo.bleFast elo then (none, some elo) else (some lo, none)
    | a, b => (a, b)
  let (max', emax') :=
    match o.maximum, o.exclusiveMaximum with
    | some hi, some ehi =>
      if ehi.bleFast hi then (none, some ehi) else (some hi, none)
    | a, b => (a, b)
  { o with minimum := min', exclusiveMinimum := emin', maximum := max', exclusiveMaximum := emax' }

/-- Check whether `o`'s validation constraints are provably unsatisfiable for every `Value`. -/
def isProvablyUnsat (o : SchemaObj) : Bool :=
  let typeList? := o.«type».map TypeConstraint.toList
  (match typeList? with | some [] => true | _ => false) ||
  (match o.«enum» with | some [] => true | _ => false) ||
  (match o.«const», typeList? with
   | some c, some ts => !(checkTypeB ts c)
   | _, _ => false) ||
  (match o.«const», o.«enum» with
   | some c, some es => !(checkEnumB es c)
   | _, _ => false) ||
  (match typeList? with
   | some ts =>
     if onlyAllowsNumbers ts then
       (match o.minimum, o.maximum with | some lo, some hi => hi.bltFast lo | _, _ => false) ||
       (match o.minimum, o.exclusiveMaximum with | some lo, some ehi => ehi.bleFast lo | _, _ => false) ||
       (match o.exclusiveMinimum, o.maximum with | some elo, some hi => hi.bleFast elo | _, _ => false) ||
       (match o.exclusiveMinimum, o.exclusiveMaximum with | some elo, some ehi => ehi.bleFast elo | _, _ => false)
     else false
   | none => false) ||
  (match typeList?, o.minLength, o.maxLength with
   | some ts, some lo, some hi => onlyAllowsType .string ts && decide (hi < lo)
   | _, _, _ => false) ||
  (match typeList?, o.minItems, o.maxItems with
   | some ts, some lo, some hi => onlyAllowsType .array ts && decide (hi < lo)
   | _, _, _ => false) ||
  (match typeList?, o.minProperties, o.maxProperties with
   | some ts, some lo, some hi => onlyAllowsType .object ts && decide (hi < lo)
   | _, _, _ => false)

def tightenBoundsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o =>
    let o1 := mergeNumBounds o
    if isProvablyUnsat o1 then .bool false
    else .obj o1

def isTrivialObj (o : SchemaObj) : Bool :=
  o.ref.isNone && o.dynamicRef.isNone &&
  o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone &&
  o.«type».isNone && o.«enum».isNone && o.«const».isNone &&
  o.multipleOf.isNone && o.maximum.isNone && o.exclusiveMaximum.isNone &&
  o.minimum.isNone && o.exclusiveMinimum.isNone &&
  o.maxLength.isNone && o.minLength.isNone && o.pattern.isNone &&
  o.maxItems.isNone && o.minItems.isNone && o.uniqueItems.isNone &&
  o.maxProperties.isNone && o.minProperties.isNone && o.required.isNone && o.dependentRequired.isNone &&
  o.allOf.isNone && o.anyOf.isNone && o.oneOf.isNone && o.«not».isNone && o.«if».isNone &&
  o.dependentSchemas.isNone && o.prefixItems.isNone && o.items.isNone && o.contains.isNone &&
  o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
  o.propertyNames.isNone

def simplifyNotObj (o : SchemaObj) : Option SchemaObj :=
  match o.«not» with
  | some (.bool true) => none
  | some (.bool false) => some { o with «not» := none }
  | _ => some o

def simplifyAllOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.allOf with
  | none => some o
  | some nel =>
    let subs := nel.toList
    if subs.any isBoolFalse then none
    else
      let filtered := subs.filter (fun s => !isBoolTrue s)
      some { o with allOf := NonEmptyList.fromList? filtered }

def simplifyAnyOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.anyOf with
  | none => some o
  | some nel =>
    let subs := nel.toList
    if subs.any isBoolTrue then some { o with anyOf := none }
    else
      match NonEmptyList.fromList? (subs.filter (fun s => !isBoolFalse s)) with
      | none => none
      | some nel' => some { o with anyOf := some nel' }

def simplifyOneOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.oneOf with
  | none => some o
  | some nel =>
    let filtered := nel.toList.filter (fun s => !isBoolFalse s)
    match NonEmptyList.fromList? filtered with
    | none => none
    | some nel' =>
      if filtered.countP isBoolTrue ≥ 2 then none
      else some { o with oneOf := some nel' }

def simplifyIteObj (o : SchemaObj) : SchemaObj :=
  match o.«if», o.«then», o.«else» with
  | some _, none, none => { o with «if» := none }
  | some (.bool true), none, some _ => { o with «if» := none, «else» := none }
  | some (.bool false), some _, none => { o with «if» := none, «then» := none }
  | _, _, _ => o

def collapseDoubleNot? (o : SchemaObj) : Option Schema :=
  match o.«not» with
  | some (.obj inner) =>
    if isTrivialObj { o with «not» := none } && isTrivialObj { inner with «not» := none } then
      inner.«not»
    else none
  | _ => none

def collapseSingletonAllOf? (o : SchemaObj) : Option Schema :=
  match o.allOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with allOf := none } then some s else none
  | _ => none

def collapseSingletonAnyOf? (o : SchemaObj) : Option Schema :=
  match o.anyOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with anyOf := none } then some s else none
  | _ => none

def collapseSingletonOneOf? (o : SchemaObj) : Option Schema :=
  match o.oneOf with
  | some ⟨s, []⟩ => if isTrivialObj { o with oneOf := none } then some s else none
  | _ => none

def collapseConstIte? (o : SchemaObj) : Option Schema :=
  match o.«if», o.«then», o.«else» with
  | some (.bool true), some t, _ => if isTrivialObj { o with «if» := none } then some t else none
  | some (.bool false), _, some e => if isTrivialObj { o with «if» := none } then some e else none
  | _, _, _ => none

def collapseWrapperObj (o : SchemaObj) : Schema :=
  if isTrivialObj o then .bool true
  else
    match collapseDoubleNot? o with
    | some s => s
    | none =>
      match collapseSingletonAllOf? o with
      | some s => s
      | none =>
        match collapseSingletonAnyOf? o with
        | some s => s
        | none =>
          match collapseSingletonOneOf? o with
          | some s => s
          | none =>
            match collapseConstIte? o with
            | some s => s
            | none => .obj o

def simplifyBoolObj (o : SchemaObj) : Schema :=
  match simplifyNotObj o with
  | none => .bool false
  | some o1 =>
    match simplifyAllOfObj o1 with
    | none => .bool false
    | some o2 =>
      match simplifyAnyOfObj o2 with
      | none => .bool false
      | some o3 =>
        match simplifyOneOfObj o3 with
        | none => .bool false
        | some o4 => collapseWrapperObj (simplifyIteObj o4)

def simplifyBoolLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => simplifyBoolObj o

/-- Fused single-node local simplifier for `V1.Schema`. -/
def simplifyLocal (s : Schema) : Schema :=
  simplifyBoolLocal (tightenBoundsLocal (pruneDeadKeywordsLocal s))

/-- Bottom-up structural traversal on `V1.Schema` (preserving all v1 refined types). -/
def bottomUp (f : Schema → Schema) : Schema → Schema
  | .bool b => f (.bool b)
  | .obj o =>
    let o' : SchemaObj :=
      { o with
        allOf := optMapSize o.allOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_allOf h hm; bottomUp f sub
        anyOf := optMapSize o.anyOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_anyOf h hm; bottomUp f sub
        oneOf := optMapSize o.oneOf fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_oneOf h hm; bottomUp f sub
        «not» := optMapSize o.«not» fun sub h => have := Schema.sz_not h; bottomUp f sub
        «if» := optMapSize o.«if» fun sub h => have := Schema.sz_if h; bottomUp f sub
        «then» := optMapSize o.«then» fun sub h => have := Schema.sz_then h; bottomUp f sub
        «else» := optMapSize o.«else» fun sub h => have := Schema.sz_else h; bottomUp f sub
        dependentSchemas := optMapSize o.dependentSchemas fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_dep h hm; (p.1, bottomUp f p.2)
        prefixItems := optMapSize o.prefixItems fun nel h =>
          nelMapSize nel fun sub hm => have := Schema.sz_prefix h hm; bottomUp f sub
        items := optMapSize o.items fun sub h => have := Schema.sz_items h; bottomUp f sub
        contains := optMapSize o.contains fun sub h => have := Schema.sz_contains h; bottomUp f sub
        properties := optMapSize o.properties fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_props h hm; (p.1, bottomUp f p.2)
        patternProperties := optMapSize o.patternProperties fun ps h =>
          listMapSize ps fun p hm => have := Schema.sz_patProps h hm; (p.1, bottomUp f p.2)
        additionalProperties := optMapSize o.additionalProperties fun sub h => have := Schema.sz_addProps h; bottomUp f sub
        propertyNames := optMapSize o.propertyNames fun sub h => have := Schema.sz_propNames h; bottomUp f sub }
    f (.obj o')
termination_by s => sizeOf s
decreasing_by all_goals exact this

/--
**Type-Preserving JSON Schema v1 Simplifier**:
Fuses dead-keyword pruning, numeric bound tightening, unsatisfiability folding, and
boolean algebra simplification directly on `V1.Schema` whenever
`c.mayNeedAnnotations == false && noSubVocabSwitch c && rootSchemaIsStandard c`
(where `c = s.toCore`); otherwise returns `s` unchanged so `$ref`/`$dynamicRef`/
`unevaluated*`/custom-metaschema vocabulary switches are always preserved soundly!
-/
def simplify (s : Schema) : Schema :=
  let c := s.toCore
  if c.mayNeedAnnotations == false && noSubVocabSwitch c && rootSchemaIsStandard c then
    bottomUp simplifyLocal s
  else s

/-! #### Simulation Proofs: `(V1.simplify s).toCore = Optimize.simplify s.toCore` -/

private theorem pruneDeadKeywordsObj_toCore (o : SchemaObj)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none) :
    Schema.toCoreObj (pruneDeadKeywordsObj o) = Optimize.pruneDeadKeywordsObj (Schema.toCoreObj o) := by
  unfold pruneDeadKeywordsObj Optimize.pruneDeadKeywordsObj
  simp only [hui, hup, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Schema.toCoreObj]
  cases h : o.«type» with
  | none => simp [h, hui, hup]
  | some tc =>
    cases h1 : (tc.toList.any fun t => t == .number || t == .integer) <;>
    cases h2 : tc.toList.any (· == .string) <;>
    cases h3 : tc.toList.any (· == .array) <;>
    cases h4 : tc.toList.any (· == .object) <;>
    simp [h1, h2, h3, h4]

private theorem mergeNumBounds_toCore (o : SchemaObj) :
    Schema.toCoreObj (mergeNumBounds o) = Optimize.mergeNumBounds (Schema.toCoreObj o) := by
  unfold mergeNumBounds Optimize.mergeNumBounds Schema.toCoreObj
  rfl

private theorem isProvablyUnsat_toCore (o : SchemaObj) :
    isProvablyUnsat o = Optimize.isProvablyUnsat (Schema.toCoreObj o) := by
  rfl

private theorem simplifyNotObj_toCore (o : SchemaObj) :
    (simplifyNotObj o).map Schema.toCoreObj = Optimize.simplifyNotObj (Schema.toCoreObj o) := by
  unfold simplifyNotObj Optimize.simplifyNotObj
  cases h : o.«not» with
  | none => simp [Schema.toCoreObj, h]
  | some sub =>
    cases sub with
    | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h]
    | obj o' => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h]

private theorem simplifyAllOfObj_toCore (o : SchemaObj) :
    (simplifyAllOfObj o).map Schema.toCoreObj = Optimize.simplifyAllOfObj (Schema.toCoreObj o) := by
  unfold simplifyAllOfObj Optimize.simplifyAllOfObj
  cases h : o.allOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hany : nel.toList.any isBoolFalse = (nel.toList.map Schema.toCore).any Optimize.isBoolFalse :=
      list_any_map _ _ _ _ isBoolFalse_eq
    rw [hany]
    cases (nel.toList.map Schema.toCore).any Optimize.isBoolFalse with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt : (nel.toList.filter fun s => !isBoolTrue s).map Schema.toCore =
          (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolTrue s :=
        list_filter_map _ _ _ _ (fun s => by rw [isBoolTrue_eq])
      have hfl := map_fromList?_toCore Schema.toCore (nel.toList.filter fun s => !isBoolTrue s)
      rw [hfilt] at hfl
      congr 2

private theorem simplifyAnyOfObj_toCore (o : SchemaObj) :
    (simplifyAnyOfObj o).map Schema.toCoreObj = Optimize.simplifyAnyOfObj (Schema.toCoreObj o) := by
  unfold simplifyAnyOfObj Optimize.simplifyAnyOfObj
  cases h : o.anyOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hany : nel.toList.any isBoolTrue = (nel.toList.map Schema.toCore).any Optimize.isBoolTrue :=
      list_any_map _ _ _ _ isBoolTrue_eq
    rw [hany]
    cases (nel.toList.map Schema.toCore).any Optimize.isBoolTrue with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt : (nel.toList.filter fun s => !isBoolFalse s).map Schema.toCore =
          (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s :=
        list_filter_map _ _ _ _ (fun s => by rw [isBoolFalse_eq])
      cases hfl : nel.toList.filter (fun s => !isBoolFalse s) with
      | nil =>
        rw [hfl] at hfilt
        simp [NonEmptyList.fromList?, ← hfilt]
      | cons a rest =>
        rw [hfl] at hfilt
        have hne : (List.filter (fun s => !Optimize.isBoolFalse s) (List.map Schema.toCore nel.toList)).isEmpty = false := by
          rw [← hfilt]; rfl
        simp only [NonEmptyList.fromList?]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2
        exact congrArg some hfilt

private theorem simplifyOneOfObj_toCore (o : SchemaObj) :
    (simplifyOneOfObj o).map Schema.toCoreObj = Optimize.simplifyOneOfObj (Schema.toCoreObj o) := by
  unfold simplifyOneOfObj Optimize.simplifyOneOfObj
  cases h : o.oneOf with
  | none => simp [Schema.toCoreObj, h]
  | some nel =>
    simp only [Schema.toCoreObj, h, Option.map]
    have hfilt : (nel.toList.filter fun s => !isBoolFalse s).map Schema.toCore =
        (nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s :=
      list_filter_map _ _ _ _ (fun s => by rw [isBoolFalse_eq])
    have hcnt : (nel.toList.filter fun s => !isBoolFalse s).countP isBoolTrue =
        ((nel.toList.map Schema.toCore).filter fun s => !Optimize.isBoolFalse s).countP Optimize.isBoolTrue := by
      rw [← hfilt]; exact list_countP_map _ _ _ _ isBoolTrue_eq
    rw [← hcnt]
    cases hfl : nel.toList.filter (fun s => !isBoolFalse s) with
    | nil =>
      rw [hfl] at hfilt
      simp [NonEmptyList.fromList?, ← hfilt]
    | cons a rest =>
      rw [hfl] at hfilt
      simp only [NonEmptyList.fromList?, ← hfilt, List.map_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hge : (a :: rest).countP isBoolTrue ≥ 2
      · simp [hge]
      · simp [hge, NonEmptyList.toList]

private theorem simplifyIteObj_toCore (o : SchemaObj) :
    Schema.toCoreObj (simplifyIteObj o) = Optimize.simplifyIteObj (Schema.toCoreObj o) := by
  unfold simplifyIteObj Optimize.simplifyIteObj
  cases h1 : o.«if» with
  | none => simp [Schema.toCoreObj, h1]
  | some ifS =>
    cases h2 : o.«then» <;> cases h3 : o.«else»
    · simp [Schema.toCoreObj, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]
    · cases ifS with
      | bool b => cases b <;> simp [Schema.toCoreObj, Schema.toCore_bool, h1, h2, h3]
      | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, h1, h2, h3]

private theorem isTrivialObj_toCore (o : SchemaObj)
    (hr : o.ref = none) (hdr : o.dynamicRef = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none) :
    isTrivialObj o = Optimize.isTrivialObj (Schema.toCoreObj o) := by
  unfold isTrivialObj Optimize.isTrivialObj Schema.toCoreObj
  simp [hr, hdr, hui, hup]

private def LocalNoAnnot (o : SchemaObj) : Prop :=
  o.ref = none ∧ o.dynamicRef = none ∧ o.unevaluatedItems = none ∧ o.unevaluatedProperties = none ∧
  (∀ inner, o.«not» = some (.obj inner) →
    inner.ref = none ∧ inner.dynamicRef = none ∧
    inner.unevaluatedItems = none ∧ inner.unevaluatedProperties = none)

private theorem collapseDoubleNot?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseDoubleNot? o).map Schema.toCore = Optimize.collapseDoubleNot? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, hnotIn⟩
  unfold collapseDoubleNot? Optimize.collapseDoubleNot?
  cases hn : o.«not» with
  | none => simp [Schema.toCoreObj, hn]
  | some sn =>
    cases sn with
    | bool b => simp [Schema.toCoreObj, Schema.toCore_bool, hn]
    | obj inner =>
      rcases hnotIn inner hn with ⟨ir, idr, iui, iup⟩
      have htr1 : isTrivialObj { o with «not» := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with «not» := none } :=
        isTrivialObj_toCore { o with «not» := none } hr hdr hui hup
      have htr2 : isTrivialObj { inner with «not» := none } =
          Optimize.isTrivialObj { Schema.toCoreObj inner with «not» := none } :=
        isTrivialObj_toCore { inner with «not» := none } ir idr iui iup
      have hnotEq : (Schema.toCoreObj o).«not» = some (.obj (Schema.toCoreObj inner)) := by
        simp [Schema.toCoreObj, Schema.toCore_obj_unfold, hn]
      rw [hnotEq]
      dsimp only
      rw [htr1, htr2]
      cases (Optimize.isTrivialObj { Schema.toCoreObj o with «not» := none } &&
          Optimize.isTrivialObj { Schema.toCoreObj inner with «not» := none }) <;> rfl

private theorem collapseSingletonAllOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonAllOf? o).map Schema.toCore = Optimize.collapseSingletonAllOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonAllOf? Optimize.collapseSingletonAllOf?
  cases ha : o.allOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with allOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with allOf := none } :=
        isTrivialObj_toCore { o with allOf := none } hr hdr hui hup
      have hallEq : (Schema.toCoreObj o).allOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [hallEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with allOf := none } <;> rfl

private theorem collapseSingletonAnyOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonAnyOf? o).map Schema.toCore = Optimize.collapseSingletonAnyOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonAnyOf? Optimize.collapseSingletonAnyOf?
  cases ha : o.anyOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with anyOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with anyOf := none } :=
        isTrivialObj_toCore { o with anyOf := none } hr hdr hui hup
      have hanyEq : (Schema.toCoreObj o).anyOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [hanyEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with anyOf := none } <;> rfl

private theorem collapseSingletonOneOf?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseSingletonOneOf? o).map Schema.toCore = Optimize.collapseSingletonOneOf? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseSingletonOneOf? Optimize.collapseSingletonOneOf?
  cases ha : o.oneOf with
  | none => simp [Schema.toCoreObj, ha]
  | some nel =>
    rcases nel with ⟨s, tail⟩
    cases tail with
    | cons s2 rest => simp [Schema.toCoreObj, ha, NonEmptyList.toList]
    | nil =>
      have htr : isTrivialObj { o with oneOf := none } =
          Optimize.isTrivialObj { Schema.toCoreObj o with oneOf := none } :=
        isTrivialObj_toCore { o with oneOf := none } hr hdr hui hup
      have honeEq : (Schema.toCoreObj o).oneOf = some [s.toCore] := by
        simp [Schema.toCoreObj, ha, NonEmptyList.toList]
      rw [honeEq]
      dsimp only
      rw [htr]
      cases Optimize.isTrivialObj { Schema.toCoreObj o with oneOf := none } <;> rfl

private theorem collapseConstIte?_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseConstIte? o).map Schema.toCore = Optimize.collapseConstIte? (Schema.toCoreObj o) := by
  rcases hno with ⟨hr, hdr, hui, hup, _⟩
  unfold collapseConstIte? Optimize.collapseConstIte?
  cases hi : o.«if» with
  | none => simp [Schema.toCoreObj, hi]
  | some ifS =>
    cases ifS with
    | obj _ => simp [Schema.toCoreObj, Schema.toCore_obj_unfold, hi]
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => simp [Schema.toCoreObj, Schema.toCore_bool, hi, ht]
        | some t =>
          have hifEq : (Schema.toCoreObj o).«if» = some (.bool true) := by
            simp [Schema.toCoreObj, Schema.toCore_bool, hi]
          have htEq : (Schema.toCoreObj o).«then» = some t.toCore := by
            simp [Schema.toCoreObj, ht]
          have htr : isTrivialObj { o with «if» := none } =
              Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none } :=
            isTrivialObj_toCore { o with «if» := none } hr hdr hui hup
          rw [hifEq, htEq]
          dsimp only at htr ⊢
          rw [ht, htEq] at htr
          rw [htr]
          cases Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none, «then» := some t.toCore } <;> rfl
      | false =>
        cases he : o.«else» with
        | none => simp [Schema.toCoreObj, Schema.toCore_bool, hi, he]
        | some e =>
          have hifEq : (Schema.toCoreObj o).«if» = some (.bool false) := by
            simp [Schema.toCoreObj, Schema.toCore_bool, hi]
          have heEq : (Schema.toCoreObj o).«else» = some e.toCore := by
            simp [Schema.toCoreObj, he]
          have htr : isTrivialObj { o with «if» := none } =
              Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none } :=
            isTrivialObj_toCore { o with «if» := none } hr hdr hui hup
          rw [hifEq, heEq]
          dsimp only at htr ⊢
          rw [he, heEq] at htr
          rw [htr]
          cases Optimize.isTrivialObj { Schema.toCoreObj o with «if» := none, «else» := some e.toCore } <;> rfl

private theorem collapseWrapperObj_toCore (o : SchemaObj) (hno : LocalNoAnnot o) :
    (collapseWrapperObj o).toCore = Optimize.collapseWrapperObj (Schema.toCoreObj o) := by
  unfold collapseWrapperObj Optimize.collapseWrapperObj
  rw [isTrivialObj_toCore o hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1]
  cases Optimize.isTrivialObj (Schema.toCoreObj o) with
  | true => simp [Schema.toCore_bool]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := collapseDoubleNot?_toCore o hno
    cases hd : collapseDoubleNot? o with
    | some s => rw [hd] at h1; simp [← h1]
    | none =>
      rw [hd] at h1; simp only [Option.map] at h1; rw [← h1]
      have h2 := collapseSingletonAllOf?_toCore o hno
      cases ha : collapseSingletonAllOf? o with
      | some s => rw [ha] at h2; simp [← h2]
      | none =>
        rw [ha] at h2; simp only [Option.map] at h2; rw [← h2]
        have h3 := collapseSingletonAnyOf?_toCore o hno
        cases hy : collapseSingletonAnyOf? o with
        | some s => rw [hy] at h3; simp [← h3]
        | none =>
          rw [hy] at h3; simp only [Option.map] at h3; rw [← h3]
          have h4 := collapseSingletonOneOf?_toCore o hno
          cases ho : collapseSingletonOneOf? o with
          | some s => rw [ho] at h4; simp [← h4]
          | none =>
            rw [ho] at h4; simp only [Option.map] at h4; rw [← h4]
            have h5 := collapseConstIte?_toCore o hno
            cases hi : collapseConstIte? o with
            | some s => rw [hi] at h5; simp [← h5]
            | none => rw [hi] at h5; simp only [Option.map] at h5; rw [← h5, Schema.toCore_obj_unfold]

private theorem simplifyBoolLocal_toCore (s : Schema)
    (hno : match s with | .bool _ => True | .obj o => LocalNoAnnot o) :
    (simplifyBoolLocal s).toCore = Optimize.simplifyBoolLocal s.toCore := by
  cases s with
  | bool b => simp [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
  | obj o =>
    simp only [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_obj_unfold]
    unfold simplifyBoolObj Optimize.simplifyBoolObj
    have h1 := simplifyNotObj_toCore o
    cases hn : simplifyNotObj o with
    | none => rw [hn] at h1; simp [← h1, Schema.toCore_bool]
    | some o1 =>
      have hr1 : LocalNoAnnot o1 := by
        unfold simplifyNotObj at hn
        cases h : o.«not» with
        | none => rw [h] at hn; injection hn with he; subst he; exact hno
        | some sub =>
          cases sub with
          | bool b =>
            cases b with
            | true => rw [h] at hn; cases hn
            | false =>
              rw [h] at hn; injection hn with he; subst he
              exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, fun _ hc => by cases hc⟩
          | obj _ => rw [h] at hn; injection hn with he; subst he; exact hno
      rw [hn] at h1; rw [← h1]; simp only [Option.map]
      have h2 := simplifyAllOfObj_toCore o1
      cases ha : simplifyAllOfObj o1 with
      | none => rw [ha] at h2; simp [← h2, Schema.toCore_bool]
      | some o2 =>
        have hr2 : LocalNoAnnot o2 := by
          unfold simplifyAllOfObj at ha
          cases h : o1.allOf with
          | none => rw [h] at ha; injection ha with he; subst he; exact hr1
          | some nel =>
            rw [h] at ha; dsimp only at ha
            split at ha
            · cases ha
            · injection ha with he; subst he; exact hr1
        rw [ha] at h2; rw [← h2]; simp only [Option.map]
        have h3 := simplifyAnyOfObj_toCore o2
        cases hy : simplifyAnyOfObj o2 with
        | none => rw [hy] at h3; simp [← h3, Schema.toCore_bool]
        | some o3 =>
          have hr3 : LocalNoAnnot o3 := by
            unfold simplifyAnyOfObj at hy
            cases h : o2.anyOf with
            | none => rw [h] at hy; injection hy with he; subst he; exact hr2
            | some nel =>
              rw [h] at hy; dsimp only at hy
              split at hy
              · injection hy with he; subst he; exact hr2
              · split at hy
                · cases hy
                · injection hy with he; subst he; exact hr2
          rw [hy] at h3; rw [← h3]; simp only [Option.map]
          have h4 := simplifyOneOfObj_toCore o3
          cases ho : simplifyOneOfObj o3 with
          | none => rw [ho] at h4; simp [← h4, Schema.toCore_bool]
          | some o4 =>
            have hr4 : LocalNoAnnot o4 := by
              unfold simplifyOneOfObj at ho
              cases h : o3.oneOf with
              | none => rw [h] at ho; injection ho with he; subst he; exact hr3
              | some nel =>
                rw [h] at ho; dsimp only at ho
                split at ho
                · cases ho
                · split at ho
                  · cases ho
                  · injection ho with he; subst he; exact hr3
            rw [ho] at h4; rw [← h4]; simp only [Option.map]
            have h5 := simplifyIteObj_toCore o4
            have hr5 : LocalNoAnnot (simplifyIteObj o4) := by
              unfold simplifyIteObj
              cases o4.«if» with
              | none => exact hr4
              | some s =>
                cases s with
                | bool b => cases b <;> cases o4.«then» <;> cases o4.«else» <;> exact hr4
                | obj _ => cases o4.«then» <;> cases o4.«else» <;> exact hr4
            rw [← h5]
            exact collapseWrapperObj_toCore _ hr5

private theorem simplifyLocal_toCore (s : Schema)
    (hno : match s with | .bool _ => True | .obj o => LocalNoAnnot o) :
    (simplifyLocal s).toCore = Optimize.simplifyLocal s.toCore := by
  unfold simplifyLocal Optimize.simplifyLocal
  cases s with
  | bool b =>
    simp [pruneDeadKeywordsLocal, Optimize.pruneDeadKeywordsLocal,
          tightenBoundsLocal, Optimize.tightenBoundsLocal,
          simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
  | obj o =>
    rcases hno with ⟨hr, hdr, hui, hup, hnotIn⟩
    simp only [pruneDeadKeywordsLocal, Optimize.pruneDeadKeywordsLocal,
               tightenBoundsLocal, Optimize.tightenBoundsLocal, Schema.toCore_obj_unfold]
    have hp := pruneDeadKeywordsObj_toCore o hui hup
    have hpr : LocalNoAnnot (pruneDeadKeywordsObj o) := by
      unfold pruneDeadKeywordsObj
      simp only [hui, hup, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases o.«type» <;> (dsimp only; exact ⟨hr, hdr, by simp [hui], by simp [hup], hnotIn⟩)
    rw [← hp, ← mergeNumBounds_toCore, ← isProvablyUnsat_toCore]
    cases isProvablyUnsat (mergeNumBounds (pruneDeadKeywordsObj o)) with
    | true => simp [simplifyBoolLocal, Optimize.simplifyBoolLocal, Schema.toCore_bool]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Schema.toCore_obj_unfold]
      exact simplifyBoolLocal_toCore (.obj (mergeNumBounds (pruneDeadKeywordsObj o)))
        (by unfold mergeNumBounds; exact hpr)

private theorem toCore_simplify_aux (n : Nat) :
    ∀ s : Schema, sizeOf s ≤ n → s.toCore.mayNeedAnnotations = false →
      (bottomUp simplifyLocal s).toCore = Optimize.simplify s.toCore := by
  induction n with
  | zero => intro s hle; cases s <;> simp at hle
  | succ k ih =>
    intro s hle hno
    cases s with
    | bool b =>
      unfold Optimize.simplify
      rw [bottomUp.eq_def, Schema.toCore_bool, Optimize.bottomUp_bool]
      dsimp only
      rw [← Schema.toCore_bool]
      exact simplifyLocal_toCore (.bool b) trivial
    | obj o =>
      unfold Optimize.simplify
      rw [bottomUp.eq_def, Schema.toCore_obj_unfold, Optimize.bottomUp_obj_unfold]
      simp only [optMapSize_eq, listMapSize_eq]
      rw [Schema.toCore_obj_unfold] at hno
      simp only [Jsonschema.Schema.mayNeedAnnotations, Jsonschema.Schema.objMayNeedAnnotations,
        Schema.toCoreObj, Bool.or_eq_false_iff, Option.isSome_map] at hno
      rcases hno with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrB, hdrB⟩, huiB⟩, hupB⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, hIf⟩, hThen⟩, hElse⟩, hDep⟩, hPre⟩, hIt⟩, hCont⟩, hProp⟩, hPat⟩, hAdd⟩, hPn⟩
      have hr : o.ref = none := by cases h : o.ref <;> simp_all
      have hdr : o.dynamicRef = none := by cases h : o.dynamicRef <;> simp_all
      have hui : o.unevaluatedItems = none := by cases h : o.unevaluatedItems <;> simp_all
      have hup : o.unevaluatedProperties = none := by cases h : o.unevaluatedProperties <;> simp_all
      have hnotIn : ∀ inner, o.«not».map (bottomUp simplifyLocal) = some (.obj inner) →
          inner.ref = none ∧ inner.dynamicRef = none ∧
          inner.unevaluatedItems = none ∧ inner.unevaluatedProperties = none := by
        intro inner hmap
        cases hn : o.«not» with
        | none => rw [hn] at hmap; cases hmap
        | some sub =>
          rw [hn] at hmap hNot
          simp only [Option.map, Option.some.injEq] at hmap
          have hsubEq : (bottomUp simplifyLocal sub).toCore = Optimize.simplify sub.toCore :=
            ih sub (by have := Schema.sz_not hn; omega) hNot
          have hmn : (bottomUp simplifyLocal sub).toCore.mayNeedAnnotations = false := by
            rw [hsubEq]; exact Optimize.simplify_preserves_mayNeed sub.toCore hNot
          rw [hmap, Schema.toCore_obj_unfold] at hmn
          simp only [Jsonschema.Schema.mayNeedAnnotations, Jsonschema.Schema.objMayNeedAnnotations,
            Schema.toCoreObj, Bool.or_eq_false_iff, Option.isSome_map] at hmn
          rcases hmn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨irB, idrB⟩, iuiB⟩, iupB⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          exact ⟨by cases h : inner.ref <;> simp_all,
                 by cases h : inner.dynamicRef <;> simp_all,
                 by cases h : inner.unevaluatedItems <;> simp_all,
                 by cases h : inner.unevaluatedProperties <;> simp_all⟩
      have houter := simplifyLocal_toCore (.obj { o with
        allOf := o.allOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        anyOf := o.anyOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        oneOf := o.oneOf.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        «not» := o.«not».map (bottomUp simplifyLocal)
        «if» := o.«if».map (bottomUp simplifyLocal)
        «then» := o.«then».map (bottomUp simplifyLocal)
        «else» := o.«else».map (bottomUp simplifyLocal)
        dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        prefixItems := o.prefixItems.map (fun nel => nelMapSize nel fun sub _ => bottomUp simplifyLocal sub)
        items := o.items.map (bottomUp simplifyLocal)
        contains := o.contains.map (bottomUp simplifyLocal)
        properties := o.properties.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        patternProperties := o.patternProperties.map (List.map fun p => (p.1, bottomUp simplifyLocal p.2))
        additionalProperties := o.additionalProperties.map (bottomUp simplifyLocal)
        propertyNames := o.propertyNames.map (bottomUp simplifyLocal) }) ⟨hr, hdr, hui, hup, hnotIn⟩
      rw [houter]; congr 1
      rw [Schema.toCore_obj_unfold]; congr 1
      have hlistEq : ∀ (xs : List Schema),
          (∀ sub ∈ xs, sizeOf sub < sizeOf (Schema.obj o)) →
          (∀ sub ∈ xs, sub.toCore.mayNeedAnnotations = false) →
          (xs.map (bottomUp simplifyLocal)).map Schema.toCore =
            (xs.map Schema.toCore).map (Optimize.bottomUp Optimize.simplifyLocal) := by
        intro xs hsz hmn
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
          simp only [List.map_cons]
          congr 1
          · exact ih x (by have := hsz x List.mem_cons_self; omega) (hmn x List.mem_cons_self)
          · exact ihx (fun y hy => hsz y (List.mem_cons_of_mem _ hy))
                      (fun y hy => hmn y (List.mem_cons_of_mem _ hy))
      have hassocEq : ∀ {α : Type} (kf : α → String) (ps : List (α × Schema)),
          (∀ p ∈ ps, sizeOf p.2 < sizeOf (Schema.obj o)) →
          (∀ p ∈ ps, p.2.toCore.mayNeedAnnotations = false) →
          (ps.map fun p => (p.1, bottomUp simplifyLocal p.2)).map (fun p => (kf p.1, Schema.toCore p.2)) =
            (ps.map fun p => (kf p.1, Schema.toCore p.2)).map (fun p => (p.1, Optimize.bottomUp Optimize.simplifyLocal p.2)) := by
        intro α kf ps hsz hmn
        induction ps with
        | nil => rfl
        | cons p rest ihp =>
          simp only [List.map_cons]
          congr 1
          · congr 1
            exact ih p.2 (by have := hsz p List.mem_cons_self; omega) (hmn p List.mem_cons_self)
          · exact ihp (fun q hq => hsz q (List.mem_cons_of_mem _ hq))
                      (fun q hq => hmn q (List.mem_cons_of_mem _ hq))
      have hoptEq : ∀ (x : Option Schema),
          (∀ sub, x = some sub → sizeOf sub < sizeOf (Schema.obj o)) →
          (∀ sub, x = some sub → sub.toCore.mayNeedAnnotations = false) →
          (x.map (bottomUp simplifyLocal)).map Schema.toCore =
            (x.map Schema.toCore).map (Optimize.bottomUp Optimize.simplifyLocal) := by
        intro x hsz hmn
        cases x with
        | none => rfl
        | some sub =>
          simp only [Option.map]
          congr 1
          exact ih sub (by have := hsz sub rfl; omega) (hmn sub rfl)
      simp only [Schema.toCoreObj]
      congr 1
      · cases h : o.allOf with
        | none => rfl
        | some nel =>
          rw [h] at hAll; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_allOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hAll hm)
      · cases h : o.anyOf with
        | none => rfl
        | some nel =>
          rw [h] at hAny; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_anyOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hAny hm)
      · cases h : o.oneOf with
        | none => rfl
        | some nel =>
          rw [h] at hOne; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_oneOf h hm)
            (fun sub hm => listMayNeed_mem_of_map hOne hm)
      · exact hoptEq o.«not» (fun _ h => Schema.sz_not h) (fun _ h => by rw [h] at hNot; exact hNot)
      · exact hoptEq o.«if» (fun _ h => Schema.sz_if h) (fun _ h => by rw [h] at hIf; exact hIf)
      · exact hoptEq o.«then» (fun _ h => Schema.sz_then h) (fun _ h => by rw [h] at hThen; exact hThen)
      · exact hoptEq o.«else» (fun _ h => Schema.sz_else h) (fun _ h => by rw [h] at hElse; exact hElse)
      · cases h : o.dependentSchemas with
        | none => rfl
        | some ps =>
          rw [h] at hDep; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hDep
          congr 1
          exact hassocEq (fun x => x) ps (fun p hm => Schema.sz_dep h hm)
            (fun p hm => assocMayNeed_mem_of_map (k := fun x => x) hDep hm)
      · cases h : o.prefixItems with
        | none => rfl
        | some nel =>
          rw [h] at hPre; simp only [Option.map]
          congr 1; erw [nelMapSize_toList_eq]
          exact hlistEq nel.toList (fun sub hm => Schema.sz_prefix h hm)
            (fun sub hm => listMayNeed_mem_of_map hPre hm)
      · exact hoptEq o.items (fun _ h => Schema.sz_items h) (fun _ h => by rw [h] at hIt; exact hIt)
      · exact hoptEq o.contains (fun _ h => Schema.sz_contains h) (fun _ h => by rw [h] at hCont; exact hCont)
      · cases h : o.properties with
        | none => rfl
        | some ps =>
          rw [h] at hProp; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hProp
          congr 1
          exact hassocEq (fun x => x) ps (fun p hm => Schema.sz_props h hm)
            (fun p hm => assocMayNeed_mem_of_map (k := fun x => x) hProp hm)
      · cases h : o.patternProperties with
        | none => rfl
        | some ps =>
          rw [h] at hPat; simp only [Option.map]
          simp only [Jsonschema.Schema.optAssocMayNeed, Option.map] at hPat
          congr 1
          exact hassocEq (·.source) ps (fun p hm => Schema.sz_patProps h hm) (fun p hm => assocMayNeed_mem_of_map hPat hm)
      · exact hoptEq o.additionalProperties (fun _ h => Schema.sz_addProps h) (fun _ h => by rw [h] at hAdd; exact hAdd)
      · exact hoptEq o.propertyNames (fun _ h => Schema.sz_propNames h) (fun _ h => by rw [h] at hPn; exact hPn)

/-- **Exact Simulation Theorem**: `V1.simplify` agrees bit-for-bit with `Optimize.simplify` on `toCore`. -/
theorem simplify_toCore (s : Schema) (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true)
    (hstd : rootSchemaIsStandard s.toCore = true) :
    (simplify s).toCore = Optimize.simplify s.toCore := by
  unfold simplify
  simp only [hno, hns, hstd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact toCore_simplify_aux (sizeOf s) s (Nat.le_refl _) hno

end Jsonschema.V1
