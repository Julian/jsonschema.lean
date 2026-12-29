module

public import Jsonschema.Eval.Reference

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval

/-!
# Verified Annotation Elision & Short-Circuiting Fast Evaluator

Per JSON Schema Core §10.3.1.3 and §11, collecting annotations and exhaustively evaluating all
branches of `anyOf`/`contains` is ONLY required when annotations are requested OR when
`unevaluatedItems` / `unevaluatedProperties` is reachable.

This module implements `evalFastNoAnnot`:
- **Zero `Annotation` allocations**
- **Zero `ValidationError` / `String` allocations**
- **Zero `EvalCtx` / `JsonPointer` / URI tracking**
- **Short-circuiting** `allOf`, `anyOf`, `oneOf` (stops as soon as 2 branches succeed),
  `contains` (stops as soon as `minContains` is reached when `maxContains` is absent),
  `properties`, `items`, `prefixItems`, `additionalProperties`, `propertyNames`, `dependentSchemas`
- **O(1) type-tag dispatch** (`evalValidationFast`) skipping inapplicable keywords based on `Value` constructor

And proves **`evalFastNoAnnot_iff_validates`**: whenever `s.mayNeedAnnotations = false`,
`evalFastNoAnnot` returns the EXACT same validity boolean as the full normative JSON Schema
specification `Spec.Validates`!
-/

/-! ### 1. O(1) Type-Tag Partitioned Validation (Proved Equal to `evalValidationB`) -/

/--
Type-tag dispatched validation check: inspects `v`'s constructor once and evaluates ONLY
the universal keywords (`type`, `enum`, `const`) plus the keywords applicable to `v`'s type.
-/
def evalValidationFast (vocabs : Vocabularies) (o : SchemaObj) (v : Value) : Bool :=
  if !vocabs.validation then true
  else
    let univOk :=
      optBool o.«type» (checkTypeB · v) &&
      optBool o.«enum» (checkEnumB · v) &&
      optBool o.«const» (checkConstB · v)
    if !univOk then false
    else match v with
      | .null | .bool _ => true
      | .num n =>
        optBool o.multipleOf (fun d => n.isMultipleOfB d) &&
        optBool o.maximum (fun m => n.bleFast m) &&
        optBool o.exclusiveMaximum (fun m => n.bltFast m) &&
        optBool o.minimum (fun m => m.bleFast n) &&
        optBool o.exclusiveMinimum (fun m => m.bltFast n)
      | .str s =>
        optBool o.maxLength (fun k => decide (s.length ≤ k)) &&
        optBool o.minLength (fun k => decide (k ≤ s.length)) &&
        optBool o.pattern (fun p => Regex.test p s)
      | .arr xs =>
        optBool o.maxItems (fun k => decide (xs.length ≤ k)) &&
        optBool o.minItems (fun k => decide (k ≤ xs.length)) &&
        optBool o.uniqueItems (fun u => if u then Value.allUnique xs else true)
      | .obj fs =>
        optBool o.maxProperties (fun k => decide (fs.length ≤ k)) &&
        optBool o.minProperties (fun k => decide (k ≤ fs.length)) &&
        optBool o.required (fun req => req.all fun k => (Value.lookupField fs k).isSome) &&
        optBool o.dependentRequired (fun deps => deps.all fun (k, reqs) =>
          if (Value.lookupField fs k).isSome then
            reqs.all fun r => (Value.lookupField fs r).isSome
          else true)

private theorem optBool_const_true {α : Type} (o : Option α) :
    optBool o (fun _ => true) = true := by
  cases o <;> rfl

/-- **Type-Tag Dispatch Equivalence Theorem**: `evalValidationFast` equals `evalValidationB`. -/
theorem evalValidationFast_eq (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalValidationFast vocabs o v = evalValidationB vocabs o v := by
  unfold evalValidationFast evalValidationB
  cases vocabs.validation
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hu : (optBool o.«type» (checkTypeB · v) &&
        optBool o.«enum» (checkEnumB · v) &&
        optBool o.«const» (checkConstB · v))
    · simp only [Bool.not_false, ↓reduceIte, Bool.and_assoc] at hu ⊢
      simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases v <;>
        simp [checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB, checkMinimumB,
          checkExclusiveMinimumB, checkMaxLengthB, checkMinLengthB, checkPatternB,
          checkMaxItemsB, checkMinItemsB, checkUniqueItemsB, checkMaxPropertiesB,
          checkMinPropertiesB, checkRequiredB, checkDependentRequiredB,
          optBool_const_true, Bool.and_assoc]

/-! ### 2. Short-Circuiting Boolean Combinators & Equivalence Proofs -/

/-- Short-circuiting `oneOf` helper: stops immediately once 2 matching branches are found. -/
def oneOfFast {α : Type} (f : α → Bool) (xs : List α) : Bool :=
  let rec go (seen : Nat) : List α → Bool
    | [] => seen == 1
    | x :: rest =>
      if f x then
        if seen ≥ 1 then false
        else go 1 rest
      else
        go seen rest
  go 0 xs

/-- Short-circuiting `contains` helper: stops early when `maxContains = none` and `minC` is met,
or when `maxContains = some maxC` and count exceeds `maxC`! -/
def containsFast {α : Type} (f : α → Bool) (minC : Nat) (maxC? : Option Nat) (xs : List α) : Bool :=
  let rec go (cnt : Nat) : List α → Bool
    | [] =>
      cnt ≥ minC && match maxC? with | none => true | some maxC => cnt ≤ maxC
    | x :: rest =>
      let cnt' := if f x then cnt + 1 else cnt
      match maxC? with
      | none =>
        if cnt' ≥ minC then true
        else go cnt' rest
      | some maxC =>
        if cnt' > maxC then false
        else go cnt' rest
  go 0 xs

private theorem oneOfFast_go_eq {α : Type} (f : α → Bool) (xs : List α) (seen : Nat) :
    oneOfFast.go f seen xs = (seen + (xs.countP f) == 1) := by
  induction xs generalizing seen with
  | nil => simp [oneOfFast.go]
  | cons x rest ih =>
    simp only [oneOfFast.go, List.countP_cons]
    cases hx : f x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih seen]
    | true =>
      simp only [↓reduceIte]
      by_cases hs : seen ≥ 1
      · simp only [hs, ↓reduceIte]
        have hgt : seen + (rest.countP f + 1) ≠ 1 := by omega
        exact (beq_false_of_ne hgt).symm
      · simp only [hs, ↓reduceIte]
        have h0 : seen = 0 := by omega
        subst h0
        rw [ih 1]
        congr 1; omega

theorem oneOfFast_eq {α : Type} (f : α → Bool) (xs : List α) :
    oneOfFast f xs = (xs.countP f == 1) := by
  unfold oneOfFast
  rw [oneOfFast_go_eq]
  simp

private theorem containsFast_go_eq {α : Type} (f : α → Bool) (minC : Nat) (maxC? : Option Nat)
    (xs : List α) (cnt : Nat) :
    containsFast.go f minC maxC? cnt xs =
      (decide (cnt + xs.countP f ≥ minC) &&
        match maxC? with | none => true | some maxC => decide (cnt + xs.countP f ≤ maxC)) := by
  induction xs generalizing cnt with
  | nil =>
    cases maxC? <;> simp [containsFast.go] <;> rfl
  | cons x rest ih =>
    simp only [containsFast.go, List.countP_cons]
    cases maxC? with
    | none =>
      cases hx : f x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
        by_cases hge : cnt ≥ minC
        · simp only [hge, ↓reduceIte]
          have hge2 : cnt + rest.countP f ≥ minC := by omega
          simp [hge2]
        · simp only [hge, ↓reduceIte]
          simpa using ih cnt
      | true =>
        simp only [↓reduceIte, Bool.and_true]
        by_cases hge : cnt + 1 ≥ minC
        · simp only [hge, ↓reduceIte]
          have hge2 : cnt + (rest.countP f + 1) ≥ minC := by omega
          simp [hge2]
        · simp only [hge, ↓reduceIte]
          rw [ih (cnt + 1)]
          simp only [Bool.and_true]
          have h1 : cnt + 1 + rest.countP f = cnt + (rest.countP f + 1) := by omega
          rw [h1]
    | some maxC =>
      cases hx : f x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : cnt > maxC
        · simp only [hgt, ↓reduceIte]
          have hnot : ¬(cnt + rest.countP f ≤ maxC) := by omega
          simp [hnot]
        · simp only [hgt, ↓reduceIte]
          exact ih cnt
      | true =>
        simp only [↓reduceIte]
        by_cases hgt : cnt + 1 > maxC
        · simp only [hgt, ↓reduceIte]
          have hnot : ¬(cnt + (rest.countP f + 1) ≤ maxC) := by omega
          simp [hnot]
        · simp only [hgt, ↓reduceIte]
          rw [ih (cnt + 1)]
          have h1 : cnt + 1 + rest.countP f = cnt + (rest.countP f + 1) := by omega
          rw [h1]

theorem containsFast_eq {α : Type} (f : α → Bool) (minC : Nat) (maxC? : Option Nat) (xs : List α) :
    containsFast f minC maxC? xs =
      (decide (xs.countP f ≥ minC) &&
        match maxC? with | none => true | some maxC => decide (xs.countP f ≤ maxC)) := by
  unfold containsFast
  rw [containsFast_go_eq]
  simp

/-! ### 3. Projection Lemmas for `Schema.obj` Size & No-Vocab-Switch -/

theorem obj_size_allOf_lt {o : SchemaObj} {subs : List Schema} {sub : Schema}
    (heq : o.allOf = some subs) (hmem : sub ∈ subs) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_listSize hmem; simp [Schema.size, Schema.objSize, Schema.optListSize]; omega

theorem obj_size_anyOf_lt {o : SchemaObj} {subs : List Schema} {sub : Schema}
    (heq : o.anyOf = some subs) (hmem : sub ∈ subs) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_listSize hmem; simp [Schema.size, Schema.objSize, Schema.optListSize]; omega

theorem obj_size_oneOf_lt {o : SchemaObj} {subs : List Schema} {sub : Schema}
    (heq : o.oneOf = some subs) (hmem : sub ∈ subs) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_listSize hmem; simp [Schema.size, Schema.objSize, Schema.optListSize]; omega

theorem obj_size_not_lt {o : SchemaObj} {sub : Schema}
    (heq : o.«not» = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_if_lt {o : SchemaObj} {sub : Schema}
    (heq : o.«if» = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_then_lt {o : SchemaObj} {sub : Schema}
    (heq : o.«then» = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_else_lt {o : SchemaObj} {sub : Schema}
    (heq : o.«else» = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_dep_lt {o : SchemaObj} {ps : List (String × Schema)} {k : String} {sub : Schema}
    (heq : o.dependentSchemas = some ps) (hmem : (k, sub) ∈ ps) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_assocSize hmem; simp [Schema.size, Schema.objSize, Schema.optAssocSize]; omega

theorem obj_size_prefix_lt {o : SchemaObj} {ps : List Schema} {sub : Schema}
    (heq : o.prefixItems = some ps) (hmem : sub ∈ ps) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_listSize hmem; simp [Schema.size, Schema.objSize, Schema.optListSize]; omega

theorem obj_size_items_lt {o : SchemaObj} {sub : Schema}
    (heq : o.items = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_contains_lt {o : SchemaObj} {sub : Schema}
    (heq : o.contains = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_props_lt {o : SchemaObj} {ps : List (String × Schema)} {k : String} {sub : Schema}
    (heq : o.properties = some ps) (hmem : (k, sub) ∈ ps) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_assocSize hmem; simp [Schema.size, Schema.objSize, Schema.optAssocSize]; omega

theorem obj_size_patProps_lt {o : SchemaObj} {ps : List (String × Schema)} {k : String} {sub : Schema}
    (heq : o.patternProperties = some ps) (hmem : (k, sub) ∈ ps) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq
  have := Schema.size_le_assocSize hmem; simp [Schema.size, Schema.objSize, Schema.optAssocSize]; omega

theorem obj_size_addProps_lt {o : SchemaObj} {sub : Schema}
    (heq : o.additionalProperties = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_propNames_lt {o : SchemaObj} {sub : Schema}
    (heq : o.propertyNames = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

/-! ### 4. Proof-Carrying Short-Circuiting List Combinators & `evalFastNoAnnot` -/

def listAllH {α : Type} : (xs : List α) → (∀ x ∈ xs, Bool) → Bool
  | [], _ => true
  | x :: rest, p => p x List.mem_cons_self && listAllH rest (fun y hy => p y (List.mem_cons_of_mem _ hy))

theorem listAllH_eq {α : Type} (xs : List α) (p : α → Bool) :
    listAllH xs (fun x _ => p x) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listAllH, ih]

def listAnyH {α : Type} : (xs : List α) → (∀ x ∈ xs, Bool) → Bool
  | [], _ => false
  | x :: rest, p => p x List.mem_cons_self || listAnyH rest (fun y hy => p y (List.mem_cons_of_mem _ hy))

theorem listAnyH_eq {α : Type} (xs : List α) (p : α → Bool) :
    listAnyH xs (fun x _ => p x) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listAnyH, ih]

def oneOfFastH {α : Type} (seen : Nat) : (xs : List α) → (∀ x ∈ xs, Bool) → Bool
  | [], _ => seen == 1
  | x :: rest, p =>
    if p x List.mem_cons_self then
      if seen ≥ 1 then false
      else oneOfFastH 1 rest (fun y hy => p y (List.mem_cons_of_mem _ hy))
    else oneOfFastH seen rest (fun y hy => p y (List.mem_cons_of_mem _ hy))

theorem oneOfFastH_eq {α : Type} (seen : Nat) (xs : List α) (p : α → Bool) :
    oneOfFastH seen xs (fun x _ => p x) = (seen + xs.countP p == 1) := by
  induction xs generalizing seen with
  | nil => simp [oneOfFastH]
  | cons x rest ih =>
    simp only [oneOfFastH, List.countP_cons]
    cases hp : p x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih seen
    | true =>
      simp only [↓reduceIte]
      by_cases hge : seen ≥ 1
      · simp only [hge, ↓reduceIte]
        exact (beq_false_of_ne (by omega)).symm
      · simp only [hge, ↓reduceIte]
        have h0 : seen = 0 := by omega
        subst h0
        rw [ih 1]
        congr 1; omega

def prefixItemsFast (evalSub : Schema → Value → Bool) :
    List Schema → List Value → Bool
  | [], _ => true
  | _, [] => true
  | s :: ss, x :: xs => evalSub s x && prefixItemsFast evalSub ss xs

def prefixItemsFastH {α : Type} : (ps : List α) → (∀ p ∈ ps, Value → Bool) → List Value → Bool
  | [], _, _ => true
  | _, _, [] => true
  | p :: ps, f, x :: xs =>
    f p List.mem_cons_self x && prefixItemsFastH ps (fun q hq => f q (List.mem_cons_of_mem _ hq)) xs

theorem prefixItemsFastH_eq (ps : List Schema) (f : Schema → Value → Bool) (xs : List Value) :
    prefixItemsFastH ps (fun p _ => f p) xs = prefixItemsFast f ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    cases xs with
    | nil => rfl
    | cons x rxs => simp [prefixItemsFastH, prefixItemsFast, ih]

def optBindH {α : Type} : (x : Option α) → (∀ a, x = some a → Bool) → Bool
  | none, _ => true
  | some a, f => f a rfl

theorem optBindH_eq {α : Type} (x : Option α) (f : α → Bool) :
    optBindH x (fun a _ => f a) = optBool x f := by
  cases x <;> rfl

/--
Decidable check that no subschema in `s` (including `s` itself) has both `$id` and `$schema`,
which is the only way `EvalCtx.enterSubschema` can change active vocabularies.
-/
def noVocabSwitch : Schema → Bool
  | .bool _ => true
  | .obj o =>
    !(o.id.isSome && o.schemaUri.isSome) &&
    optBindH o.allOf (fun ss h => listAllH ss fun sub hm => have := obj_size_allOf_lt h hm; noVocabSwitch sub) &&
    optBindH o.anyOf (fun ss h => listAllH ss fun sub hm => have := obj_size_anyOf_lt h hm; noVocabSwitch sub) &&
    optBindH o.oneOf (fun ss h => listAllH ss fun sub hm => have := obj_size_oneOf_lt h hm; noVocabSwitch sub) &&
    optBindH o.«not» (fun sub h => have := obj_size_not_lt h; noVocabSwitch sub) &&
    optBindH o.«if» (fun sub h => have := obj_size_if_lt h; noVocabSwitch sub) &&
    optBindH o.«then» (fun sub h => have := obj_size_then_lt h; noVocabSwitch sub) &&
    optBindH o.«else» (fun sub h => have := obj_size_else_lt h; noVocabSwitch sub) &&
    optBindH o.dependentSchemas (fun ps h => listAllH ps fun p hm => have := obj_size_dep_lt h hm; noVocabSwitch p.2) &&
    optBindH o.prefixItems (fun ss h => listAllH ss fun sub hm => have := obj_size_prefix_lt h hm; noVocabSwitch sub) &&
    optBindH o.items (fun sub h => have := obj_size_items_lt h; noVocabSwitch sub) &&
    optBindH o.contains (fun sub h => have := obj_size_contains_lt h; noVocabSwitch sub) &&
    optBindH o.properties (fun ps h => listAllH ps fun p hm => have := obj_size_props_lt h hm; noVocabSwitch p.2) &&
    optBindH o.patternProperties (fun ps h => listAllH ps fun p hm => have := obj_size_patProps_lt h hm; noVocabSwitch p.2) &&
    optBindH o.additionalProperties (fun sub h => have := obj_size_addProps_lt h; noVocabSwitch sub) &&
    optBindH o.propertyNames (fun sub h => have := obj_size_propNames_lt h; noVocabSwitch sub)
termination_by s => s.size

/--
Decidable check that no **proper** subschema of `s` has both `$id` and `$schema`.
Unlike `noVocabSwitch`, this permits the root schema itself to have both `$id` and `$schema`
(standard in almost all real-world JSON Schemas and the official test suite).
-/
def noSubVocabSwitch : Schema → Bool
  | .bool _ => true
  | .obj o =>
    optBool o.allOf (fun ss => ss.all noVocabSwitch) &&
    optBool o.anyOf (fun ss => ss.all noVocabSwitch) &&
    optBool o.oneOf (fun ss => ss.all noVocabSwitch) &&
    optBool o.«not» noVocabSwitch &&
    optBool o.«if» noVocabSwitch &&
    optBool o.«then» noVocabSwitch &&
    optBool o.«else» noVocabSwitch &&
    optBool o.dependentSchemas (fun ps => ps.all fun p => noVocabSwitch p.2) &&
    optBool o.prefixItems (fun ss => ss.all noVocabSwitch) &&
    optBool o.items noVocabSwitch &&
    optBool o.contains noVocabSwitch &&
    optBool o.properties (fun ps => ps.all fun p => noVocabSwitch p.2) &&
    optBool o.patternProperties (fun ps => ps.all fun p => noVocabSwitch p.2) &&
    optBool o.additionalProperties noVocabSwitch &&
    optBool o.propertyNames noVocabSwitch

theorem noVocabSwitch_bool (b : Bool) : noVocabSwitch (.bool b) = true := by
  rw [noVocabSwitch.eq_def]

theorem noVocabSwitch_obj_unfold (o : SchemaObj) :
    noVocabSwitch (.obj o) =
      (!(o.id.isSome && o.schemaUri.isSome) && noSubVocabSwitch (.obj o)) := by
  rw [noVocabSwitch]
  unfold noSubVocabSwitch
  simp only [optBindH_eq, listAllH_eq, Bool.and_assoc]

theorem noVocabSwitch_imp_noSub (s : Schema) (h : noVocabSwitch s = true) :
    noSubVocabSwitch s = true := by
  cases s with
  | bool _ => rfl
  | obj o =>
    rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at h
    exact h.2

theorem enterSubschema_spec_eq_of_noVocabSwitch (reg : Registry) (ctx : EvalCtx)
    (kws : List String) (sub : Schema) (h : noVocabSwitch sub = true) :
    (ctx.enterSubschema reg kws sub).spec = ctx.spec := by
  cases sub with
  | bool _ => rfl
  | obj o =>
    rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at h
    have hns := h.1
    unfold EvalCtx.enterSubschema
    cases hid : o.id with
    | none => simp [hid]
    | some idStr =>
      simp only [hid, Option.isSome_some, Bool.true_and, Bool.not_eq_true'] at hns
      cases hsu : o.schemaUri with
      | none =>
        by_cases hemp : (!(Url.RFC3986.stripFragment idStr).isEmpty) = true <;> simp [hid, hsu, hemp, Registry.resolveSpecification]
      | some _ => simp [hsu] at hns

/--
Zero-annotation, short-circuiting, type-dispatched boolean evaluator for schemas
with `s.mayNeedAnnotations = false` (no `$ref`, `$dynamicRef`, or `unevaluated*`).
-/
def evalFastNoAnnot (vocabs : Vocabularies) : Schema → Value → Bool
  | .bool b, _ => b
  | .obj o, v =>
    if !evalValidationFast vocabs o v then false
    else if !vocabs.applicator then true
    else
      let okAll := optBindH o.allOf fun subs h =>
        listAllH subs fun sub hm => have := obj_size_allOf_lt h hm; evalFastNoAnnot vocabs sub v
      if !okAll then false else
      let okAny := optBindH o.anyOf fun subs h =>
        listAnyH subs fun sub hm => have := obj_size_anyOf_lt h hm; evalFastNoAnnot vocabs sub v
      if !okAny then false else
      let okOne := optBindH o.oneOf fun subs h =>
        oneOfFastH 0 subs fun sub hm => have := obj_size_oneOf_lt h hm; evalFastNoAnnot vocabs sub v
      if !okOne then false else
      let okNot := optBindH o.«not» fun sub h =>
        have := obj_size_not_lt h; !(evalFastNoAnnot vocabs sub v)
      if !okNot then false else
      let okIte := optBindH o.«if» fun ifS h =>
        have := obj_size_if_lt h
        if evalFastNoAnnot vocabs ifS v then
          optBindH o.«then» fun s ht => have := obj_size_then_lt ht; evalFastNoAnnot vocabs s v
        else
          optBindH o.«else» fun s he => have := obj_size_else_lt he; evalFastNoAnnot vocabs s v
      if !okIte then false else
      match v with
      | .arr xs =>
        let okPre := optBindH o.prefixItems fun ps h =>
          prefixItemsFastH ps (fun sub hm => have := obj_size_prefix_lt h hm; evalFastNoAnnot vocabs sub) xs
        if !okPre then false else
        let okIt := optBindH o.items fun itemsS h =>
          have := obj_size_items_lt h
          let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
          (xs.drop startIdx).all fun item => evalFastNoAnnot vocabs itemsS item
        if !okIt then false else
        optBindH o.contains fun contS h =>
          have := obj_size_contains_lt h
          containsFast (fun item => evalFastNoAnnot vocabs contS item)
            (if vocabs.validation then o.minContains.getD 1 else 1)
            (if vocabs.validation then o.maxContains else none) xs
      | .obj fs =>
        let okDep := optBindH o.dependentSchemas fun deps h =>
          listAllH deps fun p hm =>
            have := obj_size_dep_lt h hm
            if (Value.lookupField fs p.1).isSome then evalFastNoAnnot vocabs p.2 (.obj fs) else true
        if !okDep then false else
        let okProp := optBindH o.properties fun props h =>
          listAllH props fun p hm =>
            have := obj_size_props_lt h hm
            match Value.lookupField fs p.1 with
            | none => true | some val => evalFastNoAnnot vocabs p.2 val
        if !okProp then false else
        let okPat := optBindH o.patternProperties fun patProps h =>
          listAllH patProps fun p hm =>
            have := obj_size_patProps_lt h hm
            fs.all fun (k, val) => if Regex.test p.1 k then evalFastNoAnnot vocabs p.2 val else true
        if !okPat then false else
        let okAdd := optBindH o.additionalProperties fun addS h =>
          have := obj_size_addProps_lt h
          let propList := o.properties.getD []
          let patList := o.patternProperties.getD []
          let isCovered (k : String) : Bool :=
            propList.any (fun (pk, _) => pk == k) || patList.any (fun (pat, _) => Regex.test pat k)
          fs.all fun (k, val) => if isCovered k then true else evalFastNoAnnot vocabs addS val
        if !okAdd then false else
        optBindH o.propertyNames fun pnS h =>
          have := obj_size_propNames_lt h
          fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k)
      | .null | .bool _ | .num _ | .str _ => true
termination_by s _ => s.size

/-! ### 4. Master Annotation Elision Equivalence Proof -/

private theorem listMayNeed_mem {s : Schema} {ss : List Schema}
    (h : Schema.listMayNeed ss = false) (hmem : s ∈ ss) : s.mayNeedAnnotations = false := by
  induction ss with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [Schema.listMayNeed, Bool.or_eq_false_iff] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

private theorem assocMayNeed_mem {k : String} {s : Schema} {ps : List (String × Schema)}
    (h : Schema.assocMayNeed ps = false) (hmem : (k, s) ∈ ps) : s.mayNeedAnnotations = false := by
  induction ps with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    simp only [Schema.assocMayNeed, Bool.or_eq_false_iff] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

-- Helper fold lemmas linking `foldStep` / `foldStepIdx` to boolean predicates

theorem foldStepIdx_allOf_eq {α : Type} {f : Nat → α → StepResult EvalOutcome}
    {g : α → Bool} {xs : List α} {idx : Nat}
    (hfg : ∀ i, ∀ x ∈ xs, ∃ out, f i x = .ok out ∧ out.valid = g x) :
    ∀ (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ an' er',
        foldStepIdx (fun (ok, an, er) i x =>
          (f i x).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)) idx (ok0, an0, er0) xs =
          .ok (ok0 && xs.all g, an', er') := by
  induction xs generalizing idx with
  | nil => intro ok0 an0 er0; exact ⟨an0, er0, by simp [foldStepIdx]⟩
  | cons x rest ih =>
    intro ok0 an0 er0
    rcases hfg idx x List.mem_cons_self with ⟨out, hout, hval⟩
    have hrest := ih (idx := idx + 1) (fun i y hy => hfg i y (List.mem_cons_of_mem _ hy))
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind, List.all_cons]
    cases hv : out.valid with
    | true =>
      have hg : g x = true := by rw [← hval, hv]
      simp only [hg, ↓reduceIte, Bool.true_and]
      exact hrest ok0 (an0 ++ out.annotations) er0
    | false =>
      have hg : g x = false := by rw [← hval, hv]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
      rcases hrest false an0 (er0 ++ out.errors) with ⟨an', er', hres⟩
      simp only [Bool.false_and] at hres
      exact ⟨an', er', hres⟩

theorem foldStepIdx_anyOf_eq {α : Type} {f : Nat → α → StepResult EvalOutcome}
    {g : α → Bool} {xs : List α} {idx : Nat}
    (hfg : ∀ i, ∀ x ∈ xs, ∃ out, f i x = .ok out ∧ out.valid = g x) :
    ∀ (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ an' er',
        foldStepIdx (fun (ok, an, er) i x =>
          (f i x).map fun res =>
            if res.valid then (true, an ++ res.annotations, er)
            else (ok, an, er ++ res.errors)) idx (ok0, an0, er0) xs =
          .ok (ok0 || xs.any g, an', er') := by
  induction xs generalizing idx with
  | nil => intro ok0 an0 er0; exact ⟨an0, er0, by simp [foldStepIdx]⟩
  | cons x rest ih =>
    intro ok0 an0 er0
    rcases hfg idx x List.mem_cons_self with ⟨out, hout, hval⟩
    have hrest := ih (idx := idx + 1) (fun i y hy => hfg i y (List.mem_cons_of_mem _ hy))
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind, List.any_cons]
    cases hv : out.valid with
    | true =>
      have hg : g x = true := by rw [← hval, hv]
      simp only [hg, ↓reduceIte, Bool.true_or, Bool.or_true]
      rcases hrest true (an0 ++ out.annotations) er0 with ⟨an', er', hres⟩
      simp only [Bool.true_or] at hres
      exact ⟨an', er', hres⟩
    | false =>
      have hg : g x = false := by rw [← hval, hv]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact hrest ok0 an0 (er0 ++ out.errors)

theorem foldStepIdx_oneOf_eq {α : Type} {f : Nat → α → StepResult EvalOutcome}
    {g : α → Bool} {xs : List α} {idx : Nat}
    (hfg : ∀ i, ∀ x ∈ xs, ∃ out, f i x = .ok out ∧ out.valid = g x) :
    ∀ (cnt0 : Nat) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ an' er',
        foldStepIdx (fun (cnt, an, er) i x =>
          (f i x).map fun res =>
            if res.valid then (cnt + 1, an ++ res.annotations, er)
            else (cnt, an, er ++ res.errors)) idx (cnt0, an0, er0) xs =
          .ok (cnt0 + xs.countP g, an', er') := by
  induction xs generalizing idx with
  | nil => intro cnt0 an0 er0; exact ⟨an0, er0, by simp [foldStepIdx]⟩
  | cons x rest ih =>
    intro cnt0 an0 er0
    rcases hfg idx x List.mem_cons_self with ⟨out, hout, hval⟩
    have hrest := ih (idx := idx + 1) (fun i y hy => hfg i y (List.mem_cons_of_mem _ hy))
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind, List.countP_cons]
    cases hv : out.valid with
    | true =>
      have hg : g x = true := by rw [← hval, hv]
      simp only [hg, ↓reduceIte]
      rcases hrest (cnt0 + 1) (an0 ++ out.annotations) er0 with ⟨an', er', hres⟩
      refine ⟨an', er', ?_⟩
      have heq : cnt0 + 1 + rest.countP g = cnt0 + (rest.countP g + 1) := by omega
      rwa [heq] at hres
    | false =>
      have hg : g x = false := by rw [← hval, hv]
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      exact hrest cnt0 an0 (er0 ++ out.errors)

theorem foldStepIdx_contains_eq {α : Type} {f : Nat → α → StepResult EvalOutcome}
    {g : α → Bool} {xs : List α} {idx : Nat}
    (hfg : ∀ i, ∀ x ∈ xs, ∃ out, f i x = .ok out ∧ out.valid = g x) :
    ∀ (idxs0 : List Nat) (an0 : List Annotation),
      ∃ idxs' an',
        foldStepIdx (fun (idxs, an) i x =>
          (f i x).map fun res =>
            if res.valid then (idxs ++ [i], an ++ res.annotations)
            else (idxs, an)) idx (idxs0, an0) xs = .ok (idxs', an') ∧
        idxs'.length = idxs0.length + xs.countP g := by
  induction xs generalizing idx with
  | nil => intro idxs0 an0; exact ⟨idxs0, an0, by simp [foldStepIdx], by simp⟩
  | cons x rest ih =>
    intro idxs0 an0
    rcases hfg idx x List.mem_cons_self with ⟨out, hout, hval⟩
    have hrest := ih (idx := idx + 1) (fun i y hy => hfg i y (List.mem_cons_of_mem _ hy))
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind, List.countP_cons]
    cases hv : out.valid with
    | true =>
      have hg : g x = true := by rw [← hval, hv]
      simp only [hg, ↓reduceIte]
      rcases hrest (idxs0 ++ [idx]) (an0 ++ out.annotations) with ⟨idxs', an', hres, hlen⟩
      refine ⟨idxs', an', hres, ?_⟩
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    | false =>
      have hg : g x = false := by rw [← hval, hv]
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      exact hrest idxs0 an0

theorem foldStep_all_cond_eq {α : Type} {cond : String → Bool}
    {f : String → α → StepResult EvalOutcome} {g : String → α → Bool} {xs : List (String × α)}
    (hfg : ∀ k s, (k, s) ∈ xs → cond k = true → ∃ out, f k s = .ok out ∧ out.valid = g k s) :
    ∀ (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ an' er',
        foldStep (fun (ok, an, er) (k, s) =>
          if cond k then
            (f k s).map fun res =>
              if res.valid then (ok, an ++ res.annotations, er)
              else (false, an, er ++ res.errors)
          else .ok (ok, an, er)) (ok0, an0, er0) xs =
          .ok (ok0 && xs.all (fun (k, s) => if cond k then g k s else true), an', er') := by
  induction xs with
  | nil => intro ok0 an0 er0; exact ⟨an0, er0, by simp [foldStep]⟩
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    intro ok0 an0 er0
    have hrest := ih (fun k' s' hy => hfg k' s' (List.mem_cons_of_mem _ hy))
    simp only [foldStep, List.all_cons]
    cases hc : cond k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StepResult.bind, Bool.true_and]
      exact hrest ok0 an0 er0
    | true =>
      simp only [↓reduceIte]
      rcases hfg k s List.mem_cons_self hc with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g k s = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        exact hrest ok0 (an0 ++ out.annotations) er0
      | false =>
        have hg : g k s = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases hrest false an0 (er0 ++ out.errors) with ⟨an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨an', er', hres⟩

theorem foldStep_keys_opt_eq {α β : Type} {getOpt : String → Option β}
    {f : String → α → β → StepResult EvalOutcome} {g : String → α → β → Bool} {xs : List (String × α)}
    (hfg : ∀ k s, (k, s) ∈ xs → ∀ b, getOpt k = some b → ∃ out, f k s b = .ok out ∧ out.valid = g k s b) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ ks' an' er',
        foldStep (fun (ok, ks, an, er) (k, s) =>
          match getOpt k with
          | none => .ok (ok, ks, an, er)
          | some b =>
            (f k s b).map fun res =>
              if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
              else (false, ks ++ [k], an, er ++ res.errors)) (ok0, ks0, an0, er0) xs =
          .ok (ok0 && xs.all (fun (k, s) => match getOpt k with | none => true | some b => g k s b),
               ks', an', er') := by
  induction xs with
  | nil => intro ok0 ks0 an0 er0; exact ⟨ks0, an0, er0, by simp [foldStep]⟩
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    intro ok0 ks0 an0 er0
    have hrest := ih (fun k' s' hy => hfg k' s' (List.mem_cons_of_mem _ hy))
    simp only [foldStep, List.all_cons]
    cases hopt : getOpt k with
    | none =>
      simp only [StepResult.bind, Bool.true_and]
      exact hrest ok0 ks0 an0 er0
    | some b =>
      rcases hfg k s List.mem_cons_self b hopt with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g k s b = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        exact hrest ok0 (ks0 ++ [k]) (an0 ++ out.annotations) er0
      | false =>
        have hg : g k s b = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases hrest false (ks0 ++ [k]) an0 (er0 ++ out.errors) with ⟨ks', an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨ks', an', er', hres⟩

theorem foldStep_eq_of_eq {α β : Type} {f1 f2 : β → α → StepResult β}
    {init : β} {xs : List α} {r : StepResult β}
    (h12 : ∀ b a, f1 b a = f2 b a) (hr : foldStep f2 init xs = r) : foldStep f1 init xs = r := by
  have : f1 = f2 := funext fun b => funext fun a => h12 b a
  rw [this, hr]

theorem foldStep_patProps_inner_eq {pat : String}
    {f : String × Value → StepResult EvalOutcome} {g : String × Value → Bool}
    {fs : List (String × Value)}
    (hfg : ∀ kv ∈ fs, Regex.test pat kv.1 = true → ∃ out, f kv = .ok out ∧ out.valid = g kv) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ ks' an' er',
        foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
          if Regex.test pat k then
            (f (k, val)).map fun res =>
              let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
              if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
              else (false, ks2, an1, er1 ++ res.errors)
          else .ok (ok1, ks1, an1, er1)) (ok0, ks0, an0, er0) fs =
          .ok (ok0 && fs.all (fun (k, val) => if Regex.test pat k then g (k, val) else true),
               ks', an', er') := by
  induction fs with
  | nil => intro ok0 ks0 an0 er0; exact ⟨ks0, an0, er0, by simp [foldStep]⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    intro ok0 ks0 an0 er0
    have hrest := ih (fun kv' hkv' => hfg kv' (List.mem_cons_of_mem _ hkv'))
    simp only [foldStep, List.all_cons]
    cases hc : Regex.test pat k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StepResult.bind, Bool.true_and]
      exact hrest ok0 ks0 an0 er0
    | true =>
      simp only [↓reduceIte]
      rcases hfg (k, val) List.mem_cons_self hc with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g (k, val) = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        exact hrest ok0 (if ks0.contains k then ks0 else ks0 ++ [k]) (an0 ++ out.annotations) er0
      | false =>
        have hg : g (k, val) = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases hrest false (if ks0.contains k then ks0 else ks0 ++ [k]) an0 (er0 ++ out.errors) with
          ⟨ks', an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨ks', an', er', hres⟩

theorem foldStep_addProps_eq {isCov : String → Bool}
    {f : String × Value → StepResult EvalOutcome} {g : String × Value → Bool}
    {fs : List (String × Value)}
    (hfg : ∀ kv ∈ fs, isCov kv.1 = false → ∃ out, f kv = .ok out ∧ out.valid = g kv) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ ks' an' er',
        foldStep (fun (ok, ks, an, er) (k, val) =>
          if isCov k then .ok (ok, ks, an, er)
          else
            (f (k, val)).map fun res =>
              if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
              else (false, ks ++ [k], an, er ++ res.errors)) (ok0, ks0, an0, er0) fs =
          .ok (ok0 && fs.all (fun (k, val) => if isCov k then true else g (k, val)),
               ks', an', er') := by
  induction fs with
  | nil => intro ok0 ks0 an0 er0; exact ⟨ks0, an0, er0, by simp [foldStep]⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    intro ok0 ks0 an0 er0
    have hrest := ih (fun kv' hkv' => hfg kv' (List.mem_cons_of_mem _ hkv'))
    simp only [foldStep, List.all_cons]
    cases hc : isCov k with
    | true =>
      simp only [↓reduceIte, StepResult.bind, Bool.true_and]
      exact hrest ok0 ks0 an0 er0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hfg (k, val) List.mem_cons_self hc with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g (k, val) = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        exact hrest ok0 (ks0 ++ [k]) (an0 ++ out.annotations) er0
      | false =>
        have hg : g (k, val) = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases hrest false (ks0 ++ [k]) an0 (er0 ++ out.errors) with ⟨ks', an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨ks', an', er', hres⟩

theorem foldStep_propNames_eq {f : String → StepResult EvalOutcome} {g : String → Bool}
    {fs : List (String × Value)}
    (hfg : ∀ kv ∈ fs, ∃ out, f kv.1 = .ok out ∧ out.valid = g kv.1) :
    ∀ (ok0 : Bool) (er0 : List ValidationError),
      ∃ er',
        foldStep (fun (ok, er) (k, _) =>
          (f k).map fun res => if res.valid then (ok, er) else (false, er ++ res.errors))
          (ok0, er0) fs = .ok (ok0 && fs.all (fun (k, _) => g k), er') := by
  induction fs with
  | nil => intro ok0 er0; exact ⟨er0, by simp [foldStep]⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    intro ok0 er0
    rcases hfg (k, val) List.mem_cons_self with ⟨out, hout, hval⟩
    have hrest := ih (fun kv' hkv' => hfg kv' (List.mem_cons_of_mem _ hkv'))
    simp only [foldStep, hout, StepResult.map, StepResult.bind, List.all_cons]
    cases hv : out.valid with
    | true =>
      have hg : g k = true := by rw [← hval, hv]
      simp only [hg, ↓reduceIte, Bool.true_and]
      exact hrest ok0 er0
    | false =>
      have hg : g k = false := by rw [← hval, hv]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
      rcases hrest false (er0 ++ out.errors) with ⟨er', hres⟩
      simp only [Bool.false_and] at hres
      exact ⟨er', hres⟩

theorem foldStepIdx_items_eq {startIdx : Nat}
    {f : Nat → Value → StepResult EvalOutcome} {g : Value → Bool}
    {xs : List Value} {idx : Nat}
    (hfg : ∀ i, ∀ x ∈ xs, ∃ out, f i x = .ok out ∧ out.valid = g x) :
    ∀ (ok0 app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ app' an' er',
        foldStepIdx (fun (ok, app, an, er) i item =>
          if i < startIdx then .ok (ok, app, an, er)
          else
            (f i item).map fun res =>
              if res.valid then (ok, true, an ++ res.annotations, er)
              else (false, true, an, er ++ res.errors)) idx (ok0, app0, an0, er0) xs =
          .ok (ok0 && (xs.drop (startIdx - idx)).all g, app', an', er') := by
  induction xs generalizing idx with
  | nil => intro ok0 app0 an0 er0; exact ⟨app0, an0, er0, by simp [foldStepIdx]⟩
  | cons x rest ih =>
    intro ok0 app0 an0 er0
    have hrest := ih (idx := idx + 1) (fun i y hy => hfg i y (List.mem_cons_of_mem _ hy))
    simp only [foldStepIdx]
    by_cases hlt : idx < startIdx
    · simp only [hlt, ↓reduceIte, StepResult.bind]
      have hdrop : (x :: rest).drop (startIdx - idx) = rest.drop (startIdx - (idx + 1)) := by
        have hpos : startIdx - idx = (startIdx - (idx + 1)) + 1 := by omega
        rw [hpos, List.drop_succ_cons]
      rw [hdrop]
      exact hrest ok0 app0 an0 er0
    · simp only [hlt, ↓reduceIte]
      have hzero : startIdx - idx = 0 := by omega
      have hzero2 : startIdx - (idx + 1) = 0 := by omega
      rw [hzero, List.drop_zero, List.all_cons]
      rcases hfg idx x List.mem_cons_self with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g x = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        rcases hrest ok0 true (an0 ++ out.annotations) er0 with ⟨app', an', er', hres⟩
        rw [hzero2, List.drop_zero] at hres
        exact ⟨app', an', er', hres⟩
      | false =>
        have hg : g x = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases hrest false true an0 (er0 ++ out.errors) with ⟨app', an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨app', an', er', hres⟩

theorem foldStepIdx_prefixItems_eq {ps : List Schema} {xs : List Value}
    {f : Nat → Schema → Value → StepResult EvalOutcome} {g : Schema → Value → Bool}
    (hfg : ∀ i, ∀ sub ∈ ps, ∀ x, xs[i]? = some x → ∃ out, f i sub x = .ok out ∧ out.valid = g sub x) :
    ∀ (idx : Nat) (ps' : List Schema)
      (_hsub : ∀ sub ∈ ps', sub ∈ ps)
      (ok0 : Bool) (mIdx0 : Option Nat) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ mIdx' an' er',
        foldStepIdx (fun (ok, mIdx, an, er) i sub =>
          match xs[i]? with
          | none => .ok (ok, mIdx, an, er)
          | some item =>
            (f i sub item).map fun res =>
              if res.valid then (ok, some i, an ++ res.annotations, er)
              else (false, some i, an, er ++ res.errors)) idx (ok0, mIdx0, an0, er0) ps' =
          .ok (ok0 && prefixItemsFast g ps' (xs.drop idx), mIdx', an', er') := by
  intro idx ps'
  induction ps' generalizing idx with
  | nil => intro _ ok0 mIdx0 an0 er0; exact ⟨mIdx0, an0, er0, by simp [foldStepIdx, prefixItemsFast]⟩
  | cons sub rest ih =>
    intro hsub ok0 mIdx0 an0 er0
    simp only [foldStepIdx]
    cases hget : xs[idx]? with
    | none =>
      have hdrop : xs.drop idx = [] := by
        rw [List.drop_eq_nil_iff]
        exact List.getElem?_eq_none_iff.mp hget
      have hdrop1 : xs.drop (idx + 1) = [] := by
        rw [List.drop_eq_nil_iff]
        have := List.getElem?_eq_none_iff.mp hget
        omega
      simp only [StepResult.bind, hdrop, prefixItemsFast, Bool.and_true]
      rcases ih (idx + 1) (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) ok0 mIdx0 an0 er0 with
        ⟨mIdx', an', er', hres⟩
      rw [hdrop1] at hres
      cases rest <;> exact ⟨mIdx', an', er', by simpa [prefixItemsFast] using hres⟩
    | some item =>
      have hlt : idx < xs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hdrop : xs.drop idx = item :: xs.drop (idx + 1) := by
        have hx : xs[idx] = item := (List.getElem?_eq_some_iff.mp hget).2
        rw [List.drop_eq_getElem_cons hlt, hx]
      rw [hdrop]
      simp only [prefixItemsFast]
      rcases hfg idx sub (hsub sub List.mem_cons_self) item hget with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | true =>
        have hg : g sub item = true := by rw [← hval, hv]
        simp only [hg, ↓reduceIte, Bool.true_and]
        exact ih (idx + 1) (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) ok0 (some idx) (an0 ++ out.annotations) er0
      | false =>
        have hg : g sub item = false := by rw [← hval, hv]
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
        rcases ih (idx + 1) (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) false (some idx) an0 (er0 ++ out.errors) with
          ⟨mIdx', an', er', hres⟩
        simp only [Bool.false_and] at hres
        exact ⟨mIdx', an', er', hres⟩

theorem evalFastNoAnnot_obj_unfold (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v =
      (evalValidationFast vocabs o v &&
       if !vocabs.applicator then true
       else
         (match o.allOf with | none => true | some subs => subs.all (evalFastNoAnnot vocabs · v)) &&
         (match o.anyOf with | none => true | some subs => subs.any (evalFastNoAnnot vocabs · v)) &&
         (match o.oneOf with | none => true | some subs => subs.countP (evalFastNoAnnot vocabs · v) == 1) &&
         (match o.«not» with | none => true | some sub => !(evalFastNoAnnot vocabs sub v)) &&
         (match o.«if» with
          | none => true
          | some ifS =>
            if evalFastNoAnnot vocabs ifS v then
              match o.«then» with | none => true | some s => evalFastNoAnnot vocabs s v
            else
              match o.«else» with | none => true | some s => evalFastNoAnnot vocabs s v) &&
         match v with
         | .arr xs =>
           (match o.prefixItems with | none => true | some ps => prefixItemsFast (evalFastNoAnnot vocabs) ps xs) &&
           (match o.items with
            | none => true
            | some itemsS =>
              let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
              (xs.drop startIdx).all (evalFastNoAnnot vocabs itemsS)) &&
           (match o.contains with
            | none => true
            | some contS =>
              let cnt := xs.countP (evalFastNoAnnot vocabs contS)
              let minC := if vocabs.validation then o.minContains.getD 1 else 1
              let maxC? := if vocabs.validation then o.maxContains else none
              decide (cnt ≥ minC) &&
                match maxC? with | none => true | some maxC => decide (cnt ≤ maxC))
         | .obj fs =>
           (match o.dependentSchemas with
            | none => true
            | some deps => deps.all fun (p, sub) =>
                if (Value.lookupField fs p).isSome then evalFastNoAnnot vocabs sub (.obj fs) else true) &&
           (match o.properties with
            | none => true
            | some props => props.all fun (k, sub) =>
                match Value.lookupField fs k with
                | none => true | some val => evalFastNoAnnot vocabs sub val) &&
           (match o.patternProperties with
            | none => true
            | some patProps => patProps.all fun (pat, sub) =>
                fs.all fun (k, val) => if Regex.test pat k then evalFastNoAnnot vocabs sub val else true) &&
           (match o.additionalProperties with
            | none => true
            | some addS =>
              let propList := o.properties.getD []
              let patList := o.patternProperties.getD []
              let isCovered (k : String) : Bool :=
                propList.any (fun (pk, _) => pk == k) || patList.any (fun (pat, _) => Regex.test pat k)
              fs.all fun (k, val) => if isCovered k then true else evalFastNoAnnot vocabs addS val) &&
           (match o.propertyNames with
            | none => true
            | some pnS => fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k))
         | _ => true) := by
  rw [evalFastNoAnnot.eq_def]
  dsimp only
  cases hval : evalValidationFast vocabs o v
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases happ : vocabs.applicator
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hand : ∀ {a b c d : Bool}, a = b → c = d → (a && c) = (b && d) := fun h1 h2 => by
        rw [h1, h2]
      have hif : ∀ (a b : Bool), (if !a then false else b) = (a && b) := by
        intro a b; cases a <;> simp
      have hite : ∀ (w : Value),
          (optBool o.«if» fun a =>
            if evalFastNoAnnot vocabs a w = true then optBool o.«then» (evalFastNoAnnot vocabs · w)
            else optBool o.«else» (evalFastNoAnnot vocabs · w)) =
          (match o.«if» with
            | none => true
            | some ifS =>
              if evalFastNoAnnot vocabs ifS w = true then
                match o.«then» with | none => true | some s => evalFastNoAnnot vocabs s w
              else
                match o.«else» with | none => true | some s => evalFastNoAnnot vocabs s w) := by
        intro w
        cases o.«if» with
        | none => rfl
        | some ifS =>
          dsimp only [optBool]
          split
          · cases o.«then» <;> rfl
          · cases o.«else» <;> rfl
      cases v <;>
        simp only [hif, optBindH_eq, listAllH_eq, listAnyH_eq, oneOfFastH_eq, Nat.zero_add,
          prefixItemsFastH_eq, containsFast_eq, Bool.and_assoc] <;>
        (repeat any_goals apply hand) <;>
        first | rfl | exact hite _ | (cases o.allOf <;> rfl) | (cases o.anyOf <;> rfl) |
          (cases o.oneOf <;> rfl) | (cases o.«not» <;> rfl) | (cases o.prefixItems <;> rfl) |
          (cases o.items <;> rfl) | (cases o.contains <;> rfl) | (cases o.dependentSchemas <;> rfl) |
          (cases o.properties <;> rfl) | (cases o.patternProperties <;> rfl) |
          (cases o.additionalProperties <;> rfl) | (cases o.propertyNames <;> rfl)

/-! ### Projection Lemmas for `Schema.obj` (keeping `o : SchemaObj` opaque in proofs!) -/

private theorem isSome_eq_false_iff {α : Type} {o : Option α} : o.isSome = false ↔ o = none := by
  cases o <;> simp

private theorem obj_noSubVocabSwitch_fields {o : SchemaObj} (h : noSubVocabSwitch (.obj o) = true) :
    (∀ subs, o.allOf = some subs → ∀ s ∈ subs, noVocabSwitch s = true) ∧
    (∀ subs, o.anyOf = some subs → ∀ s ∈ subs, noVocabSwitch s = true) ∧
    (∀ subs, o.oneOf = some subs → ∀ s ∈ subs, noVocabSwitch s = true) ∧
    (∀ s, o.«not» = some s → noVocabSwitch s = true) ∧
    (∀ s, o.«if» = some s → noVocabSwitch s = true) ∧
    (∀ s, o.«then» = some s → noVocabSwitch s = true) ∧
    (∀ s, o.«else» = some s → noVocabSwitch s = true) ∧
    (∀ ps, o.dependentSchemas = some ps → ∀ k s, (k, s) ∈ ps → noVocabSwitch s = true) ∧
    (∀ ps, o.prefixItems = some ps → ∀ s ∈ ps, noVocabSwitch s = true) ∧
    (∀ s, o.items = some s → noVocabSwitch s = true) ∧
    (∀ s, o.contains = some s → noVocabSwitch s = true) ∧
    (∀ ps, o.properties = some ps → ∀ k s, (k, s) ∈ ps → noVocabSwitch s = true) ∧
    (∀ ps, o.patternProperties = some ps → ∀ k s, (k, s) ∈ ps → noVocabSwitch s = true) ∧
    (∀ s, o.additionalProperties = some s → noVocabSwitch s = true) ∧
    (∀ s, o.propertyNames = some s → noVocabSwitch s = true) := by
  unfold noSubVocabSwitch at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro subs he s hm; rw [he] at h1; exact List.all_eq_true.mp h1 s hm
  · intro subs he s hm; rw [he] at h2; exact List.all_eq_true.mp h2 s hm
  · intro subs he s hm; rw [he] at h3; exact List.all_eq_true.mp h3 s hm
  · intro s he; rw [he] at h4; exact h4
  · intro s he; rw [he] at h5; exact h5
  · intro s he; rw [he] at h6; exact h6
  · intro s he; rw [he] at h7; exact h7
  · intro ps he k s hm; rw [he] at h8; exact List.all_eq_true.mp h8 (k, s) hm
  · intro ps he s hm; rw [he] at h9; exact List.all_eq_true.mp h9 s hm
  · intro s he; rw [he] at h10; exact h10
  · intro s he; rw [he] at h11; exact h11
  · intro ps he k s hm; rw [he] at h12; exact List.all_eq_true.mp h12 (k, s) hm
  · intro ps he k s hm; rw [he] at h13; exact List.all_eq_true.mp h13 (k, s) hm
  · intro s he; rw [he] at h14; exact h14
  · intro s he; rw [he] at h15; exact h15

private theorem obj_mayNeed_fields {o : SchemaObj} (h : (Schema.obj o).mayNeedAnnotations = false) :
    o.unevaluatedItems = none ∧
    o.unevaluatedProperties = none ∧
    o.ref = none ∧
    o.dynamicRef = none ∧
    Schema.optListMayNeed o.allOf = false ∧
    Schema.optListMayNeed o.anyOf = false ∧
    Schema.optListMayNeed o.oneOf = false ∧
    Schema.optMayNeed o.«not» = false ∧
    Schema.optMayNeed o.«if» = false ∧
    Schema.optMayNeed o.«then» = false ∧
    Schema.optMayNeed o.«else» = false ∧
    Schema.optAssocMayNeed o.dependentSchemas = false ∧
    Schema.optListMayNeed o.prefixItems = false ∧
    Schema.optMayNeed o.items = false ∧
    Schema.optMayNeed o.contains = false ∧
    Schema.optAssocMayNeed o.properties = false ∧
    Schema.optAssocMayNeed o.patternProperties = false ∧
    Schema.optMayNeed o.additionalProperties = false ∧
    Schema.optMayNeed o.propertyNames = false := by
  cases o
  simp only [Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, Bool.or_eq_false_iff,
    isSome_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-! ### Standalone Per-Step Equivalence Lemmas -/

private theorem step_allOf_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {subs} (i : Nat) (sub : Schema), o.allOf = some subs → sub ∈ subs →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub v)
    (a : ObjAcc) :
    ∃ a', evalAllOfStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match o.allOf with
        | none => true | some subs => subs.all (evalFastNoAnnot ctx.spec.vocabularies · v)) := by
  unfold evalAllOfStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.allOf with
  | none => exact ⟨a, rfl, by simp⟩
  | some subs =>
    dsimp only
    rcases foldStepIdx_allOf_eq
      (f := fun i sub => evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v)
      (g := fun s => evalFastNoAnnot ctx.spec.vocabularies s v) (xs := subs) (idx := 0)
      (fun i sub hmem => hsub i sub ha hmem) true [] [] with ⟨an', er', hfold⟩
    simp only [Bool.true_and] at hfold
    rw [hfold]; simp only [StepResult.map]
    cases subs.all (evalFastNoAnnot ctx.spec.vocabularies · v) <;>
      exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩

private theorem step_anyOf_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {subs} (i : Nat) (sub : Schema), o.anyOf = some subs → sub ∈ subs →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub v)
    (a : ObjAcc) :
    ∃ a', evalAnyOfStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match o.anyOf with
        | none => true | some subs => subs.any (evalFastNoAnnot ctx.spec.vocabularies · v)) := by
  unfold evalAnyOfStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.anyOf with
  | none => exact ⟨a, rfl, by simp⟩
  | some subs =>
    dsimp only
    rcases foldStepIdx_anyOf_eq
      (f := fun i sub => evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v)
      (g := fun s => evalFastNoAnnot ctx.spec.vocabularies s v) (xs := subs) (idx := 0)
      (fun i sub hmem => hsub i sub ha hmem) false [] [] with ⟨an', er', hfold⟩
    simp only [Bool.false_or] at hfold
    rw [hfold]; simp only [StepResult.map]
    cases subs.any (evalFastNoAnnot ctx.spec.vocabularies · v) <;>
      exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩

private theorem step_oneOf_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {subs} (i : Nat) (sub : Schema), o.oneOf = some subs → sub ∈ subs →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub v)
    (a : ObjAcc) :
    ∃ a', evalOneOfStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match o.oneOf with
        | none => true | some subs => subs.countP (evalFastNoAnnot ctx.spec.vocabularies · v) == 1) := by
  unfold evalOneOfStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.oneOf with
  | none => exact ⟨a, rfl, by simp⟩
  | some subs =>
    dsimp only
    rcases foldStepIdx_oneOf_eq
      (f := fun i sub => evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v)
      (g := fun s => evalFastNoAnnot ctx.spec.vocabularies s v) (xs := subs) (idx := 0)
      (fun i sub hmem => hsub i sub ha hmem) 0 [] [] with ⟨an', er', hfold⟩
    simp only [Nat.zero_add] at hfold
    rw [hfold]; simp only [StepResult.map]
    cases (subs.countP (evalFastNoAnnot ctx.spec.vocabularies · v) == 1) <;>
      exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩

private theorem step_not_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ sub, o.«not» = some sub →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["not"] sub) sub v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub v)
    (a : ObjAcc) :
    ∃ a', evalNotStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match o.«not» with
        | none => true | some sub => !(evalFastNoAnnot ctx.spec.vocabularies sub v)) := by
  unfold evalNotStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.«not» with
  | none => exact ⟨a, rfl, by simp⟩
  | some sub =>
    dsimp only
    rcases hsub sub ha with ⟨out, hout, hv⟩
    rw [hout]; simp only [StepResult.map]
    cases hres : out.valid <;> rw [hres] at hv <;>
      exact ⟨_, rfl, by simp [← hv, ObjAcc.addError]⟩

private theorem step_ite_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hif : ∀ s, o.«if» = some s →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["if"] s) s v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies s v)
    (hthen : ∀ s, o.«then» = some s →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["then"] s) s v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies s v)
    (helse : ∀ s, o.«else» = some s →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["else"] s) s v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies s v)
    (a : ObjAcc) :
    ∃ a', evalIfThenElseStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match o.«if» with
        | none => true
        | some ifS =>
          if evalFastNoAnnot ctx.spec.vocabularies ifS v then
            match o.«then» with | none => true | some s => evalFastNoAnnot ctx.spec.vocabularies s v
          else
            match o.«else» with | none => true | some s => evalFastNoAnnot ctx.spec.vocabularies s v) := by
  unfold evalIfThenElseStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.«if» with
  | none => exact ⟨a, rfl, by simp⟩
  | some ifS =>
    dsimp only
    rcases hif ifS ha with ⟨ifOut, hifOut, hifv⟩
    rw [hifOut]; simp only [StepResult.bind]
    cases hres : ifOut.valid with
    | true =>
      have hfe : evalFastNoAnnot ctx.spec.vocabularies ifS v = true := by rw [← hifv, hres]
      simp only [hfe, ↓reduceIte]
      cases ht : o.«then» with
      | none => exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
      | some thenS =>
        dsimp only
        rcases hthen thenS ht with ⟨tOut, htOut, htv⟩
        rw [htOut]; simp only [StepResult.map]
        cases htr : tOut.valid <;> rw [htr] at htv <;>
          exact ⟨_, rfl, by simp [htr, ← htv, ObjAcc.mergeOutcome, ObjAcc.addAnnots]⟩
    | false =>
      have hfe : evalFastNoAnnot ctx.spec.vocabularies ifS v = false := by rw [← hifv, hres]
      simp only [hfe, Bool.false_eq_true, ↓reduceIte]
      cases he : o.«else» with
      | none => exact ⟨_, rfl, by simp⟩
      | some elseS =>
        dsimp only
        rcases helse elseS he with ⟨eOut, heOut, hev⟩
        rw [heOut]; simp only [StepResult.map]
        cases her : eOut.valid <;> rw [her] at hev <;>
          exact ⟨_, rfl, by simp [her, ← hev, ObjAcc.mergeOutcome]⟩

private theorem step_dep_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {deps} (prop : String) (sub : Schema), o.dependentSchemas = some deps → (prop, sub) ∈ deps →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub v = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub v)
    (a : ObjAcc) :
    ∃ a', evalDependentSchemasStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .obj fs => match o.dependentSchemas with
          | none => true
          | some deps => deps.all fun (p, sub) =>
              if (Value.lookupField fs p).isSome then evalFastNoAnnot ctx.spec.vocabularies sub (.obj fs) else true
        | _ => true) := by
  unfold evalDependentSchemasStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases v with
  | null | bool _ | num _ | str _ | arr _ =>
    by_cases hnone : o.dependentSchemas = none
    · simp only [hnone]; exact ⟨a, rfl, by simp⟩
    · obtain ⟨deps, ha⟩ := Option.ne_none_iff_exists'.mp hnone
      simp only [ha]; exact ⟨a, rfl, by simp⟩
  | obj fs =>
    by_cases hnone : o.dependentSchemas = none
    · simp only [hnone]; exact ⟨a, rfl, by simp⟩
    · obtain ⟨deps, ha⟩ := Option.ne_none_iff_exists'.mp hnone
      simp only [ha]
      rcases foldStep_all_cond_eq
        (cond := fun prop : String => (Value.lookupField fs prop).isSome)
        (f := fun prop sub => evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs))
        (g := fun _ sub => evalFastNoAnnot ctx.spec.vocabularies sub (.obj fs)) (xs := deps)
        (fun prop sub hmem _ => hsub prop sub ha hmem) true [] [] with ⟨an', er', hfold⟩
      simp only [Bool.true_and] at hfold
      rw [hfold]; simp only [StepResult.map]
      cases deps.all _ <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩

private theorem step_prefix_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {ps} (i : Nat) (sub : Schema) (item : Value), o.prefixItems = some ps → sub ∈ ps →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub item = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub item)
    (a : ObjAcc) :
    ∃ a', evalPrefixItemsStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .arr xs => match o.prefixItems with
          | none => true
          | some ps => prefixItemsFast (evalFastNoAnnot ctx.spec.vocabularies) ps xs
        | _ => true) := by
  unfold evalPrefixItemsStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.prefixItems <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i ps xs
  dsimp only
  rcases foldStepIdx_prefixItems_eq (ps := ps) (xs := xs)
    (f := fun i sub item => evalFuel reg k ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub item)
    (g := evalFastNoAnnot ctx.spec.vocabularies)
    (fun i sub hmem item _ => hsub i sub item ha hmem)
    0 ps (fun _ h => h) true none [] [] with ⟨mIdx', an', er', hfold⟩
  simp only [Bool.true_and, List.drop_zero] at hfold
  erw [hfold]; simp only [StepResult.map]
  cases prefixItemsFast (evalFastNoAnnot ctx.spec.vocabularies) ps xs with
  | true => cases mIdx' <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
  | false => exact ⟨_, rfl, by simp⟩

private theorem step_items_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {itemsS} (i : Nat) (item : Value), o.items = some itemsS →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) itemsS item = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies itemsS item)
    (a : ObjAcc) :
    ∃ a', evalItemsStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .arr xs => match o.items with
          | none => true
          | some itemsS =>
            let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
            (xs.drop startIdx).all (evalFastNoAnnot ctx.spec.vocabularies itemsS)
        | _ => true) := by
  unfold evalItemsStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.items <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i itemsS xs
  dsimp only
  rcases foldStepIdx_items_eq (startIdx := match o.prefixItems with | some ps => ps.length | none => 0)
    (f := fun i item => evalFuel reg k ((ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) itemsS item)
    (g := evalFastNoAnnot ctx.spec.vocabularies itemsS) (xs := xs) (idx := 0)
    (fun i item _ => hsub i item ha) true false [] [] with ⟨app', an', er', hfold⟩
  simp only [Bool.true_and, Nat.sub_zero] at hfold
  erw [hfold]; simp only [StepResult.map]
  cases (xs.drop (match o.prefixItems with | some ps => ps.length | none => 0)).all (evalFastNoAnnot ctx.spec.vocabularies itemsS) with
  | true => cases app' <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
  | false => exact ⟨_, rfl, by simp⟩

private theorem step_contains_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {contS} (i : Nat) (item : Value), o.contains = some contS →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) contS item = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies contS item)
    (a : ObjAcc) :
    ∃ a', evalContainsStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .arr xs => match o.contains with
          | none => true
          | some contS =>
            let cnt := xs.countP (evalFastNoAnnot ctx.spec.vocabularies contS)
            let minC := if ctx.spec.vocabularies.validation then o.minContains.getD 1 else 1
            let maxC? := if ctx.spec.vocabularies.validation then o.maxContains else none
            decide (cnt ≥ minC) &&
              match maxC? with | none => true | some maxC => decide (cnt ≤ maxC)
        | _ => true) := by
  unfold evalContainsStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.contains <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i contS xs
  dsimp only
  rcases foldStepIdx_contains_eq
    (f := fun i item => evalFuel reg k ((ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) contS item)
    (g := evalFastNoAnnot ctx.spec.vocabularies contS) (xs := xs) (idx := 0)
    (fun i item _ => hsub i item ha) [] [] with ⟨idxs', an', hfold, hlen⟩
  simp only [List.length_nil, Nat.zero_add] at hlen
  rw [hfold]; simp only [StepResult.map, hlen]
  cases (decide (xs.countP (evalFastNoAnnot ctx.spec.vocabularies contS) ≥
      (if ctx.spec.vocabularies.validation then o.minContains.getD 1 else 1)) &&
    match (if ctx.spec.vocabularies.validation then o.maxContains else none) with
    | none => true | some maxC => decide (xs.countP (evalFastNoAnnot ctx.spec.vocabularies contS) ≤ maxC)) <;>
    exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩

private theorem step_props_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {props} (pk : String) (sub : Schema) (val : Value), o.properties = some props → (pk, sub) ∈ props →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub val)
    (a : ObjAcc) :
    ∃ a', evalPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .obj fs => match o.properties with
          | none => true
          | some props => props.all fun (pk, sub) =>
              match Value.lookupField fs pk with | none => true | some val => evalFastNoAnnot ctx.spec.vocabularies sub val
        | _ => true) := by
  unfold evalPropertiesStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.properties <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i props fs
  dsimp only
  rcases foldStep_keys_opt_eq (getOpt := fun pk : String => Value.lookupField fs pk)
    (f := fun pk sub val => evalFuel reg k ((ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val)
    (g := fun _ sub val => evalFastNoAnnot ctx.spec.vocabularies sub val) (xs := props)
    (fun pk sub hmem val _ => hsub pk sub val ha hmem) true [] [] [] with ⟨ks', an', er', hfold⟩
  simp only [Bool.true_and] at hfold
  rw [foldStep_eq_of_eq (fun ⟨_, _, _, _⟩ ⟨pk, _⟩ => by cases Value.lookupField fs pk <;> rfl) hfold]
  simp only [StepResult.map]
  refine ⟨_, rfl, ?_⟩
  have hif : ∀ (b1 b2 : Bool), b1 = b2 →
      (if b1 = true then (a.addAnnots an').addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (ks'.map .str)⟩]
       else { valid := false, annots := a.annots, errors := a.errors ++ er' }).valid = (a.valid && b2) := by
    intro b1 b2 heq; subst heq; cases b1 <;> simp [ObjAcc.addAnnots]
  exact hif _ _ (by congr 1; funext ⟨pk, sub⟩; cases Value.lookupField fs pk <;> rfl)

private theorem step_patProps_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {patProps} (pat : String) (sub : Schema) (pk : String) (pval : Value),
      o.patternProperties = some patProps → (pat, sub) ∈ patProps →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub pval = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies sub pval)
    (a : ObjAcc) :
    ∃ a', evalPatternPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .obj fs => match o.patternProperties with
          | none => true
          | some patProps => patProps.all fun (pat, sub) =>
              fs.all fun (pk, val) => if Regex.test pat pk then evalFastNoAnnot ctx.spec.vocabularies sub val else true
        | _ => true) := by
  unfold evalPatternPropertiesStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.patternProperties <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i patProps fs
  dsimp only
  have houter : ∀ (todo : List (String × Schema))
      (hmemAll : ∀ p ∈ todo, p ∈ patProps)
      (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ ks' an' er',
        foldStep (fun state (pat, sub) =>
          foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
            if Regex.test pat pk then
              (evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val).map
                fun res =>
                  let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                  if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
                  else (false, ks2, an1, er1 ++ res.errors)
            else .ok (ok1, ks1, an1, er1)) state fs) (ok0, ks0, an0, er0) todo =
          .ok (ok0 && todo.all (fun (pat, sub) =>
            fs.all fun (pk, val) => if Regex.test pat pk then evalFastNoAnnot ctx.spec.vocabularies sub val else true),
            ks', an', er') := by
    intro todo
    induction todo with
    | nil => intro _ ok0 ks0 an0 er0; exact ⟨ks0, an0, er0, by simp [foldStep]⟩
    | cons p rest iho =>
      rcases p with ⟨pat, sub⟩
      intro hmemAll ok0 ks0 an0 er0
      simp only [foldStep, List.all_cons]
      have hmem := hmemAll (pat, sub) List.mem_cons_self
      rcases foldStep_patProps_inner_eq (pat := pat)
        (f := fun kv => evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push kv.1)) sub kv.2)
        (g := fun kv => evalFastNoAnnot ctx.spec.vocabularies sub kv.2) (fs := fs)
        (fun ⟨pk, pval⟩ _ _ => hsub pat sub pk pval ha hmem) ok0 ks0 an0 er0 with ⟨ks1, an1, er1, hinner⟩
      rw [hinner]; simp only [StepResult.bind]
      rcases iho (fun q hq => hmemAll q (List.mem_cons_of_mem _ hq)) _ ks1 an1 er1 with ⟨ks2, an2, er2, htail⟩
      rw [Bool.and_assoc] at htail
      exact ⟨ks2, an2, er2, htail⟩
  rcases houter patProps (fun _ h => h) true [] [] [] with ⟨ks', an', er', hfold⟩
  simp only [Bool.true_and] at hfold
  rw [hfold]; simp only [StepResult.map]
  cases patProps.all _ <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩

private theorem step_addProps_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {addS} (pk : String) (pval : Value), o.additionalProperties = some addS →
      ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push pk)) addS pval = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies addS pval)
    (a : ObjAcc) :
    ∃ a', evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .obj fs => match o.additionalProperties with
          | none => true
          | some addS =>
            let propList := o.properties.getD []
            let patList := o.patternProperties.getD []
            let isCovered (pk : String) : Bool :=
              propList.any (fun (p, _) => p == pk) || patList.any (fun (pat, _) => Regex.test pat pk)
            fs.all fun (pk, val) => if isCovered pk then true else evalFastNoAnnot ctx.spec.vocabularies addS val
        | _ => true) := by
  unfold evalAdditionalPropertiesStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.additionalProperties <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i addS fs
  dsimp only
  let propList := o.properties.getD []
  let patList := o.patternProperties.getD []
  let isCovered (pk : String) : Bool :=
    propList.any (fun (p, _) => p == pk) || patList.any (fun (pat, _) => Regex.test pat pk)
  rcases foldStep_addProps_eq (isCov := isCovered)
    (f := fun kv => evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push kv.1)) addS kv.2)
    (g := fun kv => evalFastNoAnnot ctx.spec.vocabularies addS kv.2) (fs := fs)
    (fun ⟨pk, pval⟩ _ _ => hsub pk pval ha) true [] [] [] with ⟨ks', an', er', hfold⟩
  simp only [Bool.true_and] at hfold
  rw [hfold]; simp only [StepResult.map]
  cases fs.all _ <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩

private theorem step_propNames_valid {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hsub : ∀ {pnS} (pk : String), o.propertyNames = some pnS →
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk) = .ok out ∧
        out.valid = evalFastNoAnnot ctx.spec.vocabularies pnS (.str pk))
    (a : ObjAcc) :
    ∃ a', evalPropertyNamesStep reg (evalFuel reg k) ctx o v a = .ok a' ∧
      a'.valid = (a.valid && match v with
        | .obj fs => match o.propertyNames with
          | none => true
          | some pnS => fs.all fun (pk, _) => evalFastNoAnnot ctx.spec.vocabularies pnS (.str pk)
        | _ => true) := by
  unfold evalPropertyNamesStep
  simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ha : o.propertyNames <;> cases v <;> try exact ⟨a, rfl, by simp⟩
  rename_i pnS fs
  dsimp only
  rcases foldStep_propNames_eq
    (f := fun pk => evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk))
    (g := fun pk => evalFastNoAnnot ctx.spec.vocabularies pnS (.str pk)) (fs := fs)
    (fun ⟨pk, _⟩ _ => hsub pk ha) true [] with ⟨er', hfold⟩
  simp only [Bool.true_and] at hfold
  rw [hfold]; simp only [StepResult.map]
  cases fs.all _ <;> exact ⟨_, rfl, by simp⟩

/--
**Master Annotation Elision Theorem (Step Level)**:
Whenever `s.mayNeedAnnotations = false` (no `unevaluated*`, `$ref`, or `$dynamicRef` reachable)
and `s.size ≤ fuel`, full specification evaluation `evalFuel` always terminates with `.ok out`
whose validity boolean `out.valid` is IDENTICAL to `evalFastNoAnnot ctx.spec.vocabularies s v`!
-/
theorem evalFuel_valid_eq_evalFastNoAnnot (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true)
    {fuel : Nat} (hfuel : s.size ≤ fuel) :
    ∃ out, evalFuel reg fuel ctx s v = .ok out ∧
      out.valid = evalFastNoAnnot ctx.spec.vocabularies s v := by
  induction fuel generalizing ctx s v with
  | zero => have := Schema.size_pos s; omega
  | succ k ih =>
    cases s with
    | bool b => cases b <;> exact ⟨_, rfl, by simp [evalFastNoAnnot, EvalOutcome.pass, EvalOutcome.fail]⟩
    | obj o =>
      rcases obj_mayNeed_fields hno with
        ⟨hui, hup, href, hdref, hall, hany, hone, hnot, hif, hthen, helse, hdep, hpre, hit, hcont,
         hprop, hpat, hadd, hpn⟩
      rcases obj_noSubVocabSwitch_fields hns with
        ⟨nsAll, nsAny, nsOne, nsNot, nsIf, nsThen, nsElse, nsDep, nsPre, nsIt, nsCont,
         nsProp, nsPat, nsAdd, nsPn⟩
      have ihSub : ∀ (kws : List String) (loc : JsonPointer) (sub : Schema) (val : Value),
          sub.mayNeedAnnotations = false → noVocabSwitch sub = true → sub.size < (Schema.obj o).size →
          ∃ out, evalFuel reg k ((ctx.enterSubschema reg kws sub).withInstanceLoc loc) sub val = .ok out ∧
            out.valid = evalFastNoAnnot ctx.spec.vocabularies sub val := by
        intro kws loc sub val hsub hsubNs hlt
        have hv : ((ctx.enterSubschema reg kws sub).withInstanceLoc loc).spec.vocabularies =
            ctx.spec.vocabularies := by
          simp [EvalCtx.withInstanceLoc, enterSubschema_spec_eq_of_noVocabSwitch reg ctx kws sub hsubNs]
        rcases ih ((ctx.enterSubschema reg kws sub).withInstanceLoc loc) sub val hsub
          (noVocabSwitch_imp_noSub sub hsubNs) (by omega) with ⟨out, ho, hok⟩
        exact ⟨out, ho, by rw [hok, hv]⟩
      have ihSame : ∀ (kws : List String) (sub : Schema) (val : Value),
          sub.mayNeedAnnotations = false → noVocabSwitch sub = true → sub.size < (Schema.obj o).size →
          ∃ out, evalFuel reg k (ctx.enterSubschema reg kws sub) sub val = .ok out ∧
            out.valid = evalFastNoAnnot ctx.spec.vocabularies sub val := by
        intro kws sub val hsub hsubNs hlt
        have hv : (ctx.enterSubschema reg kws sub).spec.vocabularies = ctx.spec.vocabularies := by
          simp [enterSubschema_spec_eq_of_noVocabSwitch reg ctx kws sub hsubNs]
        rcases ih (ctx.enterSubschema reg kws sub) sub val hsub
          (noVocabSwitch_imp_noSub sub hsubNs) (by omega) with ⟨out, ho, hok⟩
        exact ⟨out, ho, by rw [hok, hv]⟩
      have hrefEq : ∀ acc, evalRefStep reg (evalFuel reg k) ctx o v acc = .ok acc := by
        intro acc; by_cases h : ctx.spec.vocabularies.core = true <;> simp [evalRefStep, h, href]
      have hdrefEq : ∀ acc, evalDynamicRefStep reg (evalFuel reg k) ctx o v acc = .ok acc := by
        intro acc; by_cases h : ctx.spec.vocabularies.core = true <;> simp [evalDynamicRefStep, h, hdref]
      have huiEq : ∀ acc, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx o v acc = .ok acc := by
        intro acc; by_cases h : ctx.spec.vocabularies.unevaluated = true <;> simp [evalUnevaluatedItemsStep, h, hui]
      have hupEq : ∀ acc, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx o v acc = .ok acc := by
        intro acc; by_cases h : ctx.spec.vocabularies.unevaluated = true <;> simp [evalUnevaluatedPropertiesStep, h, hup]
      have h0 := collectValidationErrors_isEmpty_iff ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
      cases happ : ctx.spec.vocabularies.applicator with
      | false =>
        have hbody : evalObjBody reg (evalFuel reg k) ctx o v =
            .ok { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty,
                  annots := [], errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v } := by
          unfold evalObjBody
          simp [hrefEq, hdrefEq, huiEq, hupEq, evalAllOfStep, evalAnyOfStep, evalOneOfStep, evalNotStep,
            evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep, evalItemsStep,
            evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep, evalAdditionalPropertiesStep,
            evalPropertyNamesStep, happ, StepResult.bind]
        refine ⟨_, by rw [evalFuel, evalNode, hbody]; rfl, ?_⟩
        rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, happ]
        simp only [Bool.not_false, ↓reduceIte, Bool.and_true]
        cases hc : (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty <;>
          simp [hc, h0.symm, EvalOutcome.pass, EvalOutcome.fail]
      | true =>
        let a0 : ObjAcc := { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty,
                             annots := [], errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v }
        rcases step_allOf_valid (v := v) happ (fun i sub ha hmem =>
            ihSame ["allOf", toString i] sub v (listMayNeed_mem (by rw [ha] at hall; exact hall) hmem) (nsAll _ ha sub hmem) (obj_size_allOf_lt ha hmem)) a0 with ⟨a3, ha3, hv3⟩
        rcases step_anyOf_valid (v := v) happ (fun i sub ha hmem =>
            ihSame ["anyOf", toString i] sub v (listMayNeed_mem (by rw [ha] at hany; exact hany) hmem) (nsAny _ ha sub hmem) (obj_size_anyOf_lt ha hmem)) a3 with ⟨a4, ha4, hv4⟩
        rcases step_oneOf_valid (v := v) happ (fun i sub ha hmem =>
            ihSame ["oneOf", toString i] sub v (listMayNeed_mem (by rw [ha] at hone; exact hone) hmem) (nsOne _ ha sub hmem) (obj_size_oneOf_lt ha hmem)) a4 with ⟨a5, ha5, hv5⟩
        rcases step_not_valid (v := v) happ (fun sub ha =>
            ihSame ["not"] sub v (by rw [ha] at hnot; exact hnot) (nsNot sub ha) (obj_size_not_lt ha)) a5 with ⟨a6, ha6, hv6⟩
        rcases step_ite_valid (v := v) happ
          (fun sub ha => ihSame ["if"] sub v (by rw [ha] at hif; exact hif) (nsIf sub ha) (obj_size_if_lt ha))
          (fun sub ha => ihSame ["then"] sub v (by rw [ha] at hthen; exact hthen) (nsThen sub ha) (obj_size_then_lt ha))
          (fun sub ha => ihSame ["else"] sub v (by rw [ha] at helse; exact helse) (nsElse sub ha) (obj_size_else_lt ha)) a6 with ⟨a7, ha7, hv7⟩
        rcases step_dep_valid (v := v) happ (fun prop sub ha hmem =>
            ihSame ["dependentSchemas", prop] sub v (assocMayNeed_mem (by rw [ha] at hdep; exact hdep) hmem) (nsDep _ ha prop sub hmem) (obj_size_dep_lt ha hmem)) a7 with ⟨a8, ha8, hv8⟩
        rcases step_prefix_valid (v := v) happ (fun i sub item ha hmem =>
            ihSub ["prefixItems", toString i] (ctx.instanceLocation.pushIndex i) sub item (listMayNeed_mem (by rw [ha] at hpre; exact hpre) hmem) (nsPre _ ha sub hmem) (obj_size_prefix_lt ha hmem)) a8 with ⟨a9, ha9, hv9⟩
        rcases step_items_valid (v := v) happ (fun i item ha =>
            ihSub ["items"] (ctx.instanceLocation.pushIndex i) _ item (by rw [ha] at hit; exact hit) (nsIt _ ha) (obj_size_items_lt ha)) a9 with ⟨a10, ha10, hv10⟩
        rcases step_contains_valid (v := v) happ (fun i item ha =>
            ihSub ["contains"] (ctx.instanceLocation.pushIndex i) _ item (by rw [ha] at hcont; exact hcont) (nsCont _ ha) (obj_size_contains_lt ha)) a10 with ⟨a11, ha11, hv11⟩
        rcases step_props_valid (v := v) happ (fun pk sub val ha hmem =>
            ihSub ["properties", pk] (ctx.instanceLocation.push pk) sub val (assocMayNeed_mem (by rw [ha] at hprop; exact hprop) hmem) (nsProp _ ha pk sub hmem) (obj_size_props_lt ha hmem)) a11 with ⟨a12, ha12, hv12⟩
        rcases step_patProps_valid (v := v) happ (fun pat sub pk pval ha hmem =>
            ihSub ["patternProperties", pat] (ctx.instanceLocation.push pk) sub pval (assocMayNeed_mem (by rw [ha] at hpat; exact hpat) hmem) (nsPat _ ha pat sub hmem) (obj_size_patProps_lt ha hmem)) a12 with ⟨a13, ha13, hv13⟩
        rcases step_addProps_valid (v := v) happ (fun pk pval ha =>
            ihSub ["additionalProperties"] (ctx.instanceLocation.push pk) _ pval (by rw [ha] at hadd; exact hadd) (nsAdd _ ha) (obj_size_addProps_lt ha)) a13 with ⟨a14, ha14, hv14⟩
        rcases step_propNames_valid (v := v) happ (fun pk ha =>
            ihSame ["propertyNames"] _ (.str pk) (by rw [ha] at hpn; exact hpn) (nsPn _ ha) (obj_size_propNames_lt ha)) a14 with ⟨a15, ha15, hv15⟩
        have hbody : evalObjBody reg (evalFuel reg k) ctx o v = .ok a15 := by
          unfold evalObjBody
          dsimp only
          change (evalRefStep reg (evalFuel reg k) ctx o v a0).bind _ = _
          rw [hrefEq, StepResult.bind, hdrefEq, StepResult.bind, ha3, StepResult.bind,
            ha4, StepResult.bind, ha5, StepResult.bind, ha6, StepResult.bind,
            ha7, StepResult.bind, ha8, StepResult.bind, ha9, StepResult.bind,
            ha10, StepResult.bind, ha11, StepResult.bind, ha12, StepResult.bind,
            ha13, StepResult.bind, ha14, StepResult.bind, ha15, StepResult.bind,
            huiEq, StepResult.bind, hupEq]
        refine ⟨_, by rw [evalFuel, evalNode, hbody]; rfl, ?_⟩
        have hval : a15.valid = evalFastNoAnnot ctx.spec.vocabularies (.obj o) v := by
          rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, happ]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hv15, hv14, hv13, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3]
          simp only [a0, h0]
          cases v <;> simp only [Bool.and_true, Bool.and_assoc]
        rw [← hval]
        cases h : a15.valid <;> simp [h, EvalOutcome.pass, EvalOutcome.fail]

/--
**Master Annotation Elision Theorem**:
For any schema `s` with `s.mayNeedAnnotations = false` (no `$ref`, `$dynamicRef`, or
`unevaluated*` keywords) and `noSubVocabSwitch s = true` (no proper subschema switches
vocabularies via `$id` + `$schema`), the zero-annotation short-circuiting evaluator
`evalFastNoAnnot` is **sound and complete** with respect to the full declarative JSON Schema
specification `Spec.Validates`!
-/
theorem evalFastNoAnnot_iff_validates (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    evalFastNoAnnot ctx.spec.vocabularies s v = true ↔ Validates reg ctx s v := by
  rcases evalFuel_valid_eq_evalFastNoAnnot reg ctx s v hno hns (Nat.le_refl s.size) with
    ⟨out, hout, hvalid⟩
  have hEv : EvaluatesTo reg ctx s v out := ⟨s.size, hout⟩
  constructor
  · intro hf
    exact ⟨out, hEv, by rw [hvalid, hf]⟩
  · rintro ⟨out', hEv', hok⟩
    have heq := evaluatesTo_det hEv hEv'
    rw [heq, hok] at hvalid
    exact hvalid.symm

/-- Corollary for closed schemas: `evalFastNoAnnot` is sound and complete for `ValidatesClosed`. -/
theorem evalFastNoAnnot_iff_validatesClosed (spec : Specification) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    evalFastNoAnnot spec.vocabularies s v = true ↔ ValidatesClosed spec s v :=
  evalFastNoAnnot_iff_validates Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v hno hns

end Jsonschema.Optimize
