module

public import Jsonschema.Data.Value
public import Jsonschema.Data.Pointer

@[expose] public section

namespace Jsonschema.Spec

/-!
# Annotations, Validation Errors & Evaluation Outcomes

Core output structures (`Annotation`, `ValidationError`, `EvalOutcome`), annotation evaluation
predicates (`isItemEvaluatedAt`, `isPropEvaluatedAt`), and annotation evaluation equivalence
(`AnnotsEvalEquiv`) used by `unevaluatedItems`, `unevaluatedProperties`, and `SchemaAnnotEquiv`.
-/

/--
A JSON Schema annotation attached to a validated instance location (Core §7.7).
-/
structure Annotation where
  instanceLocation : JsonPointer
  schemaLocation : String
  keyword : String
  value : Value
  deriving Repr, Inhabited, DecidableEq

/--
Structured validation error reporting the failing instance location, schema location,
keyword, human-readable message, and optional child sub-errors.
-/
structure ValidationError where
  instanceLocation : JsonPointer
  schemaLocation : String
  keyword : String
  message : String
  causes : List ValidationError := []
  deriving Repr, Inhabited

namespace ValidationError

mutual
def beq : ValidationError → ValidationError → Bool
  | ⟨i1, s1, k1, m1, c1⟩, ⟨i2, s2, k2, m2, c2⟩ =>
    (i1 == i2) && (s1 == s2) && (k1 == k2) && (m1 == m2) && listBeq c1 c2

def listBeq : List ValidationError → List ValidationError → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && listBeq xs ys
  | _, _ => false
end

theorem beq_iff (a b : ValidationError) : beq a b = true ↔ a = b := by
  have hstrong : ∀ (n : Nat) (a b : ValidationError), sizeOf a ≤ n → (beq a b = true ↔ a = b) := by
    intro n
    induction n with
    | zero => intro a; cases a; simp
    | succ k ih =>
      intro a b hle
      cases a with
      | mk i1 s1 k1 m1 c1 =>
      cases b with
      | mk i2 s2 k2 m2 c2 =>
      have hlist : ∀ (l1 l2 : List ValidationError), sizeOf l1 ≤ k → (listBeq l1 l2 = true ↔ l1 = l2) := by
        intro l1
        induction l1 with
        | nil => intro l2 _; cases l2 <;> simp [listBeq]
        | cons x r1 ihr =>
          intro l2 hl
          cases l2 with
          | nil => simp [listBeq]
          | cons y r2 =>
            simp only [List.cons.sizeOf_spec] at hl
            simp only [listBeq, Bool.and_eq_true, List.cons.injEq]
            rw [ih x y (by omega), ihr r2 (by omega)]
      simp only [ValidationError.mk.sizeOf_spec] at hle
      simp only [beq, Bool.and_eq_true, beq_iff_eq, ValidationError.mk.injEq]
      rw [hlist c1 c2 (by omega)]
      simp only [and_assoc]
  exact hstrong (sizeOf a) a b (Nat.le_refl _)

instance : DecidableEq ValidationError := fun a b =>
  decidable_of_iff (beq a b = true) (beq_iff a b)

instance : BEq ValidationError := ⟨beq⟩

instance : LawfulBEq ValidationError where
  eq_of_beq h := (beq_iff _ _).mp h
  rfl := (beq_iff _ _).mpr rfl

def toJson (e : ValidationError) : Lean.Json :=
  let base : List (String × Lean.Json) :=
    [ ("instanceLocation", Lean.toJson e.instanceLocation)
    , ("schemaLocation", .str e.schemaLocation)
    , ("keyword", .str e.keyword)
    , ("message", .str e.message) ]
  let withCauses :=
    if e.causes.isEmpty then base
    else base ++ [("causes", .arr (e.causes.attach.map fun ⟨c, _⟩ => c.toJson).toArray)]
  Lean.Json.mkObj withCauses
termination_by sizeOf e
decreasing_by
  have hmem := List.sizeOf_lt_of_mem ‹_›
  cases e; dsimp only at hmem; simp_wf; omega

instance : Lean.ToJson ValidationError := ⟨toJson⟩

end ValidationError

instance : Lean.ToJson Annotation where
  toJson a := Lean.Json.mkObj
    [ ("instanceLocation", Lean.toJson a.instanceLocation)
    , ("schemaLocation", .str a.schemaLocation)
    , ("keyword", .str a.keyword)
    , ("value", a.value.toJson) ]

/--
The complete outcome of evaluating a schema against an instance:
- `valid`: assertion result
- `annotations`: surviving annotations (guaranteed empty when `valid = false`!)
- `errors`: diagnostic errors (empty when `valid = true`)
-/
structure EvalOutcome where
  valid : Bool
  annotations : List Annotation := []
  errors : List ValidationError := []
  deriving Repr, Inhabited, DecidableEq

namespace EvalOutcome

def pass (annots : List Annotation := []) : EvalOutcome :=
  { valid := true, annotations := annots, errors := [] }

instance : Lean.ToJson EvalOutcome where
  toJson o := Lean.Json.mkObj
    [ ("valid", .bool o.valid)
    , ("annotations", .arr (o.annotations.map Lean.toJson).toArray)
    , ("errors", .arr (o.errors.map Lean.toJson).toArray) ]

def fail (errs : List ValidationError) : EvalOutcome :=
  { valid := false, annotations := [], errors := errs }

end EvalOutcome

namespace Annotation

/-- Check whether an array item at `idx` at `loc` has been evaluated by `a`
(Core §11.2: `prefixItems`, `items`, `contains`, `unevaluatedItems`). -/
def evaluatesItemAt (a : Annotation) (loc : JsonPointer) (idx : Nat) : Bool :=
  if a.instanceLocation != loc then false
  else
    match a.keyword, a.value with
    | "prefixItems", .bool true => true
    | "prefixItems", .num d =>
      match d.isIntegerB && d.mantissa ≥ 0 with
      | true => idx ≤ (d.mantissa / Decimal.pow10 d.scale).toNat
      | false => false
    | "items", .bool true => true
    | "contains", .bool true => true
    | "contains", .arr xs =>
      xs.any fun v =>
        match v with
        | .num d => d.beqFast (Decimal.ofNat idx)
        | _ => false
    | "unevaluatedItems", .bool true => true
    | _, _ => false

/-- Check whether an object property `prop` at `loc` has been evaluated by `a`
(Core §11.3: `properties`, `patternProperties`, `additionalProperties`, `unevaluatedProperties`). -/
def evaluatesPropAt (a : Annotation) (loc : JsonPointer) (prop : String) : Bool :=
  if a.instanceLocation != loc then false
  else
    match a.keyword, a.value with
    | "properties", .arr xs
    | "patternProperties", .arr xs
    | "additionalProperties", .arr xs
    | "unevaluatedProperties", .arr xs =>
      xs.any fun v =>
        match v with
        | .str s => s == prop
        | _ => false
    | _, _ => false

/-- Check whether any annotation in `annots` marks array element `idx` at `loc` as evaluated. -/
def isItemEvaluatedAt (annots : List Annotation) (loc : JsonPointer) (idx : Nat) : Bool :=
  annots.any (·.evaluatesItemAt loc idx)

/-- Check whether any annotation in `annots` marks object property `prop` at `loc` as evaluated. -/
def isPropEvaluatedAt (annots : List Annotation) (loc : JsonPointer) (prop : String) : Bool :=
  annots.any (·.evaluatesPropAt loc prop)

theorem isItemEvaluatedAt_nil (loc : JsonPointer) (idx : Nat) :
    isItemEvaluatedAt [] loc idx = false := rfl

theorem isItemEvaluatedAt_append (a1 a2 : List Annotation) (loc : JsonPointer) (idx : Nat) :
    isItemEvaluatedAt (a1 ++ a2) loc idx =
      (isItemEvaluatedAt a1 loc idx || isItemEvaluatedAt a2 loc idx) := by
  simp [isItemEvaluatedAt, List.any_append]

theorem isPropEvaluatedAt_nil (loc : JsonPointer) (prop : String) :
    isPropEvaluatedAt [] loc prop = false := rfl

theorem isPropEvaluatedAt_append (a1 a2 : List Annotation) (loc : JsonPointer) (prop : String) :
    isPropEvaluatedAt (a1 ++ a2) loc prop =
      (isPropEvaluatedAt a1 loc prop || isPropEvaluatedAt a2 loc prop) := by
  simp [isPropEvaluatedAt, List.any_append]

/-- Filter annotations matching an exact `(instanceLocation, keyword)` pair,
returning `(schemaLocation, value)` entries. -/
def filterAt (annots : List Annotation) (loc : JsonPointer) (keyword : String) :
    List (String × Value) :=
  annots.filterMap fun a =>
    if a.instanceLocation == loc && a.keyword == keyword then
      some (a.schemaLocation, a.value)
    else
      none

/--
Two annotation lists are **evaluation-equivalent** iff they mark the exact same array items
and object properties as evaluated at every JSON Pointer instance location (Core §11.2 & §11.3).
`unevaluatedItems` and `unevaluatedProperties` depend on prior annotations *solely* through
`isItemEvaluatedAt` and `isPropEvaluatedAt`, ignoring `schemaLocation`, order, duplicates,
and non-applicator metadata annotations.
-/
def AnnotsEvalEquiv (a1 a2 : List Annotation) : Prop :=
  (∀ loc idx, isItemEvaluatedAt a1 loc idx = isItemEvaluatedAt a2 loc idx) ∧
  (∀ loc prop, isPropEvaluatedAt a1 loc prop = isPropEvaluatedAt a2 loc prop)

namespace AnnotsEvalEquiv

theorem refl (a : List Annotation) : AnnotsEvalEquiv a a :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm {a1 a2 : List Annotation} (h : AnnotsEvalEquiv a1 a2) : AnnotsEvalEquiv a2 a1 :=
  ⟨fun l i => (h.1 l i).symm, fun l p => (h.2 l p).symm⟩

theorem trans {a1 a2 a3 : List Annotation}
    (h12 : AnnotsEvalEquiv a1 a2) (h23 : AnnotsEvalEquiv a2 a3) : AnnotsEvalEquiv a1 a3 :=
  ⟨fun l i => (h12.1 l i).trans (h23.1 l i), fun l p => (h12.2 l p).trans (h23.2 l p)⟩

theorem append {a1 a2 b1 b2 : List Annotation}
    (ha : AnnotsEvalEquiv a1 a2) (hb : AnnotsEvalEquiv b1 b2) :
    AnnotsEvalEquiv (a1 ++ b1) (a2 ++ b2) :=
  ⟨fun l i => by rw [isItemEvaluatedAt_append, isItemEvaluatedAt_append, ha.1 l i, hb.1 l i],
   fun l p => by rw [isPropEvaluatedAt_append, isPropEvaluatedAt_append, ha.2 l p, hb.2 l p]⟩

theorem append_comm (a b : List Annotation) : AnnotsEvalEquiv (a ++ b) (b ++ a) :=
  ⟨fun l i => by rw [isItemEvaluatedAt_append, isItemEvaluatedAt_append, Bool.or_comm],
   fun l p => by rw [isPropEvaluatedAt_append, isPropEvaluatedAt_append, Bool.or_comm]⟩

theorem singleton_schemaLoc_irrel (loc : JsonPointer) (sloc1 sloc2 kw : String) (val : Value) :
    AnnotsEvalEquiv [⟨loc, sloc1, kw, val⟩] [⟨loc, sloc2, kw, val⟩] :=
  ⟨fun l i => by simp [isItemEvaluatedAt, evaluatesItemAt],
   fun l p => by simp [isPropEvaluatedAt, evaluatesPropAt]⟩

theorem singleton_propKeys_of_mem_iff (loc : JsonPointer) (sloc1 sloc2 kw : String)
    {ks1 ks2 : List String} (hmem : ∀ k, k ∈ ks1 ↔ k ∈ ks2) :
    AnnotsEvalEquiv
      [⟨loc, sloc1, kw, .arr (ks1.map .str)⟩]
      [⟨loc, sloc2, kw, .arr (ks2.map .str)⟩] := by
  have hany : ∀ p : String,
      ks1.any (fun s => s == p) = ks2.any (fun s => s == p) := by
    intro p
    cases h1 : ks1.any (fun s => s == p) with
    | true =>
      symm
      rw [List.any_eq_true] at h1 ⊢
      rcases h1 with ⟨k, hk, heq⟩
      exact ⟨k, (hmem k).mp hk, heq⟩
    | false =>
      symm
      rw [List.any_eq_false] at h1 ⊢
      intro k hk
      exact h1 k ((hmem k).mpr hk)
  constructor
  · intro l i
    simp only [isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false, evaluatesItemAt]
    split
    · rfl
    · by_cases hkw : kw = "contains"
      · subst hkw
        simp only [List.any_map]
        have hf : ∀ ks : List String,
            ks.any ((fun v => match v with | Value.num d => d.beqFast (Decimal.ofNat i) | _ => false) ∘ Value.str) = false := by
          intro ks; rw [List.any_eq_false]; intro k _; simp
        exact (hf ks1).trans (hf ks2).symm
      · cases h1 : kw == "contains" <;> simp [hkw]
  · intro l p
    simp only [isPropEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false, evaluatesPropAt]
    split
    · rfl
    · by_cases h1 : kw = "properties"
      · subst h1; simpa [List.any_map, Function.comp_def] using hany p
      · by_cases h2 : kw = "patternProperties"
        · subst h2; simpa [List.any_map, Function.comp_def] using hany p
        · by_cases h3 : kw = "additionalProperties"
          · subst h3; simpa [List.any_map, Function.comp_def] using hany p
          · by_cases h4 : kw = "unevaluatedProperties"
            · subst h4; simpa [List.any_map, Function.comp_def] using hany p
            · simp [h1, h2, h3, h4]

theorem of_all_inert {a1 a2 : List Annotation}
    (h1 : ∀ a ∈ a1, (∀ l i, a.evaluatesItemAt l i = false) ∧ (∀ l p, a.evaluatesPropAt l p = false))
    (h2 : ∀ a ∈ a2, (∀ l i, a.evaluatesItemAt l i = false) ∧ (∀ l p, a.evaluatesPropAt l p = false)) :
    AnnotsEvalEquiv a1 a2 := by
  constructor
  · intro l i
    have f1 : isItemEvaluatedAt a1 l i = false := by
      simp only [isItemEvaluatedAt, List.any_eq_false]
      intro a ha; simp [(h1 a ha).1 l i]
    have f2 : isItemEvaluatedAt a2 l i = false := by
      simp only [isItemEvaluatedAt, List.any_eq_false]
      intro a ha; simp [(h2 a ha).1 l i]
    rw [f1, f2]
  · intro l p
    have f1 : isPropEvaluatedAt a1 l p = false := by
      simp only [isPropEvaluatedAt, List.any_eq_false]
      intro a ha; simp [(h1 a ha).2 l p]
    have f2 : isPropEvaluatedAt a2 l p = false := by
      simp only [isPropEvaluatedAt, List.any_eq_false]
      intro a ha; simp [(h2 a ha).2 l p]
    rw [f1, f2]

end AnnotsEvalEquiv

end Annotation

end Jsonschema.Spec
