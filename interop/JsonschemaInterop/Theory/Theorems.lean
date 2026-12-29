module

public import Jsonschema.Spec.Properties
public import JsonschemaInterop.Theory.DialectAgree
public import JsonschemaInterop.Theory.AnnotEquiv
public import Jsonschema.Optimize.Compile
public import Jsonschema.Draft202012
public import Jsonschema.V1

@[expose] public section

namespace Jsonschema.Theorems

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-!
# Verified JSON Schema Meta-Theorems & Algebraic Laws

Provides first-class semantic relations (`SchemaEquiv`, `SchemaSubsumes`) and a comprehensive
library of machine-checked theorems about JSON Schema Draft 2020-12 and v1:

1. **Equivalence & Subsumption Algebra** (`SchemaEquiv`, `SchemaSubsumes` preorder/equivalence).
2. **Full-Spec `Validates reg ctx` Combinator & Conditional Laws** (ZERO `mayNeedAnnotations`
   or `noVocabSwitch` restrictions — powered by `validates_schemaPointer_irrel`, working even
   with `$ref`, `$dynamicRef`, `unevaluatedProperties`, `unevaluatedItems`, and recursion!):
   - Unconditional double negation (`validates_not_not_iff`) & singletons
     (`validates_allOf_singleton_iff`, `validates_anyOf_singleton_iff`, `validates_oneOf_singleton_iff`)
   - Full-spec `not`, N-ary `allOf`/`anyOf`/`oneOf`, N-ary permutation invariance, N-ary De Morgan's
     laws, and full-spec `if`/`then`/`else` semantics (`validates_ifThenElse_iff`,
     `validates_then_else_without_if`, `validates_if_alone_iff`, `validates_ifThen_iff_anyOf`,
     `validates_ifElse_iff_anyOf`)
   - **Non-Congruence Counterexample** (`not_not_breaks_unevaluatedProperties`): formally proves
     why validity equivalence ≠ annotation equivalence under `unevaluatedProperties`.
3. **Closed Boolean Algebra & Combinator Laws** (`not_not_equiv`, N-ary permutation & De Morgan,
   empty combinators, associativity/flattening, idempotence, `oneOf_dup_unsat`, distributivity,
   identity/annihilator laws, `oneOf_true_equiv_not`).
4. **Type, Enum, Bound, Length, Size, Required & MultipleOf Subsumption Laws**
   (`integer_subsumes_number`, `type_subset_subsumes`, `type_all_six_equiv_true`,
   `type_disjoint_unsat`, `enum_subset_subsumes`, `enum_perm_equiv`, `const_equiv_singleton_enum`,
   numeric/string/array/object bound monotonicity, `required_subset_subsumes`,
   `multipleOf_div_subsumes`).
5. **Full-Spec Representation Invariances & Dialect Agreement** (ZERO restrictions on `s`!):
   - Nested JSON Equivalence Invariance (`validates_of_value_eqv`, `validatesClosed_of_value_eqv`)
   - JSON Numeric Representation Invariance (`validatesClosed_of_decimal_eqv`)
   - JSON Object Key-Order Invariance (`validatesClosed_of_obj_perm`)
   - Draft 2020-12 / v1 Dialect Agreement (`draft202012_iff_v1_of_selfContained`)
6. **Verified Optimization & Typed Dialect Re-Exports**.
-/

/-! ### 1. Semantic Equivalence & Subsumption Relations -/

/-- Two closed schemas `s1` and `s2` are semantically equivalent under `spec` iff they validate
the exact same set of JSON instances. -/
def SchemaEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, ValidatesClosed spec s1 v ↔ ValidatesClosed spec s2 v

/-- Schema `s1` is subsumed by (is at least as restrictive as) `s2` under `spec` iff every
instance valid under `s1` is also valid under `s2`. -/
def SchemaSubsumes (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, ValidatesClosed spec s1 v → ValidatesClosed spec s2 v

/-- Evaluation of `s` on `v` terminates in `(reg, ctx)` (producing some `EvalOutcome`).
Holds automatically for any `Guarded reg ctx s` schema via `h.terminates v` (which gives `⟨_, h⟩`). -/
def Terminates (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) : Prop :=
  ∃ out : EvalOutcome, EvaluatesTo reg ctx s v out

theorem Terminates.of_guarded {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    (h : Guarded reg ctx s) : Terminates reg ctx s v := by
  rcases h.terminates v with ⟨out, hout⟩
  exact ⟨out, h.fuelBound v, hout⟩

/-- Boolean schemas (`true` / `false`) always terminate in 1 step. -/
theorem terminates_bool (reg : Registry) (ctx : EvalCtx) (b : Bool) (v : Value) :
    Terminates reg ctx (.bool b) v := by
  cases b with
  | true => exact ⟨_, 1, rfl⟩
  | false => exact ⟨_, 1, rfl⟩

namespace SchemaEquiv

theorem refl (spec : Specification) (s : Schema) : SchemaEquiv spec s s :=
  fun _ => Iff.rfl

theorem symm {spec : Specification} {s1 s2 : Schema} (h : SchemaEquiv spec s1 s2) :
    SchemaEquiv spec s2 s1 :=
  fun v => (h v).symm

theorem trans {spec : Specification} {s1 s2 s3 : Schema}
    (h12 : SchemaEquiv spec s1 s2) (h23 : SchemaEquiv spec s2 s3) :
    SchemaEquiv spec s1 s3 :=
  fun v => (h12 v).trans (h23 v)

theorem toSubsumes {spec : Specification} {s1 s2 : Schema} (h : SchemaEquiv spec s1 s2) :
    SchemaSubsumes spec s1 s2 :=
  fun v hv => (h v).mp hv

end SchemaEquiv

namespace SchemaSubsumes

theorem refl (spec : Specification) (s : Schema) : SchemaSubsumes spec s s :=
  fun _ hv => hv

theorem trans {spec : Specification} {s1 s2 s3 : Schema}
    (h12 : SchemaSubsumes spec s1 s2) (h23 : SchemaSubsumes spec s2 s3) :
    SchemaSubsumes spec s1 s3 :=
  fun v hv => h23 v (h12 v hv)

theorem antisymm_equiv {spec : Specification} {s1 s2 : Schema}
    (h12 : SchemaSubsumes spec s1 s2) (h21 : SchemaSubsumes spec s2 s1) :
    SchemaEquiv spec s1 s2 :=
  fun v => ⟨h12 v, h21 v⟩

/-- Every schema is subsumed by `Schema.bool true`. -/
theorem top (spec : Specification) (s : Schema) : SchemaSubsumes spec s (.bool true) :=
  fun v _ => validates_bool_true _ _ v

/-- `Schema.bool false` is subsumed by every schema. -/
theorem bot (spec : Specification) (s : Schema) : SchemaSubsumes spec (.bool false) s :=
  fun v hf => absurd hf (not_validates_bool_false _ _ v)

end SchemaSubsumes

/-! ### 2. Convenience Schema Constructors & Fast-Eval Bridge -/

/-- Construct `{"not": s}`. -/
def mkNot (s : Schema) : Schema := .obj { «not» := some s }
/-- Construct `{"allOf": ss}`. -/
def mkAllOf (ss : List Schema) : Schema := .obj { allOf := some ss }
/-- Construct `{"anyOf": ss}`. -/
def mkAnyOf (ss : List Schema) : Schema := .obj { anyOf := some ss }
/-- Construct `{"oneOf": ss}`. -/
def mkOneOf (ss : List Schema) : Schema := .obj { oneOf := some ss }
/-- Construct `{"if": i, "then": t, "else": e}`. -/
def mkIfThenElse (i : Schema) (t e : Option Schema) : Schema :=
  .obj { «if» := some i, «then» := t, «else» := e }
/-- Construct `{"type": [t]}`. -/
def mkType (t : SimpleType) : Schema := .obj { «type» := some [t] }
/-- Construct `{"type": ts}`. -/
def mkTypes (ts : List SimpleType) : Schema := .obj { «type» := some ts }
/-- Construct `{"minimum": d}`. -/
def mkMin (d : Decimal) : Schema := .obj { minimum := some d }
/-- Construct `{"exclusiveMinimum": d}`. -/
def mkExclMin (d : Decimal) : Schema := .obj { exclusiveMinimum := some d }
/-- Construct `{"maximum": d}`. -/
def mkMax (d : Decimal) : Schema := .obj { maximum := some d }
/-- Construct `{"exclusiveMaximum": d}`. -/
def mkExclMax (d : Decimal) : Schema := .obj { exclusiveMaximum := some d }
/-- Construct `{"const": c}`. -/
def mkConst (c : Value) : Schema := .obj { «const» := some c }
/-- Construct `{"enum": es}`. -/
def mkEnum (es : List Value) : Schema := .obj { «enum» := some es }
/-- Construct `{"minLength": n}`. -/
def mkMinLength (n : Nat) : Schema := .obj { minLength := some n }
/-- Construct `{"maxLength": n}`. -/
def mkMaxLength (n : Nat) : Schema := .obj { maxLength := some n }
/-- Construct `{"minItems": n}`. -/
def mkMinItems (n : Nat) : Schema := .obj { minItems := some n }
/-- Construct `{"maxItems": n}`. -/
def mkMaxItems (n : Nat) : Schema := .obj { maxItems := some n }
/-- Construct `{"minProperties": n}`. -/
def mkMinProperties (n : Nat) : Schema := .obj { minProperties := some n }
/-- Construct `{"maxProperties": n}`. -/
def mkMaxProperties (n : Nat) : Schema := .obj { maxProperties := some n }
/-- Construct `{"required": ks}`. -/
def mkRequired (ks : List String) : Schema := .obj { required := some ks }
/-- Construct `{"multipleOf": d}`. -/
def mkMultipleOf (d : Decimal) : Schema := .obj { multipleOf := some d }

private theorem evalFastNoAnnot_bool' (vocabs : Vocabularies) (b : Bool) (v : Value) :
    evalFastNoAnnot vocabs (.bool b) v = b := by
  rw [evalFastNoAnnot.eq_def]

private theorem evalValidationFast_empty (vocabs : Vocabularies) (v : Value) :
    evalValidationFast vocabs ({} : SchemaObj) v = true := by
  rw [evalValidationFast_eq]
  unfold evalValidationB
  cases vocabs.validation <;> simp [optBool]

private theorem evalFast_mkAllOf {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (ss : List Schema) (v : Value) :
    evalFastNoAnnot vocabs (mkAllOf ss) v = ss.all (evalFastNoAnnot vocabs · v) := by
  unfold mkAllOf
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs { allOf := some ss } v = true := by
    unfold evalValidationB; cases vocabs.validation <;> simp [optBool]
  rw [hval]
  cases v <;> simp [ha]

private theorem mkAllOf_mayNeed {ss : List Schema} (h : ∀ s ∈ ss, s.mayNeedAnnotations = false) :
    (mkAllOf ss).mayNeedAnnotations = false := by
  have hl : Schema.listMayNeed ss = false := by
    induction ss with
    | nil => rfl
    | cons x rest ih =>
      simp [Schema.listMayNeed, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  simp [mkAllOf, Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, Schema.optMayNeed,
    Schema.optListMayNeed, Schema.optAssocMayNeed, hl]

private theorem mkAllOf_noVocab {ss : List Schema} (h : ∀ s ∈ ss, noVocabSwitch s = true) :
    noVocabSwitch (mkAllOf ss) = true := by
  rw [mkAllOf, noVocabSwitch_obj_unfold]; simp [noSubVocabSwitch, optBool, List.all_eq_true.mpr h]

/-- Bridge theorem: prove `SchemaEquiv` from equality of `evalFastNoAnnot`. -/
theorem schemaEquiv_of_evalFast {spec : Specification} {s1 s2 : Schema}
    (hno1 : s1.mayNeedAnnotations = false) (hns1 : noSubVocabSwitch s1 = true)
    (hno2 : s2.mayNeedAnnotations = false) (hns2 : noSubVocabSwitch s2 = true)
    (heq : ∀ v, evalFastNoAnnot spec.vocabularies s1 v = evalFastNoAnnot spec.vocabularies s2 v) :
    SchemaEquiv spec s1 s2 := by
  intro v
  rw [← evalFastNoAnnot_iff_validatesClosed spec s1 v hno1 hns1,
      ← evalFastNoAnnot_iff_validatesClosed spec s2 v hno2 hns2, heq v]

/-- Bridge theorem: prove `SchemaSubsumes` from implication of `evalFastNoAnnot`. -/
theorem schemaSubsumes_of_evalFast {spec : Specification} {s1 s2 : Schema}
    (hno1 : s1.mayNeedAnnotations = false) (hns1 : noSubVocabSwitch s1 = true)
    (hno2 : s2.mayNeedAnnotations = false) (hns2 : noSubVocabSwitch s2 = true)
    (himp : ∀ v, evalFastNoAnnot spec.vocabularies s1 v = true → evalFastNoAnnot spec.vocabularies s2 v = true) :
    SchemaSubsumes spec s1 s2 := by
  intro v hv
  rw [← evalFastNoAnnot_iff_validatesClosed spec s1 v hno1 hns1] at hv
  rw [← evalFastNoAnnot_iff_validatesClosed spec s2 v hno2 hns2]
  exact himp v hv

/-! ### 3. Full-Spec `Validates reg ctx` Combinator & Conditional Laws -/

private theorem enterSubschema_of_noRootId (reg : Registry) (ctx : EvalCtx) (kws : List String)
    {s : Schema} (hn : s.noRootId = true) :
    ctx.enterSubschema reg kws s = { ctx with schemaPointer := kws.foldl JsonPointer.push ctx.schemaPointer } := by
  unfold EvalCtx.enterSubschema
  cases s with
  | bool _ => rfl
  | obj o =>
    simp only [Schema.noRootId] at hn
    cases hid : o.id with
    | none => simp [hid]
    | some idStr =>
      simp only [hid] at hn
      simp [hid, hn]

/-- Any schema with `s.noRootId = true` preserves semantic evaluation context across `enterSubschema`. -/
theorem sameSemCtx_enterSubschema_of_noRootId (reg : Registry) (ctx : EvalCtx) (kws : List String)
    {s : Schema} (hn : s.noRootId = true) :
    SameSemCtx (ctx.enterSubschema reg kws s) ctx := by
  rw [enterSubschema_of_noRootId reg ctx kws hn]
  exact sameSemCtx_withPtr ctx _

/-- Any schema object declaring a root `$id` resolving to `ctx.baseUri` (without changing `ctx.spec`
or `ctx.dynamicScope`, e.g. under `singletonCtx uri spec`) preserves `SameSemCtx` across
`enterSubschema` — enabling 1-line `TotalSchema.ofGuardedSameCtx` / `TotalSchemaQuot.ofGuardedSameCtx`
construction on root-`$id` schemas! -/
theorem sameSemCtx_enterSubschema_of_matching_id (reg : Registry) (ctx : EvalCtx) (kws : List String)
    {o : SchemaObj} {idStr : String}
    (hid : o.id = some idStr)
    (hres : Url.RFC3986.stripFragment (Url.RFC3986.resolve ctx.baseUri idStr) = ctx.baseUri)
    (hspec : reg.resolveSpecification ctx.spec o.schemaUri = ctx.spec)
    (hpush : ctx.dynamicScope.push ctx.baseUri ctx.spec = ctx.dynamicScope) :
    SameSemCtx (ctx.enterSubschema reg kws (.obj o)) ctx := by
  unfold EvalCtx.enterSubschema
  dsimp only
  rw [hid]
  by_cases hemp : (Url.RFC3986.stripFragment idStr).isEmpty = true
  · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact sameSemCtx_withPtr ctx _
  · simp only [hemp, Bool.not_false, ↓reduceIte, hres, hspec, hpush]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Contexts agreeing on all semantic fields validate the exact same JSON instances. -/
theorem validates_of_sameSemCtx (reg : Registry) {c1 c2 : EvalCtx}
    (h : SameSemCtx c1 c2) (s : Schema) (v : Value) :
    Validates reg c1 s v ↔ Validates reg c2 s v := by
  constructor
  · rintro ⟨o1, ⟨n, hok⟩, hv1⟩
    obtain ⟨o2, hok2, hveq, _⟩ := evalFuel_sameSemCtx reg n c1 c2 s v o1 h hok
    exact ⟨o2, ⟨n, hok2⟩, hveq.symm.trans hv1⟩
  · rintro ⟨o2, ⟨n, hok⟩, hv2⟩
    obtain ⟨o1, hok1, hveq, _⟩ := evalFuel_sameSemCtx reg n c2 c1 s v o2 (sameSemCtx_symm h) hok
    exact ⟨o1, ⟨n, hok1⟩, hveq.symm.trans hv2⟩

private theorem validates_enterSubschema_of_noRootId (reg : Registry) (ctx : EvalCtx)
    (kws : List String) {s : Schema} (hn : s.noRootId = true) (v : Value) :
    Validates reg (ctx.enterSubschema reg kws s) s v ↔ Validates reg ctx s v :=
  validates_of_sameSemCtx reg (sameSemCtx_enterSubschema_of_noRootId reg ctx kws hn) s v

private theorem eval_enterSubschema_transfer_sem (reg : Registry) (ctx : EvalCtx)
    (kws : List String) {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    (v : Value) {out : EvalOutcome} (he : EvaluatesTo reg ctx s v out) :
    ∃ out', EvaluatesTo reg (ctx.enterSubschema reg kws s) s v out' ∧ out'.valid = out.valid := by
  have hk : SameSemCtx ctx (ctx.enterSubschema reg kws s) :=
    sameSemCtx_trans (sameSemCtx_symm hsem) (sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx) [] kws s)
  rcases he with ⟨n, hn'⟩
  rcases evalFuel_sameSemCtx reg n ctx _ s v out hk hn' with ⟨out', hok', hveq, _⟩
  exact ⟨out', ⟨n, hok'⟩, hveq.symm⟩

private theorem eval_enterSubschema_transfer (reg : Registry) (ctx : EvalCtx)
    (kws : List String) {s : Schema} (hn : s.noRootId = true) (v : Value) {out : EvalOutcome}
    (he : EvaluatesTo reg ctx s v out) :
    ∃ out', EvaluatesTo reg (ctx.enterSubschema reg kws s) s v out' ∧ out'.valid = out.valid :=
  eval_enterSubschema_transfer_sem reg ctx kws (sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn) v he

private theorem stepResult_map_ok' {α β : Type} {f : α → β} {r : StepResult α} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | outOfFuel => cases h
  | err _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

private theorem stepResult_bind_ok' {α β : Type} {r : StepResult α} {f : α → StepResult β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | outOfFuel => cases h
  | err _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem evalFuel_mkNot_step (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) (v : Value) :
    evalFuel reg (k + 1) ctx (mkNot s) v =
      (evalFuel reg k (ctx.enterSubschema reg ["not"] s) s v).map fun res =>
        if !res.valid then EvalOutcome.pass (collectDirectAnnotations ctx { «not» := some s } v)
        else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                 keyword := "not", message := "instance unexpectedly matched 'not' subschema" }] := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { «not» := some s } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  simp only [evalFuel, evalNode, mkNot, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ a, evalRefStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalAllOfStep; simp [ha]
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalAnyOfStep; simp [ha]
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalOneOfStep; simp [ha]
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalIfThenElseStep; simp [ha]
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalDependentSchemasStep; simp [ha]
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalPrefixItemsStep; simp [ha]
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalItemsStep; simp [ha]
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalContainsStep; simp [ha]
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalPropertiesStep; simp [ha]
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalPatternPropertiesStep; simp [ha]
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalAdditionalPropertiesStep; simp [ha]
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalPropertyNamesStep; simp [ha]
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx { «not» := some s } v a = .ok a := fun a => by
    unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp only [h1, h2, h3, h4, h5, StepResult.bind, evalNotStep, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases evalFuel reg k (ctx.enterSubschema reg ["not"] s) s v with
  | outOfFuel => rfl
  | err msg => rfl
  | ok res =>
    simp only [StepResult.map]
    cases res.valid with
    | true => simp [h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addError]
    | false => simp [h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

/--
**Headline Full-Spec Double Negation Theorem**:
For *any* registry, *any* evaluation context with `applicator = true`, *any* schema `s` with
no root `$id` (`s.noRootId = true`), and *any* JSON value `v` — **even if `s` uses `$ref`,
`$dynamicRef`, `unevaluatedProperties`, `unevaluatedItems`, or recursion, and with NO
termination or annotation-elision assumption**:
```
Validates reg ctx { "not": { "not": s } } v ↔ Validates reg ctx s v
```
-/
theorem validates_not_not_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) (v : Value) :
    Validates reg ctx (mkNot (mkNot s)) v ↔ Validates reg ctx s v := by
  have hnNot : (mkNot s).noRootId = true := rfl
  have ha1 : (ctx.enterSubschema reg ["not"] (mkNot s)).spec.vocabularies.applicator = true := by
    rw [enterSubschema_of_noRootId reg ctx ["not"] hnNot]; exact ha
  constructor
  · rintro ⟨out, ⟨n, hok⟩, hv⟩
    cases n with
    | zero => cases hok
    | succ m =>
      rw [evalFuel_mkNot_step reg m ctx ha (mkNot s) v] at hok
      rcases stepResult_map_ok' hok with ⟨r1, hr1, hout⟩
      cases m with
      | zero => cases hr1
      | succ k =>
        rw [evalFuel_mkNot_step reg k _ ha1 s v] at hr1
        rcases stepResult_map_ok' hr1 with ⟨r2, hr2, hr1eq⟩
        have hr2v : r2.valid = true := by
          subst hout; subst hr1eq
          cases h : r2.valid with
          | true => rfl
          | false => simp [h, EvalOutcome.pass, EvalOutcome.fail] at hv
        have hv2 : Validates reg ((ctx.enterSubschema reg ["not"] (mkNot s)).enterSubschema reg ["not"] s) s v :=
          ⟨r2, ⟨k, hr2⟩, hr2v⟩
        rw [validates_enterSubschema_of_noRootId reg _ ["not"] hn,
            enterSubschema_of_noRootId reg ctx ["not"] hnNot] at hv2
        exact (validates_schemaPointer_irrel reg ctx _ s v).mp hv2
  · rintro ⟨r, hr, hrv⟩
    have hctx2 : (ctx.enterSubschema reg ["not"] (mkNot s)).enterSubschema reg ["not"] s =
        { ctx with schemaPointer := ["not"].foldl JsonPointer.push (["not"].foldl JsonPointer.push ctx.schemaPointer) } := by
      rw [enterSubschema_of_noRootId reg ctx ["not"] hnNot, enterSubschema_of_noRootId reg _ ["not"] hn]
    rcases hr with ⟨k, hrk⟩
    rcases evalFuel_sameSemCtx reg k ctx
        { ctx with schemaPointer := ["not"].foldl JsonPointer.push (["not"].foldl JsonPointer.push ctx.schemaPointer) } s v r
        ⟨rfl, rfl, rfl, rfl⟩ hrk with ⟨r2, hr2, hr2v, _⟩
    rw [← hctx2] at hr2
    have h2 : r2.valid = true := by rw [← hr2v, hrv]
    have hstep : evalFuel reg (k + 2) ctx (mkNot (mkNot s)) v =
        .ok (EvalOutcome.pass (collectDirectAnnotations ctx { «not» := some (mkNot s) } v)) := by
      rw [evalFuel_mkNot_step reg (k + 1) ctx ha (mkNot s) v,
          evalFuel_mkNot_step reg k _ ha1 s v, hr2]
      simp [h2, StepResult.map, EvalOutcome.pass, EvalOutcome.fail]
    exact ⟨_, ⟨k + 2, hstep⟩, rfl⟩

/-- **Full-Spec Negation Theorem (generalized to `SameSemCtx`)**: holds even for schemas with a
root `$id` matching `ctx` (strictly more general than `s.noRootId = true`). -/
theorem validates_not_iff_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) {v : Value}
    (ht : Terminates reg ctx s v) :
    Validates reg ctx (mkNot s) v ↔ ¬Validates reg ctx s v := by
  rcases ht with ⟨r0, hr0⟩
  rcases eval_enterSubschema_transfer_sem reg ctx ["not"] hsem v hr0 with ⟨r1, ⟨k, hr1⟩, hr1v⟩
  have hevNot : EvaluatesTo reg ctx (mkNot s) v
      (if !r1.valid then EvalOutcome.pass (collectDirectAnnotations ctx { «not» := some s } v)
       else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                keyword := "not", message := "instance unexpectedly matched 'not' subschema" }]) :=
    ⟨k + 1, by rw [evalFuel_mkNot_step reg k ctx ha s v, hr1]; rfl⟩
  rw [← evaluatesTo_valid_iff_validates hevNot, ← evaluatesTo_valid_iff_validates hr0, ← hr1v]
  cases r1.valid <;> simp [EvalOutcome.pass, EvalOutcome.fail]

/-- **Full-Spec Negation Theorem**: for any terminating `noRootId` schema `s`
(including schemas with `$ref`, `$dynamicRef`, `unevaluated*`, or guarded recursion),
`Validates reg ctx { "not": s } v ↔ ¬Validates reg ctx s v`. -/
theorem validates_not_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) {v : Value}
    (ht : Terminates reg ctx s v) :
    Validates reg ctx (mkNot s) v ↔ ¬Validates reg ctx s v :=
  validates_not_iff_of_sameSemCtx reg ctx ha (sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn) ht

private theorem evalFuel_mkAllOf_step (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    evalFuel reg (k + 1) ctx (mkAllOf ss) v =
      (foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
          if res.valid then (ok, an ++ res.annotations, er)
          else (false, an, er ++ res.errors)) 0 (true, [], []) ss).map fun (okAll, aAll, eAll) =>
        if okAll then EvalOutcome.pass (aAll ++ collectDirectAnnotations ctx { allOf := some ss } v)
        else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                 keyword := "allOf", message := "instance failed allOf", causes := eAll }] := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { allOf := some ss } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  simp only [evalFuel, evalNode, mkAllOf, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ a, evalRefStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalAnyOfStep; simp [ha]
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalOneOfStep; simp [ha]
  have h6 : ∀ a, evalNotStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalNotStep; simp [ha]
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalIfThenElseStep; simp [ha]
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalDependentSchemasStep; simp [ha]
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalPrefixItemsStep; simp [ha]
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalItemsStep; simp [ha]
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalContainsStep; simp [ha]
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertiesStep; simp [ha]
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalPatternPropertiesStep; simp [ha]
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalAdditionalPropertiesStep; simp [ha]
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertyNamesStep; simp [ha]
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx { allOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp only [h1, h2, StepResult.bind, evalAllOfStep, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases foldStepIdx (fun (ok, an, er) i sub =>
    (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
      if res.valid then (ok, an ++ res.annotations, er)
      else (false, an, er ++ res.errors)) 0 (true, [], []) ss with
  | outOfFuel => rfl
  | err _ => rfl
  | ok st =>
    rcases st with ⟨okAll, aAll, eAll⟩
    simp only [StepResult.map]
    cases okAll with
    | true => simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addAnnots]
    | false => simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addError]

private theorem evalFuel_mkAnyOf_step (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    evalFuel reg (k + 1) ctx (mkAnyOf ss) v =
      (foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
          if res.valid then (true, an ++ res.annotations, er)
          else (ok, an, er ++ res.errors)) 0 (false, [], []) ss).map fun (okAny, aAny, eAny) =>
        if okAny then EvalOutcome.pass (aAny ++ collectDirectAnnotations ctx { anyOf := some ss } v)
        else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                 keyword := "anyOf", message := "instance did not match any branch in anyOf", causes := eAny }] := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { anyOf := some ss } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  simp only [evalFuel, evalNode, mkAnyOf, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ a, evalRefStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalAllOfStep; simp [ha]
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalOneOfStep; simp [ha]
  have h6 : ∀ a, evalNotStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalNotStep; simp [ha]
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalIfThenElseStep; simp [ha]
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalDependentSchemasStep; simp [ha]
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalPrefixItemsStep; simp [ha]
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalItemsStep; simp [ha]
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalContainsStep; simp [ha]
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertiesStep; simp [ha]
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalPatternPropertiesStep; simp [ha]
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalAdditionalPropertiesStep; simp [ha]
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertyNamesStep; simp [ha]
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx { anyOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp only [h1, h2, h3, StepResult.bind, evalAnyOfStep, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases foldStepIdx (fun (ok, an, er) i sub =>
    (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
      if res.valid then (true, an ++ res.annotations, er)
      else (ok, an, er ++ res.errors)) 0 (false, [], []) ss with
  | outOfFuel => rfl
  | err _ => rfl
  | ok st =>
    rcases st with ⟨okAny, aAny, eAny⟩
    simp only [StepResult.map]
    cases okAny with
    | true => simp [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addAnnots]
    | false => simp [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addError]

private theorem evalFuel_mkOneOf_step (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    evalFuel reg (k + 1) ctx (mkOneOf ss) v =
      (foldStepIdx (fun (cnt, an, er) i sub =>
        (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
          if res.valid then (cnt + 1, an ++ res.annotations, er)
          else (cnt, an, er ++ res.errors)) 0 (0, [], []) ss).map fun (cnt, aOne, eOne) =>
        if cnt == 1 then EvalOutcome.pass (aOne ++ collectDirectAnnotations ctx { oneOf := some ss } v)
        else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                 keyword := "oneOf", message := s!"expected exactly 1 matching branch in oneOf, got {cnt}", causes := eOne }] := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { oneOf := some ss } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  simp only [evalFuel, evalNode, mkOneOf, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ a, evalRefStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalAllOfStep; simp [ha]
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalAnyOfStep; simp [ha]
  have h6 : ∀ a, evalNotStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalNotStep; simp [ha]
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalIfThenElseStep; simp [ha]
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalDependentSchemasStep; simp [ha]
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalPrefixItemsStep; simp [ha]
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalItemsStep; simp [ha]
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalContainsStep; simp [ha]
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertiesStep; simp [ha]
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalPatternPropertiesStep; simp [ha]
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalAdditionalPropertiesStep; simp [ha]
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalPropertyNamesStep; simp [ha]
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx { oneOf := some ss } v a = .ok a := fun a => by
    unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp only [h1, h2, h3, h4, StepResult.bind, evalOneOfStep, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases foldStepIdx (fun (cnt, an, er) i sub =>
    (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
      if res.valid then (cnt + 1, an ++ res.annotations, er)
      else (cnt, an, er ++ res.errors)) 0 (0, [], []) ss with
  | outOfFuel => rfl
  | err _ => rfl
  | ok st =>
    rcases st with ⟨cnt, aOne, eOne⟩
    simp only [StepResult.map]
    cases (cnt == 1) with
    | true => simp [h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addAnnots]
    | false => simp [h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ObjAcc.addError]

/-- **Unconditional Full-Spec Singleton `allOf`**: `{ "allOf": [s] } ≡ s` for ANY `noRootId`
schema `s` (even with `$ref`, `$dynamicRef`, `unevaluated*`, or recursion; NO termination needed!). -/
theorem validates_allOf_singleton_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) (v : Value) :
    Validates reg ctx (mkAllOf [s]) v ↔ Validates reg ctx s v := by
  constructor
  · rintro ⟨out, ⟨n, hok⟩, hv⟩
    cases n with
    | zero => cases hok
    | succ k =>
      rw [evalFuel_mkAllOf_step reg k ctx ha [s] v] at hok
      simp only [foldStepIdx] at hok
      rcases stepResult_map_ok' hok with ⟨⟨okAll, aAll, eAll⟩, hst, hout⟩
      rcases stepResult_bind_ok' hst with ⟨mid, hmid, hnil⟩
      rcases stepResult_map_ok' hmid with ⟨r, hr, rfl⟩
      have hrv : r.valid = true := by
        cases h : r.valid with
        | true => rfl
        | false =>
          simp only [h, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq, Prod.mk.injEq] at hnil
          rcases hnil with ⟨rfl, rfl, rfl⟩
          subst hout; simp [EvalOutcome.fail] at hv
      exact (validates_enterSubschema_of_noRootId reg ctx ["allOf", toString 0] hn v).mp ⟨r, ⟨k, hr⟩, hrv⟩
  · intro hv
    rcases (validates_enterSubschema_of_noRootId reg ctx ["allOf", Nat.repr 0] hn v).mpr hv with ⟨r, ⟨k, hr⟩, hrv⟩
    have hstep : evalFuel reg (k + 1) ctx (mkAllOf [s]) v =
        .ok (EvalOutcome.pass (r.annotations ++ collectDirectAnnotations ctx { allOf := some [s] } v)) := by
      rw [evalFuel_mkAllOf_step reg k ctx ha [s] v]
      simp [foldStepIdx, hr, hrv, StepResult.map, StepResult.bind]
    exact ⟨_, ⟨k + 1, hstep⟩, rfl⟩

/-- **Unconditional Full-Spec Singleton `anyOf`**: `{ "anyOf": [s] } ≡ s` for ANY `noRootId`
schema `s` (even with `$ref`, `$dynamicRef`, `unevaluated*`, or recursion; NO termination needed!). -/
theorem validates_anyOf_singleton_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) (v : Value) :
    Validates reg ctx (mkAnyOf [s]) v ↔ Validates reg ctx s v := by
  constructor
  · rintro ⟨out, ⟨n, hok⟩, hv⟩
    cases n with
    | zero => cases hok
    | succ k =>
      rw [evalFuel_mkAnyOf_step reg k ctx ha [s] v] at hok
      simp only [foldStepIdx] at hok
      rcases stepResult_map_ok' hok with ⟨⟨okAny, aAny, eAny⟩, hst, hout⟩
      rcases stepResult_bind_ok' hst with ⟨mid, hmid, hnil⟩
      rcases stepResult_map_ok' hmid with ⟨r, hr, rfl⟩
      have hrv : r.valid = true := by
        cases h : r.valid with
        | true => rfl
        | false =>
          simp only [h, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq, Prod.mk.injEq] at hnil
          rcases hnil with ⟨rfl, rfl, rfl⟩
          subst hout; simp [EvalOutcome.fail] at hv
      exact (validates_enterSubschema_of_noRootId reg ctx ["anyOf", toString 0] hn v).mp ⟨r, ⟨k, hr⟩, hrv⟩
  · intro hv
    rcases (validates_enterSubschema_of_noRootId reg ctx ["anyOf", Nat.repr 0] hn v).mpr hv with ⟨r, ⟨k, hr⟩, hrv⟩
    have hstep : evalFuel reg (k + 1) ctx (mkAnyOf [s]) v =
        .ok (EvalOutcome.pass (r.annotations ++ collectDirectAnnotations ctx { anyOf := some [s] } v)) := by
      rw [evalFuel_mkAnyOf_step reg k ctx ha [s] v]
      simp [foldStepIdx, hr, hrv, StepResult.map, StepResult.bind]
    exact ⟨_, ⟨k + 1, hstep⟩, rfl⟩

/-- **Unconditional Full-Spec Singleton `oneOf`**: `{ "oneOf": [s] } ≡ s` for ANY `noRootId`
schema `s` (even with `$ref`, `$dynamicRef`, `unevaluated*`, or recursion; NO termination needed!). -/
theorem validates_oneOf_singleton_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) (v : Value) :
    Validates reg ctx (mkOneOf [s]) v ↔ Validates reg ctx s v := by
  constructor
  · rintro ⟨out, ⟨n, hok⟩, hv⟩
    cases n with
    | zero => cases hok
    | succ k =>
      rw [evalFuel_mkOneOf_step reg k ctx ha [s] v] at hok
      simp only [foldStepIdx] at hok
      rcases stepResult_map_ok' hok with ⟨⟨cnt, aOne, eOne⟩, hst, hout⟩
      rcases stepResult_bind_ok' hst with ⟨mid, hmid, hnil⟩
      rcases stepResult_map_ok' hmid with ⟨r, hr, rfl⟩
      have hrv : r.valid = true := by
        cases h : r.valid with
        | true => rfl
        | false =>
          simp only [h, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq, Prod.mk.injEq] at hnil
          rcases hnil with ⟨rfl, rfl, rfl⟩
          subst hout; simp [EvalOutcome.fail] at hv
      exact (validates_enterSubschema_of_noRootId reg ctx ["oneOf", toString 0] hn v).mp ⟨r, ⟨k, hr⟩, hrv⟩
  · intro hv
    rcases (validates_enterSubschema_of_noRootId reg ctx ["oneOf", Nat.repr 0] hn v).mpr hv with ⟨r, ⟨k, hr⟩, hrv⟩
    have hstep : evalFuel reg (k + 1) ctx (mkOneOf [s]) v =
        .ok (EvalOutcome.pass (r.annotations ++ collectDirectAnnotations ctx { oneOf := some [s] } v)) := by
      rw [evalFuel_mkOneOf_step reg k ctx ha [s] v]
      simp [foldStepIdx, hr, hrv, StepResult.map, StepResult.bind]
    exact ⟨_, ⟨k + 1, hstep⟩, rfl⟩

-- Uniform fuel-bounding helper for arbitrary finite lists of terminating `SameSemCtx` subschemas
private theorem exists_uniform_fuel_list (reg : Registry) (ctx : EvalCtx) (kw : String) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat),
      (∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx) →
      (∀ s ∈ ss, Terminates reg ctx s v) →
      ∃ K : Nat, ∀ (j : Nat) (s : Schema) (hj : j < ss.length),
        ss[j] = s → ∃ r, evalFuel reg K (ctx.enterSubschema reg [kw, toString (idx + j)] s) s v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx s v) := by
  intro ss
  induction ss with
  | nil =>
    intro idx _ _
    exact ⟨0, fun j _ hj _ => absurd hj (Nat.not_lt_zero j)⟩
  | cons x rest ih =>
    intro idx hsem ht
    have hsemx := hsem x List.mem_cons_self
    rcases ht x List.mem_cons_self with ⟨r0, hr0⟩
    rcases eval_enterSubschema_transfer_sem reg ctx [kw, toString idx] hsemx v hr0 with ⟨rx, ⟨kx, hrx⟩, hrxv⟩
    rcases ih (idx + 1) (fun y hy => hsem y (List.mem_cons_of_mem _ hy))
        (fun y hy => ht y (List.mem_cons_of_mem _ hy)) with ⟨Kr, hKr⟩
    refine ⟨max kx Kr, fun j s hj hget => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hget; subst hget
      have hmono := evalFuel_mono reg (Nat.le_max_left kx Kr) (ctx.enterSubschema reg [kw, toString idx] x) x v
      rw [hrx] at hmono
      simp only [StepRefines] at hmono
      refine ⟨rx, by simpa using hmono, ?_⟩
      rw [hrxv, evaluatesTo_valid_iff_validates hr0]
    | succ j' =>
      simp only [List.getElem_cons_succ] at hget
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      rcases hKr j' s hj' hget with ⟨rs, hrs, hiff⟩
      have hidx : idx + (j' + 1) = (idx + 1) + j' := by omega
      rw [hidx]
      have hmono := evalFuel_mono reg (Nat.le_max_right kx Kr) (ctx.enterSubschema reg [kw, toString ((idx + 1) + j')] s) s v
      rw [hrs] at hmono
      exact ⟨rs, hmono, hiff⟩

private theorem foldAllOf_run (reg : Registry) (ctx : EvalCtx) (K : Nat) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat) (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ (j : Nat) (hj : j < ss.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["allOf", toString (idx + j)] ss[j]) ss[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx ss[j] v)) →
      ∃ st, foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg K (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
          if res.valid then (ok, an ++ res.annotations, er)
          else (false, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st ∧
        (st.1 = true ↔ ok0 = true ∧ ∀ s ∈ ss, Validates reg ctx s v) := by
  intro ss
  induction ss with
  | nil =>
    intro idx ok0 an0 er0 _
    exact ⟨(ok0, an0, er0), rfl, by simp⟩
  | cons x rest ih =>
    intro idx ok0 an0 er0 hall
    rcases hall 0 (Nat.zero_lt_succ _) with ⟨rx, hrx, hiffx⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at hrx hiffx
    have hrest : ∀ (j : Nat) (hj : j < rest.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["allOf", toString (idx + 1 + j)] rest[j]) rest[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx rest[j] v) := by
      intro j hj
      have h := hall (j + 1) (Nat.succ_lt_succ hj)
      have hidx : idx + (j + 1) = idx + 1 + j := by omega
      simpa [hidx] using h
    simp only [foldStepIdx, hrx, StepResult.map, StepResult.bind]
    cases hvx : rx.valid with
    | true =>
      simp only [↓reduceIte]
      rcases ih (idx + 1) ok0 (an0 ++ rx.annotations) er0 hrest with ⟨st, hst, hiff⟩
      refine ⟨st, hst, ?_⟩
      rw [hiff]
      have hvx' : Validates reg ctx x v := hiffx.mp hvx
      simp [hvx']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (idx + 1) false an0 (er0 ++ rx.errors) hrest with ⟨st, hst, hiff⟩
      refine ⟨st, hst, ?_⟩
      rw [hiff]
      have hnvx : ¬Validates reg ctx x v := fun hv => by have := hiffx.mpr hv; rw [hvx] at this; cases this
      simp [hnvx]

/-- **Full-Spec N-ary `allOf` Theorem (generalized to `SameSemCtx`)**. -/
theorem validates_allOf_iff_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkAllOf ss) v ↔ ∀ s ∈ ss, Validates reg ctx s v := by
  rcases exists_uniform_fuel_list reg ctx "allOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldAllOf_run reg ctx K v ss 0 true [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨okAll, aAll, eAll⟩, hfold, hiff⟩
  have hev : EvaluatesTo reg ctx (mkAllOf ss) v
      (if okAll then EvalOutcome.pass (aAll ++ collectDirectAnnotations ctx { allOf := some ss } v)
       else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                keyword := "allOf", message := "instance failed allOf", causes := eAll }]) :=
    ⟨K + 1, by rw [evalFuel_mkAllOf_step reg K ctx ha ss v, hfold]; rfl⟩
  rw [← evaluatesTo_valid_iff_validates hev]
  have hval : (if okAll = true then EvalOutcome.pass (aAll ++ collectDirectAnnotations ctx { allOf := some ss } v)
      else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                               keyword := "allOf", message := "instance failed allOf", causes := eAll }]).valid = okAll := by
    cases okAll <;> rfl
  rw [hval]
  simpa using hiff

/-- **Full-Spec N-ary `allOf` Theorem**: for any list of terminating `noRootId` schemas `ss`
(works even with `$ref`, `$dynamicRef`, `unevaluated*`, and guarded recursion!). -/
theorem validates_allOf_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkAllOf ss) v ↔ ∀ s ∈ ss, Validates reg ctx s v :=
  validates_allOf_iff_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

theorem terminates_mkAllOf_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkAllOf ss) v := by
  rcases exists_uniform_fuel_list reg ctx "allOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldAllOf_run reg ctx K v ss 0 true [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨okAll, aAll, eAll⟩, hfold, _⟩
  exact ⟨_, K + 1, by rw [evalFuel_mkAllOf_step reg K ctx ha ss v, hfold]; rfl⟩

theorem terminates_mkAllOf (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkAllOf ss) v :=
  terminates_mkAllOf_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

private theorem foldAnyOf_run (reg : Registry) (ctx : EvalCtx) (K : Nat) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat) (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ (j : Nat) (hj : j < ss.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["anyOf", toString (idx + j)] ss[j]) ss[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx ss[j] v)) →
      ∃ st, foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg K (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
          if res.valid then (true, an ++ res.annotations, er)
          else (ok, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st ∧
        (st.1 = true ↔ ok0 = true ∨ ∃ s ∈ ss, Validates reg ctx s v) := by
  intro ss
  induction ss with
  | nil =>
    intro idx ok0 an0 er0 _
    exact ⟨(ok0, an0, er0), rfl, by simp⟩
  | cons x rest ih =>
    intro idx ok0 an0 er0 hall
    rcases hall 0 (Nat.zero_lt_succ _) with ⟨rx, hrx, hiffx⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at hrx hiffx
    have hrest : ∀ (j : Nat) (hj : j < rest.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["anyOf", toString (idx + 1 + j)] rest[j]) rest[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx rest[j] v) := by
      intro j hj
      have h := hall (j + 1) (Nat.succ_lt_succ hj)
      have hidx : idx + (j + 1) = idx + 1 + j := by omega
      simpa [hidx] using h
    simp only [foldStepIdx, hrx, StepResult.map, StepResult.bind]
    cases hvx : rx.valid with
    | true =>
      simp only [↓reduceIte]
      rcases ih (idx + 1) true (an0 ++ rx.annotations) er0 hrest with ⟨st, hst, hiff⟩
      refine ⟨st, hst, ?_⟩
      rw [hiff]
      have hvx' : Validates reg ctx x v := hiffx.mp hvx
      simp [hvx']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (idx + 1) ok0 an0 (er0 ++ rx.errors) hrest with ⟨st, hst, hiff⟩
      refine ⟨st, hst, ?_⟩
      rw [hiff]
      have hnvx : ¬Validates reg ctx x v := fun hv => by have := hiffx.mpr hv; rw [hvx] at this; cases this
      simp [hnvx]

/-- **Full-Spec N-ary `anyOf` Theorem (generalized to `SameSemCtx`)**. -/
theorem validates_anyOf_iff_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkAnyOf ss) v ↔ ∃ s ∈ ss, Validates reg ctx s v := by
  rcases exists_uniform_fuel_list reg ctx "anyOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldAnyOf_run reg ctx K v ss 0 false [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨okAny, aAny, eAny⟩, hfold, hiff⟩
  have hev : EvaluatesTo reg ctx (mkAnyOf ss) v
      (if okAny then EvalOutcome.pass (aAny ++ collectDirectAnnotations ctx { anyOf := some ss } v)
       else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                keyword := "anyOf", message := "instance did not match any branch in anyOf", causes := eAny }]) :=
    ⟨K + 1, by rw [evalFuel_mkAnyOf_step reg K ctx ha ss v, hfold]; rfl⟩
  rw [← evaluatesTo_valid_iff_validates hev]
  have hval : (if okAny = true then EvalOutcome.pass (aAny ++ collectDirectAnnotations ctx { anyOf := some ss } v)
      else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                               keyword := "anyOf", message := "instance did not match any branch in anyOf", causes := eAny }]).valid = okAny := by
    cases okAny <;> rfl
  rw [hval]
  simpa using hiff

/-- **Full-Spec N-ary `anyOf` Theorem**: for any list of terminating `noRootId` schemas `ss`. -/
theorem validates_anyOf_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkAnyOf ss) v ↔ ∃ s ∈ ss, Validates reg ctx s v :=
  validates_anyOf_iff_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

theorem terminates_mkAnyOf_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkAnyOf ss) v := by
  rcases exists_uniform_fuel_list reg ctx "anyOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldAnyOf_run reg ctx K v ss 0 false [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨okAny, aAny, eAny⟩, hfold, _⟩
  exact ⟨_, K + 1, by rw [evalFuel_mkAnyOf_step reg K ctx ha ss v, hfold]; rfl⟩

theorem terminates_mkAnyOf (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkAnyOf ss) v :=
  terminates_mkAnyOf_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

/-- Classical boolean indicator of `Validates reg ctx s v` (used in `validates_oneOf_iff_count`). -/
noncomputable def validatesBool (reg : Registry) (ctx : EvalCtx) (v : Value) (s : Schema) : Bool :=
  @decide (Validates reg ctx s v) (Classical.propDecidable _)

@[simp] theorem validatesBool_eq_true (reg : Registry) (ctx : EvalCtx) (v : Value) (s : Schema) :
    validatesBool reg ctx v s = true ↔ Validates reg ctx s v := by
  unfold validatesBool
  exact @decide_eq_true_iff (Validates reg ctx s v) (Classical.propDecidable _)

@[simp] theorem validatesBool_eq_false (reg : Registry) (ctx : EvalCtx) (v : Value) (s : Schema) :
    validatesBool reg ctx v s = false ↔ ¬Validates reg ctx s v := by
  unfold validatesBool
  exact @decide_eq_false_iff_not (Validates reg ctx s v) (Classical.propDecidable _)

private theorem foldOneOf_run (reg : Registry) (ctx : EvalCtx) (K : Nat) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat) (c0 : Nat) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ (j : Nat) (hj : j < ss.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["oneOf", toString (idx + j)] ss[j]) ss[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx ss[j] v)) →
      ∃ st, foldStepIdx (fun (cnt, an, er) i sub =>
        (evalFuel reg K (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
          if res.valid then (cnt + 1, an ++ res.annotations, er)
          else (cnt, an, er ++ res.errors)) idx (c0, an0, er0) ss = .ok st ∧
        st.1 = c0 + ss.countP (validatesBool reg ctx v) := by
  intro ss
  induction ss with
  | nil =>
    intro idx c0 an0 er0 _
    exact ⟨(c0, an0, er0), rfl, by simp⟩
  | cons x rest ih =>
    intro idx c0 an0 er0 hall
    rcases hall 0 (Nat.zero_lt_succ _) with ⟨rx, hrx, hiffx⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at hrx hiffx
    have hrest : ∀ (j : Nat) (hj : j < rest.length),
        ∃ r, evalFuel reg K (ctx.enterSubschema reg ["oneOf", toString (idx + 1 + j)] rest[j]) rest[j] v = .ok r ∧
          (r.valid = true ↔ Validates reg ctx rest[j] v) := by
      intro j hj
      have h := hall (j + 1) (Nat.succ_lt_succ hj)
      have hidx : idx + (j + 1) = idx + 1 + j := by omega
      simpa [hidx] using h
    have hvb : validatesBool reg ctx v x = rx.valid := by
      unfold validatesBool
      cases hvx : rx.valid with
      | true => exact @decide_eq_true (Validates reg ctx x v) (Classical.propDecidable _) (hiffx.mp hvx)
      | false => exact @decide_eq_false (Validates reg ctx x v) (Classical.propDecidable _) (fun hv => by have := hiffx.mpr hv; rw [hvx] at this; cases this)
    simp only [foldStepIdx, hrx, StepResult.map, StepResult.bind, List.countP_cons, hvb]
    cases hvx : rx.valid with
    | true =>
      simp only [↓reduceIte]
      rcases ih (idx + 1) (c0 + 1) (an0 ++ rx.annotations) er0 hrest with ⟨st, hst, hcnt⟩
      refine ⟨st, hst, ?_⟩; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (idx + 1) c0 an0 (er0 ++ rx.errors) hrest with ⟨st, hst, hcnt⟩
      refine ⟨st, hst, ?_⟩; omega

/-- **Full-Spec N-ary `oneOf` Theorem (generalized to `SameSemCtx`)**. -/
theorem validates_oneOf_iff_count_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkOneOf ss) v ↔ ss.countP (validatesBool reg ctx v) = 1 := by
  rcases exists_uniform_fuel_list reg ctx "oneOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldOneOf_run reg ctx K v ss 0 0 [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨cnt, aOne, eOne⟩, hfold, hcnt⟩
  have hev : EvaluatesTo reg ctx (mkOneOf ss) v
      (if cnt == 1 then EvalOutcome.pass (aOne ++ collectDirectAnnotations ctx { oneOf := some ss } v)
       else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                                keyword := "oneOf", message := s!"expected exactly 1 matching branch in oneOf, got {cnt}", causes := eOne }]) :=
    ⟨K + 1, by rw [evalFuel_mkOneOf_step reg K ctx ha ss v, hfold]; rfl⟩
  rw [← evaluatesTo_valid_iff_validates hev]
  have hval : (if (cnt == 1) = true then EvalOutcome.pass (aOne ++ collectDirectAnnotations ctx { oneOf := some ss } v)
      else EvalOutcome.fail [{ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
                               keyword := "oneOf", message := s!"expected exactly 1 matching branch in oneOf, got {cnt}", causes := eOne }]).valid = (cnt == 1) := by
    cases (cnt == 1) <;> rfl
  rw [hval, beq_iff_eq]
  simp only [Nat.zero_add] at hcnt
  rw [hcnt]

/-- **Full-Spec N-ary `oneOf` Theorem**: for any list of terminating `noRootId` schemas `ss`,
`mkOneOf ss` validates `v` iff the number of schemas in `ss` validating `v` is exactly 1. -/
theorem validates_oneOf_iff_count (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Validates reg ctx (mkOneOf ss) v ↔ ss.countP (validatesBool reg ctx v) = 1 :=
  validates_oneOf_iff_count_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

theorem terminates_mkOneOf_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hsem : ∀ s ∈ ss, SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkOneOf ss) v := by
  rcases exists_uniform_fuel_list reg ctx "oneOf" v ss 0 hsem ht with ⟨K, hK⟩
  rcases foldOneOf_run reg ctx K v ss 0 0 [] [] (fun j hj => by simpa using hK j ss[j] hj rfl) with
    ⟨⟨cnt, aOne, eOne⟩, hfold, _⟩
  exact ⟨_, K + 1, by rw [evalFuel_mkOneOf_step reg K ctx ha ss v, hfold]; rfl⟩

theorem terminates_mkOneOf (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {ss : List Schema} (hn : ∀ s ∈ ss, s.noRootId = true)
    {v : Value} (ht : ∀ s ∈ ss, Terminates reg ctx s v) :
    Terminates reg ctx (mkOneOf ss) v :=
  terminates_mkOneOf_of_sameSemCtx reg ctx ha
    (fun s hs => sameSemCtx_enterSubschema_of_noRootId reg ctx [] (hn s hs)) ht

/-- **Unconditional Full-Spec N-ary `allOf` Permutation Invariance**: holds for **ALL** registries,
**ALL** contexts, **ALL** schema lists `ss1.Perm ss2` (even with `$id`, `$ref`, `$dynamicRef`,
`unevaluated*`, or unguarded recursion — ZERO termination or vocabulary hypotheses!). -/
theorem validates_allOf_perm_iff (reg : Registry) (ctx : EvalCtx)
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) (v : Value) :
    Validates reg ctx (mkAllOf ss1) v ↔ Validates reg ctx (mkAllOf ss2) v := by
  have hctx : SameSemCtx ctx (mkScopeCtx ctx.instanceLocation ctx.baseUri ctx.spec ctx.dynamicScope) :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [validates_of_sameSemCtx reg hctx (mkAllOf ss1) v,
      validates_of_sameSemCtx reg hctx (mkAllOf ss2) v]
  exact OutcomesAgree.validates_iff
    (SchemaAnnotEquivAll.allOf_perm hperm reg ctx.baseUri ctx.spec ctx.dynamicScope ctx.instanceLocation v)

/-- **Unconditional Full-Spec N-ary `anyOf` Permutation Invariance** (ZERO hypotheses beyond `hperm`!). -/
theorem validates_anyOf_perm_iff (reg : Registry) (ctx : EvalCtx)
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) (v : Value) :
    Validates reg ctx (mkAnyOf ss1) v ↔ Validates reg ctx (mkAnyOf ss2) v := by
  have hctx : SameSemCtx ctx (mkScopeCtx ctx.instanceLocation ctx.baseUri ctx.spec ctx.dynamicScope) :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [validates_of_sameSemCtx reg hctx (mkAnyOf ss1) v,
      validates_of_sameSemCtx reg hctx (mkAnyOf ss2) v]
  exact OutcomesAgree.validates_iff
    (SchemaAnnotEquivAll.anyOf_perm hperm reg ctx.baseUri ctx.spec ctx.dynamicScope ctx.instanceLocation v)

/-- **Unconditional Full-Spec N-ary `oneOf` Permutation Invariance** (ZERO hypotheses beyond `hperm`!). -/
theorem validates_oneOf_perm_iff (reg : Registry) (ctx : EvalCtx)
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) (v : Value) :
    Validates reg ctx (mkOneOf ss1) v ↔ Validates reg ctx (mkOneOf ss2) v := by
  have hctx : SameSemCtx ctx (mkScopeCtx ctx.instanceLocation ctx.baseUri ctx.spec ctx.dynamicScope) :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [validates_of_sameSemCtx reg hctx (mkOneOf ss1) v,
      validates_of_sameSemCtx reg hctx (mkOneOf ss2) v]
  exact OutcomesAgree.validates_iff
    (SchemaAnnotEquivAll.oneOf_perm hperm reg ctx.baseUri ctx.spec ctx.dynamicScope ctx.instanceLocation v)

theorem terminates_mkNot_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    {v : Value} (ht : Terminates reg ctx s v) :
    Terminates reg ctx (mkNot s) v := by
  rcases ht with ⟨r0, hr0⟩
  rcases eval_enterSubschema_transfer_sem reg ctx ["not"] hsem v hr0 with ⟨r1, ⟨k, hr1⟩, _⟩
  exact ⟨_, k + 1, by rw [evalFuel_mkNot_step reg k ctx ha s v, hr1]; rfl⟩

theorem terminates_mkNot (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) {v : Value} (ht : Terminates reg ctx s v) :
    Terminates reg ctx (mkNot s) v :=
  terminates_mkNot_of_sameSemCtx reg ctx ha (sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn) ht

-- Full-spec `if` / `then` / `else` laws

/-- **JSON Schema Spec Section 10.2.2**: `then` and `else` without a sibling `if` have NO effect
and validate every instance unconditionally (even for arbitrary schemas `t` and `e`!). -/
theorem validates_then_else_without_if (reg : Registry) (ctx : EvalCtx)
    (t e : Option Schema) (v : Value) :
    Validates reg ctx (.obj { «then» := t, «else» := e }) v := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { «then» := t, «else» := e } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  refine ⟨EvalOutcome.pass (collectDirectAnnotations ctx { «then» := t, «else» := e } v), ⟨0 + 1, ?_⟩, rfl⟩
  simp only [evalFuel, evalNode, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ f a, evalRefStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ f a, evalDynamicRefStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h3 : ∀ f a, evalAllOfStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalAllOfStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h4 : ∀ f a, evalAnyOfStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalAnyOfStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h5 : ∀ f a, evalOneOfStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalOneOfStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h6 : ∀ f a, evalNotStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalNotStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h7 : ∀ f a, evalIfThenElseStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalIfThenElseStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h8 : ∀ f a, evalDependentSchemasStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalDependentSchemasStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h9 : ∀ f a, evalPrefixItemsStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalPrefixItemsStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h10 : ∀ f a, evalItemsStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalItemsStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h11 : ∀ f a, evalContainsStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalContainsStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h12 : ∀ f a, evalPropertiesStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalPropertiesStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h13 : ∀ f a, evalPatternPropertiesStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalPatternPropertiesStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h14 : ∀ f a, evalAdditionalPropertiesStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalAdditionalPropertiesStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h15 : ∀ f a, evalPropertyNamesStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalPropertyNamesStep; cases ctx.spec.vocabularies.applicator <;> rfl
  have h16 : ∀ f a, evalUnevaluatedItemsStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ f a, evalUnevaluatedPropertiesStep reg f ctx { «then» := t, «else» := e } v a = .ok a := fun _ _ => by unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, StepResult.bind, StepResult.map]

private theorem evalFuel_mkIfThenElse_step (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (c : Schema) (t e : Option Schema) (v : Value) :
    evalFuel reg (k + 1) ctx (mkIfThenElse c t e) v =
      (evalFuel reg k (ctx.enterSubschema reg ["if"] c) c v).bind fun ifRes =>
        let acc0 : ObjAcc := { valid := true, annots := [], errors := [] }
        if ifRes.valid then
          let acc1 := acc0.addAnnots ifRes.annotations
          match t with
          | none => .ok (EvalOutcome.pass (acc1.annots ++ collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := e } v))
          | some thenS =>
            (evalFuel reg k (ctx.enterSubschema reg ["then"] thenS) thenS v).map fun res =>
              let acc2 := acc1.mergeOutcome res
              if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := e } v)
              else EvalOutcome.fail acc2.errors
        else
          match e with
          | none => .ok (EvalOutcome.pass (collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := e } v))
          | some elseS =>
            (evalFuel reg k (ctx.enterSubschema reg ["else"] elseS) elseS v).map fun res =>
              let acc2 := acc0.mergeOutcome res
              if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := e } v)
              else EvalOutcome.fail acc2.errors := by
  have hve : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies { «if» := some c, «then» := t, «else» := e } v = [] := by
    unfold collectValidationErrors; cases ctx.spec.vocabularies.validation <;> rfl
  simp only [evalFuel, evalNode, mkIfThenElse, evalObjBody, hve, List.isEmpty_nil]
  have h1 : ∀ a, evalRefStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalDynamicRefStep; cases ctx.spec.vocabularies.core <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalAllOfStep; simp [ha]
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalAnyOfStep; simp [ha]
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalOneOfStep; simp [ha]
  have h6 : ∀ a, evalNotStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t, «else» := e } v a = .ok a := fun a => by unfold evalNotStep; simp [ha]
  have h8 : ∀ t' e' a, evalDependentSchemasStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalDependentSchemasStep; simp [ha]
  have h9 : ∀ t' e' a, evalPrefixItemsStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalPrefixItemsStep; simp [ha]
  have h10 : ∀ t' e' a, evalItemsStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalItemsStep; simp [ha]
  have h11 : ∀ t' e' a, evalContainsStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalContainsStep; simp [ha]
  have h12 : ∀ t' e' a, evalPropertiesStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalPropertiesStep; simp [ha]
  have h13 : ∀ t' e' a, evalPatternPropertiesStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalPatternPropertiesStep; simp [ha]
  have h14 : ∀ t' e' a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalAdditionalPropertiesStep; simp [ha]
  have h15 : ∀ t' e' a, evalPropertyNamesStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalPropertyNamesStep; simp [ha]
  have h16 : ∀ t' e' a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  have h17 : ∀ t' e' a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx { «if» := some c, «then» := t', «else» := e' } v a = .ok a := fun _ _ a => by unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> rfl
  simp only [h1, h2, h3, h4, h5, h6, StepResult.bind, evalIfThenElseStep, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases evalFuel reg k (ctx.enterSubschema reg ["if"] c) c v with
  | outOfFuel => rfl
  | err _ => rfl
  | ok ifRes =>
    dsimp only [StepResult.bind]
    cases ifRes.valid with
    | true =>
      simp only [↓reduceIte]
      cases t with
      | none => simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, StepResult.map, ObjAcc.addAnnots]
      | some thenS =>
        dsimp only
        cases evalFuel reg k (ctx.enterSubschema reg ["then"] thenS) thenS v with
        | outOfFuel => rfl
        | err _ => rfl
        | ok r => simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, StepResult.map]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases e with
      | none => simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, StepResult.map]
      | some elseS =>
        dsimp only
        cases evalFuel reg k (ctx.enterSubschema reg ["else"] elseS) elseS v with
        | outOfFuel => rfl
        | err _ => rfl
        | ok r => simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, StepResult.map]

/-- **Full-Spec `if`/`then`/`else` Characterization (generalized to `SameSemCtx`)**. -/
theorem validates_ifThenElse_iff_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c : Schema} {t e : Option Schema} {v : Value}
    (hsemc : SameSemCtx (ctx.enterSubschema reg [] c) ctx) (htc : Terminates reg ctx c v)
    (hsemt : ∀ ts, t = some ts → SameSemCtx (ctx.enterSubschema reg [] ts) ctx ∧ Terminates reg ctx ts v)
    (hseme : ∀ es, e = some es → SameSemCtx (ctx.enterSubschema reg [] es) ctx ∧ Terminates reg ctx es v) :
    Validates reg ctx (mkIfThenElse c t e) v ↔
      (Validates reg ctx c v → match t with | none => True | some ts => Validates reg ctx ts v) ∧
      (¬Validates reg ctx c v → match e with | none => True | some es => Validates reg ctx es v) := by
  rcases htc with ⟨rc0, hrc0⟩
  rcases eval_enterSubschema_transfer_sem reg ctx ["if"] hsemc v hrc0 with ⟨rc, ⟨kc, hrc⟩, hrcv⟩
  cases hcv : rc.valid with
  | true =>
    have hvc : Validates reg ctx c v := (evaluatesTo_valid_iff_validates hrc0).mp (by rw [← hrcv, hcv])
    cases t with
    | none =>
      have hev : EvaluatesTo reg ctx (mkIfThenElse c none e) v
          (EvalOutcome.pass ((({ valid := true, annots := [], errors := [] } : ObjAcc).addAnnots rc.annotations).annots ++
            collectDirectAnnotations ctx { «if» := some c, «then» := none, «else» := e } v)) :=
        ⟨kc + 1, by rw [evalFuel_mkIfThenElse_step reg kc ctx ha c none e v, hrc]; simp [StepResult.bind, hcv]⟩
      rw [← evaluatesTo_valid_iff_validates hev]; simp [EvalOutcome.pass, hvc]
    | some ts =>
      rcases hsemt ts rfl with ⟨hsts, ⟨rt0, hrt0⟩⟩
      rcases eval_enterSubschema_transfer_sem reg ctx ["then"] hsts v hrt0 with ⟨rt, ⟨kt, hrt⟩, hrtv⟩
      let K := max kc kt
      have hrcK : evalFuel reg K (ctx.enterSubschema reg ["if"] c) c v = .ok rc := by
        have hm := evalFuel_mono reg (Nat.le_max_left kc kt) (ctx.enterSubschema reg ["if"] c) c v
        rw [hrc] at hm; exact hm
      have hrtK : evalFuel reg K (ctx.enterSubschema reg ["then"] ts) ts v = .ok rt := by
        have hm := evalFuel_mono reg (Nat.le_max_right kc kt) (ctx.enterSubschema reg ["then"] ts) ts v
        rw [hrt] at hm; exact hm
      let acc2 := (({ valid := true, annots := [], errors := [] } : ObjAcc).addAnnots rc.annotations).mergeOutcome rt
      have hev : EvaluatesTo reg ctx (mkIfThenElse c (some ts) e) v
          (if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx { «if» := some c, «then» := some ts, «else» := e } v)
           else EvalOutcome.fail acc2.errors) :=
        ⟨K + 1, by rw [evalFuel_mkIfThenElse_step reg K ctx ha c (some ts) e v, hrcK]; simp [StepResult.bind, hcv, hrtK, StepResult.map, acc2]⟩
      dsimp only
      rw [← evaluatesTo_valid_iff_validates hev, ← evaluatesTo_valid_iff_validates hrt0, ← hrtv]
      cases hrv : rt.valid <;> simp [acc2, ObjAcc.mergeOutcome, ObjAcc.addAnnots, EvalOutcome.pass, EvalOutcome.fail, hrv, hvc]
  | false =>
    have hnvc : ¬Validates reg ctx c v := fun hv => by
      have := (evaluatesTo_valid_iff_validates hrc0).mpr hv; rw [← hrcv, hcv] at this; cases this
    cases e with
    | none =>
      have hev : EvaluatesTo reg ctx (mkIfThenElse c t none) v
          (EvalOutcome.pass (collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := none } v)) :=
        ⟨kc + 1, by rw [evalFuel_mkIfThenElse_step reg kc ctx ha c t none v, hrc]; simp [StepResult.bind, hcv]⟩
      rw [← evaluatesTo_valid_iff_validates hev]; simp [EvalOutcome.pass, hnvc]
    | some es =>
      rcases hseme es rfl with ⟨hses, ⟨re0, hre0⟩⟩
      rcases eval_enterSubschema_transfer_sem reg ctx ["else"] hses v hre0 with ⟨re, ⟨ke, hre⟩, hrev⟩
      let K := max kc ke
      have hrcK : evalFuel reg K (ctx.enterSubschema reg ["if"] c) c v = .ok rc := by
        have hm := evalFuel_mono reg (Nat.le_max_left kc ke) (ctx.enterSubschema reg ["if"] c) c v
        rw [hrc] at hm; exact hm
      have hreK : evalFuel reg K (ctx.enterSubschema reg ["else"] es) es v = .ok re := by
        have hm := evalFuel_mono reg (Nat.le_max_right kc ke) (ctx.enterSubschema reg ["else"] es) es v
        rw [hre] at hm; exact hm
      let acc2 := ({ valid := true, annots := [], errors := [] } : ObjAcc).mergeOutcome re
      have hev : EvaluatesTo reg ctx (mkIfThenElse c t (some es)) v
          (if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx { «if» := some c, «then» := t, «else» := some es } v)
           else EvalOutcome.fail acc2.errors) :=
        ⟨K + 1, by rw [evalFuel_mkIfThenElse_step reg K ctx ha c t (some es) v, hrcK]; simp [StepResult.bind, hcv, hreK, StepResult.map, acc2]⟩
      dsimp only
      rw [← evaluatesTo_valid_iff_validates hev, ← evaluatesTo_valid_iff_validates hre0, ← hrev]
      cases hrv : re.valid <;> simp [acc2, ObjAcc.mergeOutcome, EvalOutcome.pass, EvalOutcome.fail, hrv, hnvc]

/-- **Full-Spec `if`/`then`/`else` Characterization**: exact conditional semantics on `Validates reg ctx`
(works even with `$ref`, `$dynamicRef`, `unevaluated*`, and guarded recursion!). -/
theorem validates_ifThenElse_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c : Schema} {t e : Option Schema} {v : Value}
    (hnc : c.noRootId = true) (htc : Terminates reg ctx c v)
    (hnt : ∀ ts, t = some ts → ts.noRootId = true ∧ Terminates reg ctx ts v)
    (hne : ∀ es, e = some es → es.noRootId = true ∧ Terminates reg ctx es v) :
    Validates reg ctx (mkIfThenElse c t e) v ↔
      (Validates reg ctx c v → match t with | none => True | some ts => Validates reg ctx ts v) ∧
      (¬Validates reg ctx c v → match e with | none => True | some es => Validates reg ctx es v) := by
  have h := validates_ifThenElse_iff_of_sameSemCtx reg ctx ha
    (sameSemCtx_enterSubschema_of_noRootId reg ctx [] hnc) htc
    (fun ts h => let ⟨hn, ht⟩ := hnt ts h; ⟨sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn, ht⟩)
    (fun es h => let ⟨hn, ht⟩ := hne es h; ⟨sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn, ht⟩)
  cases t <;> cases e <;> exact h

theorem terminates_mkIfThenElse_of_sameSemCtx (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c : Schema} {t e : Option Schema} {v : Value}
    (hsemc : SameSemCtx (ctx.enterSubschema reg [] c) ctx) (htc : Terminates reg ctx c v)
    (hsemt : ∀ ts, t = some ts → SameSemCtx (ctx.enterSubschema reg [] ts) ctx ∧ Terminates reg ctx ts v)
    (hseme : ∀ es, e = some es → SameSemCtx (ctx.enterSubschema reg [] es) ctx ∧ Terminates reg ctx es v) :
    Terminates reg ctx (mkIfThenElse c t e) v := by
  rcases htc with ⟨rc0, hrc0⟩
  rcases eval_enterSubschema_transfer_sem reg ctx ["if"] hsemc v hrc0 with ⟨rc, ⟨kc, hrc⟩, _⟩
  cases hcv : rc.valid with
  | true =>
    cases t with
    | none =>
      exact ⟨_, kc + 1, by rw [evalFuel_mkIfThenElse_step reg kc ctx ha c none e v, hrc]; simp [StepResult.bind, hcv]; rfl⟩
    | some ts =>
      rcases hsemt ts rfl with ⟨hsts, ⟨rt0, hrt0⟩⟩
      rcases eval_enterSubschema_transfer_sem reg ctx ["then"] hsts v hrt0 with ⟨rt, ⟨kt, hrt⟩, _⟩
      let K := max kc kt
      have hrcK : evalFuel reg K (ctx.enterSubschema reg ["if"] c) c v = .ok rc := by
        have hm := evalFuel_mono reg (Nat.le_max_left kc kt) (ctx.enterSubschema reg ["if"] c) c v
        rw [hrc] at hm; exact hm
      have hrtK : evalFuel reg K (ctx.enterSubschema reg ["then"] ts) ts v = .ok rt := by
        have hm := evalFuel_mono reg (Nat.le_max_right kc kt) (ctx.enterSubschema reg ["then"] ts) ts v
        rw [hrt] at hm; exact hm
      exact ⟨_, K + 1, by rw [evalFuel_mkIfThenElse_step reg K ctx ha c (some ts) e v, hrcK]; simp [StepResult.bind, hcv, hrtK, StepResult.map]; rfl⟩
  | false =>
    cases e with
    | none =>
      exact ⟨_, kc + 1, by rw [evalFuel_mkIfThenElse_step reg kc ctx ha c t none v, hrc]; simp [StepResult.bind, hcv]; rfl⟩
    | some es =>
      rcases hseme es rfl with ⟨hses, ⟨re0, hre0⟩⟩
      rcases eval_enterSubschema_transfer_sem reg ctx ["else"] hses v hre0 with ⟨re, ⟨ke, hre⟩, _⟩
      let K := max kc ke
      have hrcK : evalFuel reg K (ctx.enterSubschema reg ["if"] c) c v = .ok rc := by
        have hm := evalFuel_mono reg (Nat.le_max_left kc ke) (ctx.enterSubschema reg ["if"] c) c v
        rw [hrc] at hm; exact hm
      have hreK : evalFuel reg K (ctx.enterSubschema reg ["else"] es) es v = .ok re := by
        have hm := evalFuel_mono reg (Nat.le_max_right kc ke) (ctx.enterSubschema reg ["else"] es) es v
        rw [hre] at hm; exact hm
      exact ⟨_, K + 1, by rw [evalFuel_mkIfThenElse_step reg K ctx ha c t (some es) v, hrcK]; simp [StepResult.bind, hcv, hreK, StepResult.map]; rfl⟩

theorem terminates_mkIfThenElse (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c : Schema} {t e : Option Schema} {v : Value}
    (hnc : c.noRootId = true) (htc : Terminates reg ctx c v)
    (hnt : ∀ ts, t = some ts → ts.noRootId = true ∧ Terminates reg ctx ts v)
    (hne : ∀ es, e = some es → es.noRootId = true ∧ Terminates reg ctx es v) :
    Terminates reg ctx (mkIfThenElse c t e) v :=
  terminates_mkIfThenElse_of_sameSemCtx reg ctx ha
    (sameSemCtx_enterSubschema_of_noRootId reg ctx [] hnc) htc
    (fun ts h => let ⟨hn, ht⟩ := hnt ts h; ⟨sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn, ht⟩)
    (fun es h => let ⟨hn, ht⟩ := hne es h; ⟨sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn, ht⟩)

/-- **`if` alone without `then`/`else` is always valid** (for any terminating `noRootId` condition `c`). -/
theorem validates_if_alone_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c : Schema} (hnc : c.noRootId = true) {v : Value} (htc : Terminates reg ctx c v) :
    Validates reg ctx (mkIfThenElse c none none) v ↔ True := by
  rw [validates_ifThenElse_iff reg ctx ha hnc htc (fun _ h => by cases h) (fun _ h => by cases h)]
  simp

/-- **Implication Equivalence**: `{ "if": c, "then": t } ≡ { "anyOf": [{ "not": c }, t] }`! -/
theorem validates_ifThen_iff_anyOf (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c t : Schema} {v : Value}
    (hnc : c.noRootId = true) (htc : Terminates reg ctx c v)
    (hnt : t.noRootId = true) (htt : Terminates reg ctx t v) :
    Validates reg ctx (mkIfThenElse c (some t) none) v ↔
      Validates reg ctx (mkAnyOf [mkNot c, t]) v := by
  rw [validates_ifThenElse_iff reg ctx ha hnc htc
        (fun ts h => by injection h with he; subst he; exact ⟨hnt, htt⟩)
        (fun _ h => by cases h)]
  rw [validates_anyOf_iff reg ctx ha
        (fun s hs => by
          simp at hs; rcases hs with rfl | rfl
          · rfl
          · exact hnt)
        (fun s hs => by
          simp at hs; rcases hs with rfl | rfl
          · exact terminates_mkNot reg ctx ha hnc htc
          · exact htt)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    validates_not_iff reg ctx ha hnc htc]
  by_cases hvc : Validates reg ctx c v <;> simp [hvc]

/-- **Else Disjunction Equivalence**: `{ "if": c, "else": e } ≡ { "anyOf": [c, e] }`! -/
theorem validates_ifElse_iff_anyOf (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {c e : Schema} {v : Value}
    (hnc : c.noRootId = true) (htc : Terminates reg ctx c v)
    (hne : e.noRootId = true) (hte : Terminates reg ctx e v) :
    Validates reg ctx (mkIfThenElse c none (some e)) v ↔
      Validates reg ctx (mkAnyOf [c, e]) v := by
  rw [validates_ifThenElse_iff reg ctx ha hnc htc
        (fun _ h => by cases h)
        (fun es h => by injection h with he; subst he; exact ⟨hne, hte⟩)]
  rw [validates_anyOf_iff reg ctx ha
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> assumption)
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> assumption)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  by_cases hvc : Validates reg ctx c v <;> simp [hvc]

/--
**Non-Congruence Counterexample Theorem**:
Although `{ "not": { "not": s } }` is unconditionally validity-equivalent to `s`
(`validates_not_not_iff`), it is **NOT** annotation-equivalent (and therefore NOT a congruence
inside `unevaluatedProperties`!):
- `{"allOf": [{"properties": {"a": true}}], "unevaluatedProperties": false}` **accepts** `{"a": 1}`,
- `{"allOf": [{"not": {"not": {"properties": {"a": true}}}}], "unevaluatedProperties": false}` **rejects** `{"a": 1}`
because `not` discards all child annotations! This formally proves why the
`mayNeedAnnotations = false` guard in `Optimize.simplify` is necessary.
-/
theorem not_not_breaks_unevaluatedProperties :
    let propA : Schema := .obj { properties := some [("a", .bool true)] }
    let sDirect : Schema := .obj { allOf := some [propA], unevaluatedProperties := some (.bool false) }
    let sDoubleNot : Schema := .obj { allOf := some [mkNot (mkNot propA)], unevaluatedProperties := some (.bool false) }
    let inst : Value := .obj [("a", .num (Decimal.ofInt 1))]
    ValidatesClosed Specification.draft202012 sDirect inst ∧
    ¬ValidatesClosed Specification.draft202012 sDoubleNot inst := by
  dsimp only
  let propA : Schema := .obj { properties := some [("a", .bool true)] }
  let sDirect : Schema := .obj { allOf := some [propA], unevaluatedProperties := some (.bool false) }
  let sDoubleNot : Schema := .obj { allOf := some [mkNot (mkNot propA)], unevaluatedProperties := some (.bool false) }
  let inst : Value := .obj [("a", .num (Decimal.ofInt 1))]
  let ctx : EvalCtx :=
    { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
      spec := Specification.draft202012, dynamicScope := DynamicScope.singleton "" Specification.draft202012 }
  have h1 : (match evalFuel Registry.empty 6 ctx sDirect inst with | .ok out => out.valid | _ => false) = true := by decide
  have h2 : (match evalFuel Registry.empty 6 ctx sDoubleNot inst with | .ok out => !out.valid | _ => false) = true := by decide
  constructor
  · cases heq : evalFuel Registry.empty 6 ctx sDirect inst with
    | outOfFuel => rw [heq] at h1; cases h1
    | err _ => rw [heq] at h1; cases h1
    | ok out =>
      rw [heq] at h1
      exact ⟨out, ⟨6, heq⟩, h1⟩
  · cases heq : evalFuel Registry.empty 6 ctx sDoubleNot inst with
    | outOfFuel => rw [heq] at h2; cases h2
    | err _ => rw [heq] at h2; cases h2
    | ok out =>
      rw [heq] at h2
      have hfalse : out.valid = false := by cases h : out.valid <;> simp_all
      rintro ⟨out', hout', hv'⟩
      have := evaluatesTo_det ⟨6, heq⟩ hout'
      rw [← this, hfalse] at hv'; cases hv'

/-! ### 4. Closed Boolean Algebra & Combinator Laws (`SchemaEquiv`) -/

/-- The empty schema object `{}` is equivalent to `true`. -/
theorem emptyObj_equiv_true (spec : Specification) :
    SchemaEquiv spec (.obj {}) (.bool true) := by
  apply schemaEquiv_of_evalFast (by rfl) (by rfl) (by rfl) (by rfl)
  intro v
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_empty, evalFastNoAnnot_bool']
  cases spec.vocabularies.applicator <;> cases v <;> rfl

/-- `{ "not": true } ≡ false`. -/
theorem not_true_equiv_false {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    SchemaEquiv spec (mkNot (.bool true)) (.bool false) := by
  intro v; unfold ValidatesClosed
  rw [validates_not_iff Registry.empty _ ha rfl (terminates_bool _ _ true v)]
  simp [validates_bool_true, not_validates_bool_false]

/-- `{ "not": false } ≡ true`. -/
theorem not_false_equiv_true {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    SchemaEquiv spec (mkNot (.bool false)) (.bool true) := by
  intro v; unfold ValidatesClosed
  rw [validates_not_iff Registry.empty _ ha rfl (terminates_bool _ _ false v)]
  simp [validates_bool_true, not_validates_bool_false]

/-- **Generalized Double Negation Elimination**: `{ "not": { "not": s } } ≡ s` for **ANY** schema
`s` with no root `$id` (`s.noRootId = true`) — including schemas with `unevaluatedProperties`,
`unevaluatedItems`, `$ref`, `$dynamicRef`, or embedded `$schema`! -/
theorem not_not_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkNot (mkNot s)) s :=
  fun v => validates_not_not_iff Registry.empty _ ha hn v

/-- **Generalized Singleton `allOf`**: `{ "allOf": [s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem allOf_singleton_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAllOf [s]) s :=
  fun v => validates_allOf_singleton_iff Registry.empty _ ha hn v

/-- **Generalized Singleton `anyOf`**: `{ "anyOf": [s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem anyOf_singleton_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAnyOf [s]) s :=
  fun v => validates_anyOf_singleton_iff Registry.empty _ ha hn v

/-- **Generalized Singleton `oneOf`**: `{ "oneOf": [s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem oneOf_singleton_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkOneOf [s]) s :=
  fun v => validates_oneOf_singleton_iff Registry.empty _ ha hn v

/-- Empty combinator laws: `allOf: [] ≡ true`, `anyOf: [] ≡ false`, `oneOf: [] ≡ false`. -/
theorem allOf_nil_equiv_true {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    SchemaEquiv spec (mkAllOf []) (.bool true) := by
  intro v; unfold ValidatesClosed
  rw [validates_allOf_iff Registry.empty _ ha (fun _ h => by cases h) (fun _ h => by cases h)]
  simp [validates_bool_true]

theorem anyOf_nil_equiv_false {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    SchemaEquiv spec (mkAnyOf []) (.bool false) := by
  intro v; unfold ValidatesClosed
  rw [validates_anyOf_iff Registry.empty _ ha (fun _ h => by cases h) (fun _ h => by cases h)]
  simp [not_validates_bool_false]

theorem oneOf_nil_equiv_false {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    SchemaEquiv spec (mkOneOf []) (.bool false) := by
  intro v; unfold ValidatesClosed
  rw [validates_oneOf_iff_count Registry.empty _ ha (fun _ h => by cases h) (fun _ h => by cases h)]
  simp [not_validates_bool_false]

/-- **Unconditional N-ary permutation invariance of `allOf`** (ZERO hypotheses beyond `hperm`!). -/
theorem allOf_perm_equiv (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    SchemaEquiv spec (mkAllOf ss1) (mkAllOf ss2) :=
  fun v => validates_allOf_perm_iff Registry.empty _ hperm v

/-- **Unconditional N-ary permutation invariance of `anyOf`** (ZERO hypotheses beyond `hperm`!). -/
theorem anyOf_perm_equiv (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    SchemaEquiv spec (mkAnyOf ss1) (mkAnyOf ss2) :=
  fun v => validates_anyOf_perm_iff Registry.empty _ hperm v

/-- **Unconditional N-ary permutation invariance of `oneOf`** (ZERO hypotheses beyond `hperm`!). -/
theorem oneOf_perm_equiv (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    SchemaEquiv spec (mkOneOf ss1) (mkOneOf ss2) :=
  fun v => validates_oneOf_perm_iff Registry.empty _ hperm v

/-- **Unconditional Commutativity of `allOf`**: `{ "allOf": [s1, s2] } ≡ { "allOf": [s2, s1] }`. -/
theorem allOf_comm (spec : Specification) (s1 s2 : Schema) :
    SchemaEquiv spec (mkAllOf [s1, s2]) (mkAllOf [s2, s1]) :=
  allOf_perm_equiv spec (List.Perm.swap s2 s1 [])

/-- **Unconditional Commutativity of `anyOf`**: `{ "anyOf": [s1, s2] } ≡ { "anyOf": [s2, s1] }`. -/
theorem anyOf_comm (spec : Specification) (s1 s2 : Schema) :
    SchemaEquiv spec (mkAnyOf [s1, s2]) (mkAnyOf [s2, s1]) :=
  anyOf_perm_equiv spec (List.Perm.swap s2 s1 [])

/-- **Unconditional Commutativity of `oneOf`**: `{ "oneOf": [s1, s2] } ≡ { "oneOf": [s2, s1] }`. -/
theorem oneOf_comm (spec : Specification) (s1 s2 : Schema) :
    SchemaEquiv spec (mkOneOf [s1, s2]) (mkOneOf [s2, s1]) :=
  oneOf_perm_equiv spec (List.Perm.swap s2 s1 [])

-- Exact step-indexed characterization of strict `allOf` / `anyOf` folds (no termination assumptions!)

private theorem foldAllOf_exact (reg : Registry) (k : Nat) (ctx : EvalCtx) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat) (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ((∃ st, foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st) ↔
        (∀ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r)) ∧
      (∀ st, foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st →
        (st.1 = true ↔ ok0 = true ∧
          ∀ s ∈ ss, ∀ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r → r.valid = true)) := by
  intro ss
  induction ss with
  | nil =>
    intro idx ok0 an0 er0
    exact ⟨⟨(fun _ _ h => nomatch h), (fun _ => ⟨(ok0, an0, er0), rfl⟩)⟩,
           fun st hst => by simp [foldStepIdx] at hst; subst hst; simp⟩
  | cons x rest ih =>
    intro idx ok0 an0 er0
    have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx) ["allOf", toString idx] [] x
    constructor
    · constructor
      · rintro ⟨st, hst⟩
        simp only [foldStepIdx] at hst
        cases hx : evalFuel reg k (ctx.enterSubschema reg ["allOf", toString idx] x) x v with
        | err _ => rw [hx] at hst; cases hst
        | outOfFuel => rw [hx] at hst; cases hst
        | ok rx =>
          rw [hx] at hst; simp only [StepResult.map, StepResult.bind] at hst
          obtain ⟨rx0, hrx0, _, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx hsem hx
          have hrest : ∀ s ∈ rest, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r := by
            cases hrv : rx.valid with
            | true => simp only [hrv, ↓reduceIte] at hst; exact (ih (idx + 1) ok0 (an0 ++ rx.annotations) er0).1.mp ⟨st, hst⟩
            | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hst; exact (ih (idx + 1) false an0 (er0 ++ rx.errors)).1.mp ⟨st, hst⟩
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmr
          · exact ⟨rx0, hrx0⟩
          · exact hrest s hmr
      · intro hall
        obtain ⟨rx0, hrx0⟩ := hall x List.mem_cons_self
        obtain ⟨rx, hrx, _, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx0 (sameSemCtx_symm hsem) hrx0
        have hrest : ∀ s ∈ rest, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r :=
          fun s hs => hall s (List.mem_cons_of_mem _ hs)
        simp only [foldStepIdx, hrx, StepResult.map, StepResult.bind]
        cases rx.valid with
        | true => simp only [↓reduceIte]; exact (ih (idx + 1) ok0 (an0 ++ rx.annotations) er0).1.mpr hrest
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (ih (idx + 1) false an0 (er0 ++ rx.errors)).1.mpr hrest
    · intro st hst
      simp only [foldStepIdx] at hst
      cases hx : evalFuel reg k (ctx.enterSubschema reg ["allOf", toString idx] x) x v with
      | err _ => rw [hx] at hst; cases hst
      | outOfFuel => rw [hx] at hst; cases hst
      | ok rx =>
        rw [hx] at hst; simp only [StepResult.map, StepResult.bind] at hst
        obtain ⟨rx0, hrx0, hvx, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx hsem hx
        cases hrv : rx.valid with
        | true =>
          simp only [hrv, ↓reduceIte] at hst
          rw [(ih (idx + 1) ok0 (an0 ++ rx.annotations) er0).2 st hst]
          have hv0 : rx0.valid = true := hvx.symm.trans hrv
          constructor
          · rintro ⟨hok0, hrest⟩
            refine ⟨hok0, fun s hs r hr => ?_⟩
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hmr
            · rw [hrx0] at hr; injection hr with hr; subst hr; exact hv0
            · exact hrest s hmr r hr
          · rintro ⟨hok0, hall⟩
            exact ⟨hok0, fun s hs r hr => hall s (List.mem_cons_of_mem _ hs) r hr⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hst
          rw [(ih (idx + 1) false an0 (er0 ++ rx.errors)).2 st hst]
          have hv0 : rx0.valid = false := hvx.symm.trans hrv
          constructor
          · rintro ⟨hfalse, _⟩; cases hfalse
          · rintro ⟨_, hall⟩
            have := hall x List.mem_cons_self rx0 hrx0
            rw [hv0] at this; cases this

private theorem foldAnyOf_exact (reg : Registry) (k : Nat) (ctx : EvalCtx) (v : Value) :
    ∀ (ss : List Schema) (idx : Nat) (ok0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      ((∃ st, foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
            if res.valid then (true, an ++ res.annotations, er)
            else (ok, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st) ↔
        (∀ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r)) ∧
      (∀ st, foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
            if res.valid then (true, an ++ res.annotations, er)
            else (ok, an, er ++ res.errors)) idx (ok0, an0, er0) ss = .ok st →
        (st.1 = true ↔ ok0 = true ∨
          ∃ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r ∧ r.valid = true)) := by
  intro ss
  induction ss with
  | nil =>
    intro idx ok0 an0 er0
    exact ⟨⟨(fun _ _ h => nomatch h), (fun _ => ⟨(ok0, an0, er0), rfl⟩)⟩,
           fun st hst => by simp [foldStepIdx] at hst; subst hst; simp⟩
  | cons x rest ih =>
    intro idx ok0 an0 er0
    have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx) ["anyOf", toString idx] [] x
    constructor
    · constructor
      · rintro ⟨st, hst⟩
        simp only [foldStepIdx] at hst
        cases hx : evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString idx] x) x v with
        | err _ => rw [hx] at hst; cases hst
        | outOfFuel => rw [hx] at hst; cases hst
        | ok rx =>
          rw [hx] at hst; simp only [StepResult.map, StepResult.bind] at hst
          obtain ⟨rx0, hrx0, _, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx hsem hx
          have hrest : ∀ s ∈ rest, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r := by
            cases hrv : rx.valid with
            | true => simp only [hrv, ↓reduceIte] at hst; exact (ih (idx + 1) true (an0 ++ rx.annotations) er0).1.mp ⟨st, hst⟩
            | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hst; exact (ih (idx + 1) ok0 an0 (er0 ++ rx.errors)).1.mp ⟨st, hst⟩
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmr
          · exact ⟨rx0, hrx0⟩
          · exact hrest s hmr
      · intro hall
        obtain ⟨rx0, hrx0⟩ := hall x List.mem_cons_self
        obtain ⟨rx, hrx, _, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx0 (sameSemCtx_symm hsem) hrx0
        have hrest : ∀ s ∈ rest, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r :=
          fun s hs => hall s (List.mem_cons_of_mem _ hs)
        simp only [foldStepIdx, hrx, StepResult.map, StepResult.bind]
        cases rx.valid with
        | true => simp only [↓reduceIte]; exact (ih (idx + 1) true (an0 ++ rx.annotations) er0).1.mpr hrest
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (ih (idx + 1) ok0 an0 (er0 ++ rx.errors)).1.mpr hrest
    · intro st hst
      simp only [foldStepIdx] at hst
      cases hx : evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString idx] x) x v with
      | err _ => rw [hx] at hst; cases hst
      | outOfFuel => rw [hx] at hst; cases hst
      | ok rx =>
        rw [hx] at hst; simp only [StepResult.map, StepResult.bind] at hst
        obtain ⟨rx0, hrx0, hvx, _⟩ := evalFuel_sameSemCtx reg k _ _ x v rx hsem hx
        cases hrv : rx.valid with
        | true =>
          simp only [hrv, ↓reduceIte] at hst
          rw [(ih (idx + 1) true (an0 ++ rx.annotations) er0).2 st hst]
          have hv0 : rx0.valid = true := hvx.symm.trans hrv
          simp only [true_or, true_iff]
          exact Or.inr ⟨x, List.mem_cons_self, rx0, hrx0, hv0⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hst
          rw [(ih (idx + 1) ok0 an0 (er0 ++ rx.errors)).2 st hst]
          have hv0 : rx0.valid = false := hvx.symm.trans hrv
          constructor
          · rintro (hok0 | ⟨s, hs, r, hr, hrv'⟩)
            · exact Or.inl hok0
            · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, r, hr, hrv'⟩
          · rintro (hok0 | ⟨s, hs, r, hr, hrv'⟩)
            · exact Or.inl hok0
            · simp only [List.mem_cons] at hs
              rcases hs with rfl | hmr
              · rw [hrx0] at hr; injection hr with hr; subst hr; rw [hv0] at hrv'; cases hrv'
              · exact Or.inr ⟨s, hmr, r, hr, hrv'⟩

private theorem evalFuel_mkAllOf_exact (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    ((∃ out, evalFuel reg (k + 1) ctx (mkAllOf ss) v = .ok out) ↔
      (∀ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r)) ∧
    (∀ out, evalFuel reg (k + 1) ctx (mkAllOf ss) v = .ok out →
      (out.valid = true ↔ ∀ s ∈ ss, ∀ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r → r.valid = true)) := by
  have ⟨hok, hval⟩ := foldAllOf_exact reg k ctx v ss 0 true [] []
  constructor
  · constructor
    · rintro ⟨out, hout⟩
      rw [evalFuel_mkAllOf_step reg k ctx ha ss v] at hout
      obtain ⟨st, hst, _⟩ := stepResult_map_ok' hout
      exact hok.mp ⟨st, hst⟩
    · intro hall
      obtain ⟨st, hst⟩ := hok.mpr hall
      exact ⟨_, by rw [evalFuel_mkAllOf_step reg k ctx ha ss v, hst]; rfl⟩
  · intro out hout
    rw [evalFuel_mkAllOf_step reg k ctx ha ss v] at hout
    obtain ⟨st, hst, houtEq⟩ := stepResult_map_ok' hout
    subst houtEq
    have hv := hval st hst
    rcases st with ⟨okAll, aAll, eAll⟩
    dsimp only at hv ⊢
    cases okAll <;> simp [EvalOutcome.pass, EvalOutcome.fail] at hv ⊢ <;> exact hv

private theorem evalFuel_mkAnyOf_exact (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    ((∃ out, evalFuel reg (k + 1) ctx (mkAnyOf ss) v = .ok out) ↔
      (∀ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r)) ∧
    (∀ out, evalFuel reg (k + 1) ctx (mkAnyOf ss) v = .ok out →
      (out.valid = true ↔ ∃ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r ∧ r.valid = true)) := by
  have ⟨hok, hval⟩ := foldAnyOf_exact reg k ctx v ss 0 false [] []
  constructor
  · constructor
    · rintro ⟨out, hout⟩
      rw [evalFuel_mkAnyOf_step reg k ctx ha ss v] at hout
      obtain ⟨st, hst, _⟩ := stepResult_map_ok' hout
      exact hok.mp ⟨st, hst⟩
    · intro hall
      obtain ⟨st, hst⟩ := hok.mpr hall
      exact ⟨_, by rw [evalFuel_mkAnyOf_step reg k ctx ha ss v, hst]; rfl⟩
  · intro out hout
    rw [evalFuel_mkAnyOf_step reg k ctx ha ss v] at hout
    obtain ⟨st, hst, houtEq⟩ := stepResult_map_ok' hout
    subst houtEq
    have hv := hval st hst
    rcases st with ⟨okAny, aAny, eAny⟩
    dsimp only at hv ⊢
    cases okAny <;> simp [EvalOutcome.pass, EvalOutcome.fail] at hv ⊢ <;> exact hv

private theorem evalFuel_mkNot_exact (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) (v : Value) :
    ((∃ out, evalFuel reg (k + 1) ctx (mkNot s) v = .ok out) ↔
      (∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r)) ∧
    (∀ out, evalFuel reg (k + 1) ctx (mkNot s) v = .ok out →
      (out.valid = true ↔ ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r ∧ r.valid = false)) := by
  have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx) ["not"] [] s
  constructor
  · constructor
    · rintro ⟨out, hout⟩
      rw [evalFuel_mkNot_step reg k ctx ha s v] at hout
      obtain ⟨r, hr, _⟩ := stepResult_map_ok' hout
      obtain ⟨r0, hr0, _, _⟩ := evalFuel_sameSemCtx reg k _ _ s v r hsem hr
      exact ⟨r0, hr0⟩
    · rintro ⟨r0, hr0⟩
      obtain ⟨r, hr, _, _⟩ := evalFuel_sameSemCtx reg k _ _ s v r0 (sameSemCtx_symm hsem) hr0
      exact ⟨_, by rw [evalFuel_mkNot_step reg k ctx ha s v, hr]; rfl⟩
  · intro out hout
    rw [evalFuel_mkNot_step reg k ctx ha s v] at hout
    obtain ⟨r, hr, houtEq⟩ := stepResult_map_ok' hout
    subst houtEq
    obtain ⟨r0, hr0, hvr, _⟩ := evalFuel_sameSemCtx reg k _ _ s v r hsem hr
    cases hrv : r.valid with
    | true =>
      have hv0 : r0.valid = true := hvr.symm.trans hrv
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail, false_iff, not_exists, not_and]
      intro r0' hr0' hrf; rw [hr0] at hr0'; injection hr0' with hr0'; subst hr0'; rw [hv0] at hrf; cases hrf
    | false =>
      have hv0 : r0.valid = false := hvr.symm.trans hrv
      simp only [Bool.not_false, ↓reduceIte, EvalOutcome.pass, true_iff]
      exact ⟨r0, hr0, hv0⟩

/-- **Unconditional Full-Spec N-ary De Morgan's Law for `allOf`**:
`{ "not": { "allOf": ss } } ≡ { "anyOf": ss.map mkNot }` for **ALL** registries, contexts
(with `applicator = true`), and schema lists `ss` — ZERO `noRootId`, `Terminates`,
`mayNeedAnnotations`, or `noVocabSwitch` assumptions! -/
theorem validates_deMorgan_allOf_uncond (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    Validates reg ctx (mkNot (mkAllOf ss)) v ↔ Validates reg ctx (mkAnyOf (ss.map mkNot)) v := by
  have hctxNot : ∀ s, SameSemCtx (ctx.enterSubschema reg [] (mkNot s)) ctx := fun s =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkNot s) rfl
  have hctxAll : SameSemCtx (ctx.enterSubschema reg [] (mkAllOf ss)) ctx :=
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAllOf ss) rfl
  have hnot_equiv : ∀ (k : Nat) (s : Schema),
      ((∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkNot s)) (mkNot s) v = .ok r) ↔
        (∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0)) ∧
      (∀ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkNot s)) (mkNot s) v = .ok r →
        (r.valid = true ↔ ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 ∧ r0.valid = false)) := by
    intro k s
    have ⟨hok, hval⟩ := evalFuel_mkNot_exact reg k ctx ha s v
    constructor
    · constructor
      · rintro ⟨r, hr⟩; obtain ⟨r', hr', _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxNot s) hr; exact hok.mp ⟨r', hr'⟩
      · intro h; obtain ⟨r', hr'⟩ := hok.mpr h; obtain ⟨r, hr, _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxNot s)) hr'; exact ⟨r, hr⟩
    · intro r hr
      obtain ⟨r', hr', hvr, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxNot s) hr
      rw [hvr]; exact hval r' hr'
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨_, hnotV⟩ := evalFuel_mkNot_exact reg m ctx ha (mkAllOf ss) v
      obtain ⟨rAll, hrAll, hrAllF⟩ := (hnotV out hn).mp hv
      obtain ⟨rAll0, hrAll0, hvEq, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v rAll hctxAll hrAll
      cases m with
      | zero => cases hrAll0
      | succ k =>
        have ⟨hallOk, hallV⟩ := evalFuel_mkAllOf_exact reg k ctx ha ss v
        have hall_subs := hallOk.mp ⟨rAll0, hrAll0⟩
        have hsome_false : ∃ s ∈ ss, ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 ∧ r0.valid = false := by
          apply Classical.byContradiction
          intro hno
          have hall_true : ∀ s ∈ ss, ∀ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 → r0.valid = true := by
            intro s hs r0 hr0
            cases hrv0 : r0.valid with
            | true => rfl
            | false => exact absurd ⟨s, hs, r0, hr0, hrv0⟩ hno
          have ht := (hallV rAll0 hrAll0).mpr hall_true
          rw [← hvEq, hrAllF] at ht; cases ht
        have ⟨hanyOk, hanyV⟩ := evalFuel_mkAnyOf_exact reg (k + 1) ctx ha (ss.map mkNot) v
        have hany_subs : ∀ s' ∈ ss.map mkNot, ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] s') s' v = .ok r := by
          intro s' hs'; rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
          exact (hnot_equiv k s).1.mpr (hall_subs s hs)
        obtain ⟨out2, hout2⟩ := hanyOk.mpr hany_subs
        refine ⟨out2, ⟨k + 2, hout2⟩, (hanyV out2 hout2).mpr ?_⟩
        obtain ⟨s, hs, r0, hr0, hrf⟩ := hsome_false
        obtain ⟨rn, hrn⟩ := (hnot_equiv k s).1.mpr ⟨r0, hr0⟩
        exact ⟨mkNot s, List.mem_map.mpr ⟨s, hs, rfl⟩, rn, hrn, (hnot_equiv k s).2 rn hrn |>.mpr ⟨r0, hr0, hrf⟩⟩
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hanyOk, hanyV⟩ := evalFuel_mkAnyOf_exact reg m ctx ha (ss.map mkNot) v
      have hsubs := hanyOk.mp ⟨out, hn⟩
      obtain ⟨s', hs', rn, hrn, hrnv⟩ := (hanyV out hn).mp hv
      rcases List.mem_map.mp hs' with ⟨s0, hs0, rfl⟩
      cases m with
      | zero => cases hrn
      | succ k =>
        obtain ⟨r0, hr0, hr0f⟩ := (hnot_equiv k s0).2 rn hrn |>.mp hrnv
        have hall_subs : ∀ s ∈ ss, ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r :=
          fun s hs => (hnot_equiv k s).1.mp (hsubs (mkNot s) (List.mem_map.mpr ⟨s, hs, rfl⟩))
        have ⟨hallOk, hallV⟩ := evalFuel_mkAllOf_exact reg k ctx ha ss v
        obtain ⟨rAll0, hrAll0⟩ := hallOk.mpr hall_subs
        have hrAll0F : rAll0.valid = false := by
          cases hrv : rAll0.valid with
          | false => rfl
          | true =>
            have ht := (hallV rAll0 hrAll0).mp hrv s0 hs0 r0 hr0
            rw [hr0f] at ht; cases ht
        obtain ⟨rAll, hrAll, hvEq, _⟩ := evalFuel_sameSemCtx reg (k + 1) _ _ _ v rAll0 (sameSemCtx_symm hctxAll) hrAll0
        have ⟨hnotOk, hnotV⟩ := evalFuel_mkNot_exact reg (k + 1) ctx ha (mkAllOf ss) v
        obtain ⟨out2, hout2⟩ := hnotOk.mpr ⟨rAll, hrAll⟩
        exact ⟨out2, ⟨k + 2, hout2⟩, (hnotV out2 hout2).mpr ⟨rAll, hrAll, hvEq.symm.trans hrAll0F⟩⟩

/-- **Unconditional Full-Spec N-ary De Morgan's Law for `anyOf`**:
`{ "not": { "anyOf": ss } } ≡ { "allOf": ss.map mkNot }` — ZERO `noRootId`, `Terminates`,
`mayNeedAnnotations`, or `noVocabSwitch` assumptions! -/
theorem validates_deMorgan_anyOf_uncond (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    Validates reg ctx (mkNot (mkAnyOf ss)) v ↔ Validates reg ctx (mkAllOf (ss.map mkNot)) v := by
  have hctxNot : ∀ s, SameSemCtx (ctx.enterSubschema reg [] (mkNot s)) ctx := fun s =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkNot s) rfl
  have hctxAny : SameSemCtx (ctx.enterSubschema reg [] (mkAnyOf ss)) ctx :=
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAnyOf ss) rfl
  have hnot_equiv : ∀ (k : Nat) (s : Schema),
      ((∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkNot s)) (mkNot s) v = .ok r) ↔
        (∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0)) ∧
      (∀ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkNot s)) (mkNot s) v = .ok r →
        (r.valid = true ↔ ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 ∧ r0.valid = false)) := by
    intro k s
    have ⟨hok, hval⟩ := evalFuel_mkNot_exact reg k ctx ha s v
    constructor
    · constructor
      · rintro ⟨r, hr⟩; obtain ⟨r', hr', _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxNot s) hr; exact hok.mp ⟨r', hr'⟩
      · intro h; obtain ⟨r', hr'⟩ := hok.mpr h; obtain ⟨r, hr, _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxNot s)) hr'; exact ⟨r, hr⟩
    · intro r hr
      obtain ⟨r', hr', hvr, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxNot s) hr
      rw [hvr]; exact hval r' hr'
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨_, hnotV⟩ := evalFuel_mkNot_exact reg m ctx ha (mkAnyOf ss) v
      obtain ⟨rAny, hrAny, hrAnyF⟩ := (hnotV out hn).mp hv
      obtain ⟨rAny0, hrAny0, hvEq, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v rAny hctxAny hrAny
      cases m with
      | zero => cases hrAny0
      | succ k =>
        have ⟨hanyOk, hanyV⟩ := evalFuel_mkAnyOf_exact reg k ctx ha ss v
        have hany_subs := hanyOk.mp ⟨rAny0, hrAny0⟩
        have ⟨hallOk, hallV⟩ := evalFuel_mkAllOf_exact reg (k + 1) ctx ha (ss.map mkNot) v
        have hall_subs : ∀ s' ∈ ss.map mkNot, ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] s') s' v = .ok r := by
          intro s' hs'; rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
          exact (hnot_equiv k s).1.mpr (hany_subs s hs)
        obtain ⟨out2, hout2⟩ := hallOk.mpr hall_subs
        refine ⟨out2, ⟨k + 2, hout2⟩, (hallV out2 hout2).mpr ?_⟩
        intro s' hs' rn hrn
        rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
        obtain ⟨r0, hr0⟩ := hany_subs s hs
        refine (hnot_equiv k s).2 rn hrn |>.mpr ⟨r0, hr0, ?_⟩
        cases hrv : r0.valid with
        | false => rfl
        | true =>
          have ht := (hanyV rAny0 hrAny0).mpr ⟨s, hs, r0, hr0, hrv⟩
          rw [← hvEq, hrAnyF] at ht; cases ht
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      cases ss with
      | nil =>
        have hstep : evalFuel reg 2 ctx (mkNot (mkAnyOf [])) v =
            .ok (EvalOutcome.pass (collectDirectAnnotations ctx { «not» := some (mkAnyOf []) } v)) := by
          rw [evalFuel_mkNot_step reg 1 ctx ha (mkAnyOf []) v]
          have ha' : (ctx.enterSubschema reg ["not"] (mkAnyOf [])).spec.vocabularies.applicator = true := by
            rw [enterSubschema_of_noRootId reg ctx ["not"] rfl]; exact ha
          rw [evalFuel_mkAnyOf_step reg 0 _ ha' [] v]; rfl
        exact ⟨_, ⟨2, hstep⟩, rfl⟩
      | cons x rest =>
        have ⟨hallOk, hallV⟩ := evalFuel_mkAllOf_exact reg m ctx ha ((x :: rest).map mkNot) v
        have hsubs := hallOk.mp ⟨out, hn⟩
        obtain ⟨rxn, hrxn⟩ := hsubs (mkNot x) (List.mem_map.mpr ⟨x, List.mem_cons_self, rfl⟩)
        cases m with
        | zero => cases hrxn
        | succ k =>
          have hany_subs : ∀ s ∈ (x :: rest), ∃ r, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r :=
            fun s hs => (hnot_equiv k s).1.mp (hsubs (mkNot s) (List.mem_map.mpr ⟨s, hs, rfl⟩))
          have ⟨hanyOk, hanyV⟩ := evalFuel_mkAnyOf_exact reg k ctx ha (x :: rest) v
          obtain ⟨rAny0, hrAny0⟩ := hanyOk.mpr hany_subs
          have hrAny0F : rAny0.valid = false := by
            cases hrv : rAny0.valid with
            | false => rfl
            | true =>
              obtain ⟨s, hs, r0, hr0, hr0v⟩ := (hanyV rAny0 hrAny0).mp hrv
              obtain ⟨rn, hrn⟩ := hsubs (mkNot s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
              have hrnv := (hallV out hn).mp hv (mkNot s) (List.mem_map.mpr ⟨s, hs, rfl⟩) rn hrn
              obtain ⟨r0', hr0', hr0f⟩ := (hnot_equiv k s).2 rn hrn |>.mp hrnv
              rw [hr0] at hr0'; injection hr0' with hr0'; subst hr0'
              rw [hr0v] at hr0f; cases hr0f
          obtain ⟨rAny, hrAny, hvEq, _⟩ := evalFuel_sameSemCtx reg (k + 1) _ _ _ v rAny0 (sameSemCtx_symm hctxAny) hrAny0
          have ⟨hnotOk, hnotV⟩ := evalFuel_mkNot_exact reg (k + 1) ctx ha (mkAnyOf (x :: rest)) v
          obtain ⟨out2, hout2⟩ := hnotOk.mpr ⟨rAny, hrAny⟩
          exact ⟨out2, ⟨k + 2, hout2⟩, (hnotV out2 hout2).mpr ⟨rAny, hrAny, hvEq.symm.trans hrAny0F⟩⟩

/-- **Unconditional N-ary De Morgan's Law for `allOf`**: `{ "not": { "allOf": ss } } ≡ { "anyOf": ss.map mkNot }`. -/
theorem validates_deMorgan_allOf_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    Validates reg ctx (mkNot (mkAllOf ss)) v ↔ Validates reg ctx (mkAnyOf (ss.map mkNot)) v :=
  validates_deMorgan_allOf_uncond reg ctx ha ss v

/-- **Unconditional N-ary De Morgan's Law for `anyOf`**: `{ "not": { "anyOf": ss } } ≡ { "allOf": ss.map mkNot }`. -/
theorem validates_deMorgan_anyOf_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) (v : Value) :
    Validates reg ctx (mkNot (mkAnyOf ss)) v ↔ Validates reg ctx (mkAllOf (ss.map mkNot)) v :=
  validates_deMorgan_anyOf_uncond reg ctx ha ss v

/-- **Unconditional N-ary De Morgan's Law for `allOf`**: `{ "not": { "allOf": ss } } ≡ { "anyOf": ss.map mkNot }`. -/
theorem deMorgan_allOf_list {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (ss : List Schema) :
    SchemaEquiv spec (mkNot (mkAllOf ss)) (mkAnyOf (ss.map mkNot)) :=
  fun v => validates_deMorgan_allOf_uncond Registry.empty _ ha ss v

/-- **Unconditional N-ary De Morgan's Law for `anyOf`**: `{ "not": { "anyOf": ss } } ≡ { "allOf": ss.map mkNot }`. -/
theorem deMorgan_anyOf_list {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (ss : List Schema) :
    SchemaEquiv spec (mkNot (mkAnyOf ss)) (mkAllOf (ss.map mkNot)) :=
  fun v => validates_deMorgan_anyOf_uncond Registry.empty _ ha ss v

/-- **Unconditional Binary De Morgan's Law for `allOf`**. -/
theorem deMorgan_allOf {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s1 s2 : Schema) :
    SchemaEquiv spec (mkNot (mkAllOf [s1, s2])) (mkAnyOf [mkNot s1, mkNot s2]) :=
  deMorgan_allOf_list ha [s1, s2]

/-- **Unconditional Binary De Morgan's Law for `anyOf`**. -/
theorem deMorgan_anyOf {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s1 s2 : Schema) :
    SchemaEquiv spec (mkNot (mkAnyOf [s1, s2])) (mkAllOf [mkNot s1, mkNot s2]) :=
  deMorgan_anyOf_list ha [s1, s2]

/-- **Unconditional Flattening / Associativity of `allOf` (Full Spec, Arbitrary Registry & Context)**:
`allOf [allOf ss1, allOf ss2] ≡ allOf (ss1 ++ ss2)` for ANY `reg`, `ctx`, `ss1`, `ss2`! -/
theorem validates_allOf_append_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss1 ss2 : List Schema) (v : Value) :
    Validates reg ctx (mkAllOf [mkAllOf ss1, mkAllOf ss2]) v ↔ Validates reg ctx (mkAllOf (ss1 ++ ss2)) v := by
  have hctxA : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAllOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAllOf ss) rfl
  have hall_enter : ∀ (k : Nat) (ss : List Schema),
      ((∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAllOf ss)) (mkAllOf ss) v = .ok r) ↔
        (∀ s ∈ ss, ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0)) ∧
      (∀ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAllOf ss)) (mkAllOf ss) v = .ok r →
        (r.valid = true ↔ ∀ s ∈ ss, ∀ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 → r0.valid = true)) := by
    intro k ss
    have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg k ctx ha ss v
    constructor
    · constructor
      · rintro ⟨r, hr⟩; obtain ⟨r', hr', _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxA ss) hr; exact hok.mp ⟨r', hr'⟩
      · intro h; obtain ⟨r', hr'⟩ := hok.mpr h; obtain ⟨r, hr, _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxA ss)) hr'; exact ⟨r, hr⟩
    · intro r hr; obtain ⟨r', hr', hvr, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxA ss) hr; rw [hvr]; exact hval r' hr'
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg m ctx ha [mkAllOf ss1, mkAllOf ss2] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r1, hr1⟩ := hsubs (mkAllOf ss1) List.mem_cons_self
      obtain ⟨r2, hr2⟩ := hsubs (mkAllOf ss2) (List.mem_cons_of_mem _ List.mem_cons_self)
      cases m with
      | zero => cases hr1
      | succ k =>
        have h1v := (hall_enter k ss1).2 r1 hr1 |>.mp ((hval out hn).mp hv _ List.mem_cons_self r1 hr1)
        have h2v := (hall_enter k ss2).2 r2 hr2 |>.mp ((hval out hn).mp hv _ (List.mem_cons_of_mem _ List.mem_cons_self) r2 hr2)
        have h1s := (hall_enter k ss1).1.mp ⟨r1, hr1⟩
        have h2s := (hall_enter k ss2).1.mp ⟨r2, hr2⟩
        have ⟨hok', hval'⟩ := evalFuel_mkAllOf_exact reg k ctx ha (ss1 ++ ss2) v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => (List.mem_append.mp hs).elim (h1s s) (h2s s))
        exact ⟨out2, ⟨k + 1, hout2⟩, (hval' out2 hout2).mpr fun s hs => (List.mem_append.mp hs).elim (h1v s) (h2v s)⟩
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ k =>
      have ⟨hok', hval'⟩ := evalFuel_mkAllOf_exact reg k ctx ha (ss1 ++ ss2) v
      have hall_s := hok'.mp ⟨out, hn⟩
      have hall_v := (hval' out hn).mp hv
      obtain ⟨r1, hr1⟩ := (hall_enter k ss1).1.mpr (fun s hs => hall_s s (List.mem_append_left ss2 hs))
      obtain ⟨r2, hr2⟩ := (hall_enter k ss2).1.mpr (fun s hs => hall_s s (List.mem_append_right ss1 hs))
      have hr1v := (hall_enter k ss1).2 r1 hr1 |>.mpr (fun s hs => hall_v s (List.mem_append_left ss2 hs))
      have hr2v := (hall_enter k ss2).2 r2 hr2 |>.mpr (fun s hs => hall_v s (List.mem_append_right ss1 hs))
      have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg (k + 1) ctx ha [mkAllOf ss1, mkAllOf ss2] v
      obtain ⟨out2, hout2⟩ := hok.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨r1, hr1⟩; exact ⟨r2, hr2⟩)
      refine ⟨out2, ⟨k + 2, hout2⟩, (hval out2 hout2).mpr fun s hs r hr => ?_⟩
      simp at hs; rcases hs with rfl | rfl
      · rw [hr1] at hr; injection hr with hr; subst hr; exact hr1v
      · rw [hr2] at hr; injection hr with hr; subst hr; exact hr2v

/-- **Unconditional Flattening / Associativity of `allOf`**: `allOf [allOf ss1, allOf ss2] ≡ allOf (ss1 ++ ss2)`. -/
theorem allOf_append {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (ss1 ss2 : List Schema) :
    SchemaEquiv spec (mkAllOf [mkAllOf ss1, mkAllOf ss2]) (mkAllOf (ss1 ++ ss2)) :=
  fun v => validates_allOf_append_iff Registry.empty _ ha ss1 ss2 v

/-- **Unconditional Flattening / Associativity of `anyOf` (Full Spec, Arbitrary Registry & Context)**:
`anyOf [anyOf ss1, anyOf ss2] ≡ anyOf (ss1 ++ ss2)` for ANY `reg`, `ctx`, `ss1`, `ss2`! -/
theorem validates_anyOf_append_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (ss1 ss2 : List Schema) (v : Value) :
    Validates reg ctx (mkAnyOf [mkAnyOf ss1, mkAnyOf ss2]) v ↔ Validates reg ctx (mkAnyOf (ss1 ++ ss2)) v := by
  have hctxA : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAnyOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAnyOf ss) rfl
  have hany_enter : ∀ (k : Nat) (ss : List Schema),
      ((∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAnyOf ss)) (mkAnyOf ss) v = .ok r) ↔
        (∀ s ∈ ss, ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0)) ∧
      (∀ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAnyOf ss)) (mkAnyOf ss) v = .ok r →
        (r.valid = true ↔ ∃ s ∈ ss, ∃ r0, evalFuel reg k (ctx.enterSubschema reg [] s) s v = .ok r0 ∧ r0.valid = true)) := by
    intro k ss
    have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg k ctx ha ss v
    constructor
    · constructor
      · rintro ⟨r, hr⟩; obtain ⟨r', hr', _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxA ss) hr; exact hok.mp ⟨r', hr'⟩
      · intro h; obtain ⟨r', hr'⟩ := hok.mpr h; obtain ⟨r, hr, _, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxA ss)) hr'; exact ⟨r, hr⟩
    · intro r hr; obtain ⟨r', hr', hvr, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r (hctxA ss) hr; rw [hvr]; exact hval r' hr'
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg m ctx ha [mkAnyOf ss1, mkAnyOf ss2] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r1, hr1⟩ := hsubs (mkAnyOf ss1) List.mem_cons_self
      obtain ⟨r2, hr2⟩ := hsubs (mkAnyOf ss2) (List.mem_cons_of_mem _ List.mem_cons_self)
      cases m with
      | zero => cases hr1
      | succ k =>
        have h1s := (hany_enter k ss1).1.mp ⟨r1, hr1⟩
        have h2s := (hany_enter k ss2).1.mp ⟨r2, hr2⟩
        have ⟨hok', hval'⟩ := evalFuel_mkAnyOf_exact reg k ctx ha (ss1 ++ ss2) v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => (List.mem_append.mp hs).elim (h1s s) (h2s s))
        refine ⟨out2, ⟨k + 1, hout2⟩, (hval' out2 hout2).mpr ?_⟩
        obtain ⟨s', hs', r', hr', hr'v⟩ := (hval out hn).mp hv
        simp at hs'; rcases hs' with rfl | rfl
        · rw [hr1] at hr'; injection hr' with hr'; subst hr'
          obtain ⟨s, hs, r0, hr0, hr0v⟩ := (hany_enter k ss1).2 r1 hr1 |>.mp hr'v
          exact ⟨s, List.mem_append_left ss2 hs, r0, hr0, hr0v⟩
        · rw [hr2] at hr'; injection hr' with hr'; subst hr'
          obtain ⟨s, hs, r0, hr0, hr0v⟩ := (hany_enter k ss2).2 r2 hr2 |>.mp hr'v
          exact ⟨s, List.mem_append_right ss1 hs, r0, hr0, hr0v⟩
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ k =>
      have ⟨hok', hval'⟩ := evalFuel_mkAnyOf_exact reg k ctx ha (ss1 ++ ss2) v
      have hall_s := hok'.mp ⟨out, hn⟩
      obtain ⟨s, hs, r0, hr0, hr0v⟩ := (hval' out hn).mp hv
      obtain ⟨r1, hr1⟩ := (hany_enter k ss1).1.mpr (fun x hx => hall_s x (List.mem_append_left ss2 hx))
      obtain ⟨r2, hr2⟩ := (hany_enter k ss2).1.mpr (fun x hx => hall_s x (List.mem_append_right ss1 hx))
      have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg (k + 1) ctx ha [mkAnyOf ss1, mkAnyOf ss2] v
      obtain ⟨out2, hout2⟩ := hok.mpr (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact ⟨r1, hr1⟩; exact ⟨r2, hr2⟩)
      refine ⟨out2, ⟨k + 2, hout2⟩, (hval out2 hout2).mpr ?_⟩
      rcases List.mem_append.mp hs with hs1 | hs2
      · exact ⟨mkAnyOf ss1, List.mem_cons_self, r1, hr1, (hany_enter k ss1).2 r1 hr1 |>.mpr ⟨s, hs1, r0, hr0, hr0v⟩⟩
      · exact ⟨mkAnyOf ss2, List.mem_cons_of_mem _ List.mem_cons_self, r2, hr2, (hany_enter k ss2).2 r2 hr2 |>.mpr ⟨s, hs2, r0, hr0, hr0v⟩⟩

/-- **Unconditional Flattening / Associativity of `anyOf`**: `anyOf [anyOf ss1, anyOf ss2] ≡ anyOf (ss1 ++ ss2)`. -/
theorem anyOf_append {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (ss1 ss2 : List Schema) :
    SchemaEquiv spec (mkAnyOf [mkAnyOf ss1, mkAnyOf ss2]) (mkAnyOf (ss1 ++ ss2)) :=
  fun v => validates_anyOf_append_iff Registry.empty _ ha ss1 ss2 v

/-- **Generalized Idempotence of `allOf` (Full Spec, Arbitrary Registry & Context)**:
`{ "allOf": [s, s] } ≡ s` for ANY schema `s` preserving semantic context (`SameSemCtx`). -/
theorem validates_allOf_idem_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) (v : Value) :
    Validates reg ctx (mkAllOf [s, s]) v ↔ Validates reg ctx s v := by
  have hbase : SameSemCtx ctx
      { instanceLocation := ctx.instanceLocation, baseUri := ctx.baseUri,
        schemaPointer := JsonPointer.empty, spec := ctx.spec, dynamicScope := ctx.dynamicScope } :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h1 := OutcomesAgree.validates_iff
    (SchemaAnnotEquiv.allOf_idem ha s reg ctx.baseUri ctx.dynamicScope ctx.instanceLocation v)
  have hL := validates_of_sameSemCtx reg hbase (mkAllOf [s, s]) v
  have hR := validates_of_sameSemCtx reg (sameSemCtx_trans (sameSemCtx_enterSubschema_kws reg (sameSemCtx_symm hbase) [] [] s) hsem) s v
  exact hL.trans (h1.trans hR)

/-- **Generalized Idempotence of `allOf`**: `{ "allOf": [s, s] } ≡ s` for ANY `noRootId` schema `s`! -/
theorem allOf_idem {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAllOf [s, s]) s :=
  fun v => validates_allOf_idem_iff Registry.empty _ ha (sameSemCtx_enterSubschema_of_noRootId _ _ [] hn) v

/-- **Generalized Idempotence of `anyOf` (Full Spec, Arbitrary Registry & Context)**:
`{ "anyOf": [s, s] } ≡ s` for ANY schema `s` preserving semantic context (`SameSemCtx`). -/
theorem validates_anyOf_idem_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) (v : Value) :
    Validates reg ctx (mkAnyOf [s, s]) v ↔ Validates reg ctx s v := by
  have hbase : SameSemCtx ctx
      { instanceLocation := ctx.instanceLocation, baseUri := ctx.baseUri,
        schemaPointer := JsonPointer.empty, spec := ctx.spec, dynamicScope := ctx.dynamicScope } :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h1 := OutcomesAgree.validates_iff
    (SchemaAnnotEquiv.anyOf_idem ha s reg ctx.baseUri ctx.dynamicScope ctx.instanceLocation v)
  have hL := validates_of_sameSemCtx reg hbase (mkAnyOf [s, s]) v
  have hR := validates_of_sameSemCtx reg (sameSemCtx_trans (sameSemCtx_enterSubschema_kws reg (sameSemCtx_symm hbase) [] [] s) hsem) s v
  exact hL.trans (h1.trans hR)

/-- **Generalized Idempotence of `anyOf`**: `{ "anyOf": [s, s] } ≡ s` for ANY `noRootId` schema `s`! -/
theorem anyOf_idem {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAnyOf [s, s]) s :=
  fun v => validates_anyOf_idem_iff Registry.empty _ ha (sameSemCtx_enterSubschema_of_noRootId _ _ [] hn) v

/-- **Unconditional Duplicate `oneOf` Unsatisfiability (Full Spec, Arbitrary Registry & Context)**:
`{ "oneOf": [s, s] } ≡ false` for **ANY** `reg`, `ctx`, and schema `s`! -/
theorem validates_oneOf_dup_unsat (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) (v : Value) :
    Validates reg ctx (mkOneOf [s, s]) v ↔ Validates reg ctx (.bool false) v := by
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_mkOneOf_step reg k ctx ha [s, s] v] at hn
      simp only [foldStepIdx, StepResult.map, StepResult.bind] at hn
      cases hs0 : evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs0] at hn; cases hn
      | outOfFuel => rw [hs0] at hn; cases hn
      | ok r0 =>
        rw [hs0] at hn; dsimp only at hn
        cases hs1 : evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs1] at hn; cases hn
        | outOfFuel => rw [hs1] at hn; cases hn
        | ok r1 =>
          rw [hs1] at hn; dsimp only at hn
          have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
            ["oneOf", toString (0 : Nat)] ["oneOf", toString (1 : Nat)] s
          obtain ⟨r1', hr1', hveq, _⟩ := evalFuel_sameSemCtx reg k _ _ s v r0 hsem hs0
          rw [hs1] at hr1'; injection hr1' with hr1'; subst hr1'
          rw [← hveq] at hn
          cases hr0 : r0.valid <;> simp [hr0, EvalOutcome.fail] at hn <;> (subst hn; cases hv)
  · intro hf; exact absurd hf (not_validates_bool_false _ _ v)

/-- **Unconditional Duplicate `oneOf` Unsatisfiability**: `{ "oneOf": [s, s] } ≡ false` for
**ANY** schema `s` (even with `$id`, `$ref`, `$dynamicRef`, `unevaluated*`, or recursion!). -/
theorem oneOf_dup_unsat {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaEquiv spec (mkOneOf [s, s]) (.bool false) :=
  fun v => validates_oneOf_dup_unsat Registry.empty _ ha s v

/-- **Unconditional Distributivity (Full Spec, Arbitrary Registry & Context)**:
`allOf [s1, anyOf [s2, s3]] ≡ anyOf [allOf [s1, s2], allOf [s1, s3]]`. -/
theorem validates_allOf_anyOf_distrib_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s1 s2 s3 : Schema) (v : Value) :
    Validates reg ctx (mkAllOf [s1, mkAnyOf [s2, s3]]) v ↔
    Validates reg ctx (mkAnyOf [mkAllOf [s1, s2], mkAllOf [s1, s3]]) v := by
  have hctxAll : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAllOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAllOf ss) rfl
  have hctxAny : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAnyOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAnyOf ss) rfl
  have hmono : ∀ {m n : Nat} {s : Schema} {r : EvalOutcome}, m ≤ n →
      evalFuel reg m (ctx.enterSubschema reg [] s) s v = .ok r →
      evalFuel reg n (ctx.enterSubschema reg [] s) s v = .ok r := by
    intro m n s r hle h; have hm := evalFuel_mono reg hle (ctx.enterSubschema reg [] s) s v; rw [h] at hm; exact hm
  have hmkAll : ∀ (k : Nat) (a b : Schema) (ra rb : EvalOutcome),
      evalFuel reg k (ctx.enterSubschema reg [] a) a v = .ok ra →
      evalFuel reg k (ctx.enterSubschema reg [] b) b v = .ok rb →
      ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAllOf [a, b])) (mkAllOf [a, b]) v = .ok r ∧
        (r.valid = true ↔ ra.valid = true ∧ rb.valid = true) := by
    intro k a b ra rb hra hrb
    have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg k ctx ha [a, b] v
    obtain ⟨r', hr'⟩ := hok.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨ra, hra⟩; exact ⟨rb, hrb⟩)
    obtain ⟨r, hr, hveq, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxAll [a, b])) hr'
    refine ⟨r, hr, ?_⟩
    rw [← hveq, hval r' hr']
    constructor
    · intro h; exact ⟨h a List.mem_cons_self ra hra, h b (List.mem_cons_of_mem _ List.mem_cons_self) rb hrb⟩
    · rintro ⟨ha', hb'⟩ s hs r0 hr0; simp at hs; rcases hs with rfl | rfl
      · rw [hra] at hr0; injection hr0 with hr0; subst hr0; exact ha'
      · rw [hrb] at hr0; injection hr0 with hr0; subst hr0; exact hb'
  have hmkAny : ∀ (k : Nat) (a b : Schema) (ra rb : EvalOutcome),
      evalFuel reg k (ctx.enterSubschema reg [] a) a v = .ok ra →
      evalFuel reg k (ctx.enterSubschema reg [] b) b v = .ok rb →
      ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAnyOf [a, b])) (mkAnyOf [a, b]) v = .ok r ∧
        (r.valid = true ↔ ra.valid = true ∨ rb.valid = true) := by
    intro k a b ra rb hra hrb
    have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg k ctx ha [a, b] v
    obtain ⟨r', hr'⟩ := hok.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨ra, hra⟩; exact ⟨rb, hrb⟩)
    obtain ⟨r, hr, hveq, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxAny [a, b])) hr'
    refine ⟨r, hr, ?_⟩
    rw [← hveq, hval r' hr']
    constructor
    · rintro ⟨s, hs, r0, hr0, hrv⟩; simp at hs; rcases hs with rfl | rfl
      · rw [hra] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
      · rw [hrb] at hr0; injection hr0 with hr0; subst hr0; exact Or.inr hrv
    · rintro (ha' | hb')
      · exact ⟨a, List.mem_cons_self, ra, hra, ha'⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rb, hrb, hb'⟩
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg m ctx ha [s1, mkAnyOf [s2, s3]] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r1, hr1⟩ := hsubs s1 List.mem_cons_self
      obtain ⟨r23, hr23⟩ := hsubs (mkAnyOf [s2, s3]) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hr1v := (hval out hn).mp hv s1 List.mem_cons_self r1 hr1
      have hr23v := (hval out hn).mp hv _ (List.mem_cons_of_mem _ List.mem_cons_self) r23 hr23
      obtain ⟨r23', hr23', hv23, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r23 (hctxAny [s2, s3]) hr23
      cases m with
      | zero => cases hr23'
      | succ k =>
        have ⟨h23ok, h23val⟩ := evalFuel_mkAnyOf_exact reg k ctx ha [s2, s3] v
        obtain ⟨r2, hr2⟩ := h23ok.mp ⟨r23', hr23'⟩ s2 List.mem_cons_self
        obtain ⟨r3, hr3⟩ := h23ok.mp ⟨r23', hr23'⟩ s3 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hr23_or : r2.valid = true ∨ r3.valid = true := by
          obtain ⟨s, hs, r0, hr0, hrv⟩ := (h23val r23' hr23').mp (hv23.symm.trans hr23v)
          simp at hs; rcases hs with rfl | rfl
          · rw [hr2] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
          · rw [hr3] at hr0; injection hr0 with hr0; subst hr0; exact Or.inr hrv
        have hr2' := hmono (Nat.le_succ k) hr2
        have hr3' := hmono (Nat.le_succ k) hr3
        obtain ⟨r12, hr12, h12v⟩ := hmkAll (k + 1) s1 s2 r1 r2 hr1 hr2'
        obtain ⟨r13, hr13, h13v⟩ := hmkAll (k + 1) s1 s3 r1 r3 hr1 hr3'
        have ⟨hok', hval'⟩ := evalFuel_mkAnyOf_exact reg (k + 2) ctx ha [mkAllOf [s1, s2], mkAllOf [s1, s3]] v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨r12, hr12⟩; exact ⟨r13, hr13⟩)
        refine ⟨out2, ⟨k + 3, hout2⟩, (hval' out2 hout2).mpr ?_⟩
        rcases hr23_or with h2 | h3
        · exact ⟨_, List.mem_cons_self, r12, hr12, h12v.mpr ⟨hr1v, h2⟩⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, r13, hr13, h13v.mpr ⟨hr1v, h3⟩⟩
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg m ctx ha [mkAllOf [s1, s2], mkAllOf [s1, s3]] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r12, hr12⟩ := hsubs (mkAllOf [s1, s2]) List.mem_cons_self
      obtain ⟨r13, hr13⟩ := hsubs (mkAllOf [s1, s3]) (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨r12', hr12', hv12, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r12 (hctxAll [s1, s2]) hr12
      obtain ⟨r13', hr13', hv13, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r13 (hctxAll [s1, s3]) hr13
      cases m with
      | zero => cases hr12'
      | succ k =>
        have ⟨h12ok, h12val⟩ := evalFuel_mkAllOf_exact reg k ctx ha [s1, s2] v
        have ⟨h13ok, h13val⟩ := evalFuel_mkAllOf_exact reg k ctx ha [s1, s3] v
        obtain ⟨r1, hr1⟩ := h12ok.mp ⟨r12', hr12'⟩ s1 List.mem_cons_self
        obtain ⟨r2, hr2⟩ := h12ok.mp ⟨r12', hr12'⟩ s2 (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨r3, hr3⟩ := h13ok.mp ⟨r13', hr13'⟩ s3 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hr1_and_or : r1.valid = true ∧ (r2.valid = true ∨ r3.valid = true) := by
          obtain ⟨s, hs, r0, hr0, hrv⟩ := (hval out hn).mp hv
          simp at hs; rcases hs with rfl | rfl
          · rw [hr12] at hr0; injection hr0 with hr0; subst hr0
            have h := (h12val r12' hr12').mp (hv12.symm.trans hrv)
            exact ⟨h s1 List.mem_cons_self r1 hr1, Or.inl (h s2 (List.mem_cons_of_mem _ List.mem_cons_self) r2 hr2)⟩
          · rw [hr13] at hr0; injection hr0 with hr0; subst hr0
            have h := (h13val r13' hr13').mp (hv13.symm.trans hrv)
            exact ⟨h s1 List.mem_cons_self r1 hr1, Or.inr (h s3 (List.mem_cons_of_mem _ List.mem_cons_self) r3 hr3)⟩
        obtain ⟨r23, hr23, h23v⟩ := hmkAny k s2 s3 r2 r3 hr2 hr3
        have hr1' := hmono (Nat.le_succ k) hr1
        have ⟨hok', hval'⟩ := evalFuel_mkAllOf_exact reg (k + 1) ctx ha [s1, mkAnyOf [s2, s3]] v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨r1, hr1'⟩; exact ⟨r23, hr23⟩)
        refine ⟨out2, ⟨k + 2, hout2⟩, (hval' out2 hout2).mpr fun s hs r0 hr0 => ?_⟩
        simp at hs; rcases hs with rfl | rfl
        · rw [hr1'] at hr0; injection hr0 with hr0; subst hr0; exact hr1_and_or.1
        · rw [hr23] at hr0; injection hr0 with hr0; subst hr0; exact h23v.mpr hr1_and_or.2

/-- **Unconditional Distributivity**: `allOf [s1, anyOf [s2, s3]] ≡ anyOf [allOf [s1, s2], allOf [s1, s3]]`. -/
theorem allOf_anyOf_distrib {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s1 s2 s3 : Schema) :
    SchemaEquiv spec (mkAllOf [s1, mkAnyOf [s2, s3]])
      (mkAnyOf [mkAllOf [s1, s2], mkAllOf [s1, s3]]) :=
  fun v => validates_allOf_anyOf_distrib_iff Registry.empty _ ha s1 s2 s3 v

/-- **Unconditional Dual Distributivity (Full Spec, Arbitrary Registry & Context)**:
`anyOf [s1, allOf [s2, s3]] ≡ allOf [anyOf [s1, s2], anyOf [s1, s3]]`. -/
theorem validates_anyOf_allOf_distrib_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s1 s2 s3 : Schema) (v : Value) :
    Validates reg ctx (mkAnyOf [s1, mkAllOf [s2, s3]]) v ↔
    Validates reg ctx (mkAllOf [mkAnyOf [s1, s2], mkAnyOf [s1, s3]]) v := by
  have hctxAll : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAllOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAllOf ss) rfl
  have hctxAny : ∀ ss, SameSemCtx (ctx.enterSubschema reg [] (mkAnyOf ss)) ctx := fun ss =>
    sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAnyOf ss) rfl
  have hmono : ∀ {m n : Nat} {s : Schema} {r : EvalOutcome}, m ≤ n →
      evalFuel reg m (ctx.enterSubschema reg [] s) s v = .ok r →
      evalFuel reg n (ctx.enterSubschema reg [] s) s v = .ok r := by
    intro m n s r hle h; have hm := evalFuel_mono reg hle (ctx.enterSubschema reg [] s) s v; rw [h] at hm; exact hm
  have hmkAll : ∀ (k : Nat) (a b : Schema) (ra rb : EvalOutcome),
      evalFuel reg k (ctx.enterSubschema reg [] a) a v = .ok ra →
      evalFuel reg k (ctx.enterSubschema reg [] b) b v = .ok rb →
      ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAllOf [a, b])) (mkAllOf [a, b]) v = .ok r ∧
        (r.valid = true ↔ ra.valid = true ∧ rb.valid = true) := by
    intro k a b ra rb hra hrb
    have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg k ctx ha [a, b] v
    obtain ⟨r', hr'⟩ := hok.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨ra, hra⟩; exact ⟨rb, hrb⟩)
    obtain ⟨r, hr, hveq, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxAll [a, b])) hr'
    refine ⟨r, hr, ?_⟩
    rw [← hveq, hval r' hr']
    constructor
    · intro h; exact ⟨h a List.mem_cons_self ra hra, h b (List.mem_cons_of_mem _ List.mem_cons_self) rb hrb⟩
    · rintro ⟨ha', hb'⟩ s hs r0 hr0; simp at hs; rcases hs with rfl | rfl
      · rw [hra] at hr0; injection hr0 with hr0; subst hr0; exact ha'
      · rw [hrb] at hr0; injection hr0 with hr0; subst hr0; exact hb'
  have hmkAny : ∀ (k : Nat) (a b : Schema) (ra rb : EvalOutcome),
      evalFuel reg k (ctx.enterSubschema reg [] a) a v = .ok ra →
      evalFuel reg k (ctx.enterSubschema reg [] b) b v = .ok rb →
      ∃ r, evalFuel reg (k + 1) (ctx.enterSubschema reg [] (mkAnyOf [a, b])) (mkAnyOf [a, b]) v = .ok r ∧
        (r.valid = true ↔ ra.valid = true ∨ rb.valid = true) := by
    intro k a b ra rb hra hrb
    have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg k ctx ha [a, b] v
    obtain ⟨r', hr'⟩ := hok.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨ra, hra⟩; exact ⟨rb, hrb⟩)
    obtain ⟨r, hr, hveq, _⟩ := evalFuel_sameSemCtx reg _ _ _ _ v r' (sameSemCtx_symm (hctxAny [a, b])) hr'
    refine ⟨r, hr, ?_⟩
    rw [← hveq, hval r' hr']
    constructor
    · rintro ⟨s, hs, r0, hr0, hrv⟩; simp at hs; rcases hs with rfl | rfl
      · rw [hra] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
      · rw [hrb] at hr0; injection hr0 with hr0; subst hr0; exact Or.inr hrv
    · rintro (ha' | hb')
      · exact ⟨a, List.mem_cons_self, ra, hra, ha'⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rb, hrb, hb'⟩
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg m ctx ha [s1, mkAllOf [s2, s3]] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r1, hr1⟩ := hsubs s1 List.mem_cons_self
      obtain ⟨r23, hr23⟩ := hsubs (mkAllOf [s2, s3]) (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨r23', hr23', hv23, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r23 (hctxAll [s2, s3]) hr23
      cases m with
      | zero => cases hr23'
      | succ k =>
        have ⟨h23ok, h23val⟩ := evalFuel_mkAllOf_exact reg k ctx ha [s2, s3] v
        obtain ⟨r2, hr2⟩ := h23ok.mp ⟨r23', hr23'⟩ s2 List.mem_cons_self
        obtain ⟨r3, hr3⟩ := h23ok.mp ⟨r23', hr23'⟩ s3 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hor : r1.valid = true ∨ (r2.valid = true ∧ r3.valid = true) := by
          obtain ⟨s, hs, r0, hr0, hrv⟩ := (hval out hn).mp hv
          simp at hs; rcases hs with rfl | rfl
          · rw [hr1] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
          · rw [hr23] at hr0; injection hr0 with hr0; subst hr0
            have h := (h23val r23' hr23').mp (hv23.symm.trans hrv)
            exact Or.inr ⟨h s2 List.mem_cons_self r2 hr2, h s3 (List.mem_cons_of_mem _ List.mem_cons_self) r3 hr3⟩
        have hr2' := hmono (Nat.le_succ k) hr2
        have hr3' := hmono (Nat.le_succ k) hr3
        obtain ⟨r12, hr12, h12v⟩ := hmkAny (k + 1) s1 s2 r1 r2 hr1 hr2'
        obtain ⟨r13, hr13, h13v⟩ := hmkAny (k + 1) s1 s3 r1 r3 hr1 hr3'
        have ⟨hok', hval'⟩ := evalFuel_mkAllOf_exact reg (k + 2) ctx ha [mkAnyOf [s1, s2], mkAnyOf [s1, s3]] v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨r12, hr12⟩; exact ⟨r13, hr13⟩)
        refine ⟨out2, ⟨k + 3, hout2⟩, (hval' out2 hout2).mpr fun s hs r0 hr0 => ?_⟩
        simp at hs; rcases hs with rfl | rfl
        · rw [hr12] at hr0; injection hr0 with hr0; subst hr0
          exact h12v.mpr (hor.elim Or.inl fun h => Or.inr h.1)
        · rw [hr13] at hr0; injection hr0 with hr0; subst hr0
          exact h13v.mpr (hor.elim Or.inl fun h => Or.inr h.2)
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ m =>
      have ⟨hok, hval⟩ := evalFuel_mkAllOf_exact reg m ctx ha [mkAnyOf [s1, s2], mkAnyOf [s1, s3]] v
      have hsubs := hok.mp ⟨out, hn⟩
      obtain ⟨r12, hr12⟩ := hsubs (mkAnyOf [s1, s2]) List.mem_cons_self
      obtain ⟨r13, hr13⟩ := hsubs (mkAnyOf [s1, s3]) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hr12v := (hval out hn).mp hv _ List.mem_cons_self r12 hr12
      have hr13v := (hval out hn).mp hv _ (List.mem_cons_of_mem _ List.mem_cons_self) r13 hr13
      obtain ⟨r12', hr12', hv12, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r12 (hctxAny [s1, s2]) hr12
      obtain ⟨r13', hr13', hv13, _⟩ := evalFuel_sameSemCtx reg m _ _ _ v r13 (hctxAny [s1, s3]) hr13
      cases m with
      | zero => cases hr12'
      | succ k =>
        have ⟨h12ok, h12val⟩ := evalFuel_mkAnyOf_exact reg k ctx ha [s1, s2] v
        have ⟨h13ok, h13val⟩ := evalFuel_mkAnyOf_exact reg k ctx ha [s1, s3] v
        obtain ⟨r1, hr1⟩ := h12ok.mp ⟨r12', hr12'⟩ s1 List.mem_cons_self
        obtain ⟨r2, hr2⟩ := h12ok.mp ⟨r12', hr12'⟩ s2 (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨r3, hr3⟩ := h13ok.mp ⟨r13', hr13'⟩ s3 (List.mem_cons_of_mem _ List.mem_cons_self)
        have h12_or : r1.valid = true ∨ r2.valid = true := by
          obtain ⟨s, hs, r0, hr0, hrv⟩ := (h12val r12' hr12').mp (hv12.symm.trans hr12v)
          simp at hs; rcases hs with rfl | rfl
          · rw [hr1] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
          · rw [hr2] at hr0; injection hr0 with hr0; subst hr0; exact Or.inr hrv
        have h13_or : r1.valid = true ∨ r3.valid = true := by
          obtain ⟨s, hs, r0, hr0, hrv⟩ := (h13val r13' hr13').mp (hv13.symm.trans hr13v)
          simp at hs; rcases hs with rfl | rfl
          · rw [hr1] at hr0; injection hr0 with hr0; subst hr0; exact Or.inl hrv
          · rw [hr3] at hr0; injection hr0 with hr0; subst hr0; exact Or.inr hrv
        obtain ⟨r23, hr23, h23v⟩ := hmkAll k s2 s3 r2 r3 hr2 hr3
        have hr1' := hmono (Nat.le_succ k) hr1
        have ⟨hok', hval'⟩ := evalFuel_mkAnyOf_exact reg (k + 1) ctx ha [s1, mkAllOf [s2, s3]] v
        obtain ⟨out2, hout2⟩ := hok'.mpr (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact ⟨r1, hr1'⟩; exact ⟨r23, hr23⟩)
        refine ⟨out2, ⟨k + 2, hout2⟩, (hval' out2 hout2).mpr ?_⟩
        rcases h12_or with h1 | h2
        · exact ⟨s1, List.mem_cons_self, r1, hr1', h1⟩
        · rcases h13_or with h1 | h3
          · exact ⟨s1, List.mem_cons_self, r1, hr1', h1⟩
          · exact ⟨mkAllOf [s2, s3], List.mem_cons_of_mem _ List.mem_cons_self, r23, hr23, h23v.mpr ⟨h2, h3⟩⟩

/-- **Unconditional Dual Distributivity**: `anyOf [s1, allOf [s2, s3]] ≡ allOf [anyOf [s1, s2], anyOf [s1, s3]]`. -/
theorem anyOf_allOf_distrib {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s1 s2 s3 : Schema) :
    SchemaEquiv spec (mkAnyOf [s1, mkAllOf [s2, s3]])
      (mkAllOf [mkAnyOf [s1, s2], mkAnyOf [s1, s3]]) :=
  fun v => validates_anyOf_allOf_distrib_iff Registry.empty _ ha s1 s2 s3 v

/-- **Generalized Identity Law (Full Spec, Arbitrary Registry & Context)**:
`{ "allOf": [true, s] } ≡ s` for ANY `SameSemCtx` schema `s`. -/
theorem validates_allOf_true_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) (v : Value) :
    Validates reg ctx (mkAllOf [.bool true, s]) v ↔ Validates reg ctx s v := by
  have hbase : SameSemCtx ctx
      { instanceLocation := ctx.instanceLocation, baseUri := ctx.baseUri,
        schemaPointer := JsonPointer.empty, spec := ctx.spec, dynamicScope := ctx.dynamicScope } :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h1 := OutcomesAgree.validates_iff
    (SchemaAnnotEquiv.allOf_true ha s reg ctx.baseUri ctx.dynamicScope ctx.instanceLocation v)
  have hL := validates_of_sameSemCtx reg hbase (mkAllOf [.bool true, s]) v
  have hR := validates_of_sameSemCtx reg (sameSemCtx_trans (sameSemCtx_enterSubschema_kws reg (sameSemCtx_symm hbase) [] [] s) hsem) s v
  exact hL.trans (h1.trans hR)

/-- **Generalized Identity Law**: `{ "allOf": [true, s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem allOf_true_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAllOf [.bool true, s]) s :=
  fun v => validates_allOf_true_iff Registry.empty _ ha (sameSemCtx_enterSubschema_of_noRootId _ _ [] hn) v

/-- **Unconditional Annihilator Law (Full Spec, Arbitrary Registry & Context)**:
`{ "allOf": [false, s] } ≡ false` for ANY `reg`, `ctx`, and schema `s`! -/
theorem validates_allOf_false_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) (v : Value) :
    Validates reg ctx (mkAllOf [.bool false, s]) v ↔ Validates reg ctx (.bool false) v := by
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hv⟩
    cases n with
    | zero => cases hn
    | succ k =>
      have ⟨_, hval⟩ := evalFuel_mkAllOf_exact reg k ctx ha [.bool false, s] v
      cases k with
      | zero =>
        rw [evalFuel_mkAllOf_step reg 0 ctx ha [.bool false, s] v] at hn
        simp [foldStepIdx, evalFuel, StepResult.map, StepResult.bind] at hn
      | succ m =>
        have hfalse := (hval out hn).mp hv (.bool false) List.mem_cons_self _ rfl
        cases hfalse
  · intro hf; exact absurd hf (not_validates_bool_false _ _ v)

/-- **Unconditional Annihilator Law**: `{ "allOf": [false, s] } ≡ false` for ANY schema `s`! -/
theorem allOf_false_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaEquiv spec (mkAllOf [.bool false, s]) (.bool false) :=
  fun v => validates_allOf_false_iff Registry.empty _ ha s v

/-- **Full-Spec Annihilator Law**: `{ "anyOf": [true, s] } ≡ true` whenever `s` terminates
(holds even with `$ref`, `$dynamicRef`, `unevaluated*`, or guarded recursion). -/
theorem validates_anyOf_true_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} {v : Value} (ht : Terminates reg (ctx.enterSubschema reg [] s) s v) :
    Validates reg ctx (mkAnyOf [.bool true, s]) v ↔ True := by
  simp only [iff_true]
  obtain ⟨r, ⟨k, hr⟩⟩ := ht
  have hr1 : evalFuel reg (k + 1) (ctx.enterSubschema reg [] s) s v = .ok r := by
    have hm := evalFuel_mono reg (Nat.le_succ k) (ctx.enterSubschema reg [] s) s v
    rw [hr] at hm; exact hm
  have ⟨hok, hval⟩ := evalFuel_mkAnyOf_exact reg (k + 1) ctx ha [.bool true, s] v
  obtain ⟨out, hout⟩ := hok.mpr (fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact ⟨EvalOutcome.pass [], rfl⟩
    · exact ⟨r, hr1⟩)
  exact ⟨out, ⟨k + 2, hout⟩, (hval out hout).mpr ⟨.bool true, List.mem_cons_self, EvalOutcome.pass [], rfl, rfl⟩⟩

theorem anyOf_true_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema}
    (ht : ∀ v, Terminates Registry.empty
      ({ instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
         spec := spec, dynamicScope := DynamicScope.singleton "" spec : EvalCtx }.enterSubschema Registry.empty [] s) s v) :
    SchemaEquiv spec (mkAnyOf [.bool true, s]) (.bool true) := by
  intro v; unfold ValidatesClosed
  rw [validates_anyOf_true_iff Registry.empty _ ha (ht v)]
  simp [validates_bool_true]

/-- **Generalized Identity Law (Full Spec, Arbitrary Registry & Context)**:
`{ "anyOf": [false, s] } ≡ s` for ANY `SameSemCtx` schema `s`. -/
theorem validates_anyOf_false_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) (v : Value) :
    Validates reg ctx (mkAnyOf [.bool false, s]) v ↔ Validates reg ctx s v := by
  have hbase : SameSemCtx ctx
      { instanceLocation := ctx.instanceLocation, baseUri := ctx.baseUri,
        schemaPointer := JsonPointer.empty, spec := ctx.spec, dynamicScope := ctx.dynamicScope } :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h1 := OutcomesAgree.validates_iff
    (SchemaAnnotEquiv.anyOf_false ha s reg ctx.baseUri ctx.dynamicScope ctx.instanceLocation v)
  have hL := validates_of_sameSemCtx reg hbase (mkAnyOf [.bool false, s]) v
  have hR := validates_of_sameSemCtx reg (sameSemCtx_trans (sameSemCtx_enterSubschema_kws reg (sameSemCtx_symm hbase) [] [] s) hsem) s v
  exact hL.trans (h1.trans hR)

/-- **Generalized Identity Law**: `{ "anyOf": [false, s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem anyOf_false_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkAnyOf [.bool false, s]) s :=
  fun v => validates_anyOf_false_iff Registry.empty _ ha (sameSemCtx_enterSubschema_of_noRootId _ _ [] hn) v

/-- **Generalized Identity Law (Full Spec, Arbitrary Registry & Context)**:
`{ "oneOf": [false, s] } ≡ s` for ANY `SameSemCtx` schema `s`. -/
theorem validates_oneOf_false_iff (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx) (v : Value) :
    Validates reg ctx (mkOneOf [.bool false, s]) v ↔ Validates reg ctx s v := by
  have hsem1 : SameSemCtx (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) ctx :=
    sameSemCtx_trans (sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx) ["oneOf", toString (1 : Nat)] [] s) hsem
  have hf0 : ∀ m, evalFuel reg (m + 1)
      (ctx.enterSubschema reg ["oneOf", toString (0 : Nat)] (.bool false)) (.bool false) v =
      .ok (EvalOutcome.fail [⟨ctx.instanceLocation,
        (ctx.enterSubschema reg ["oneOf", toString (0 : Nat)] (.bool false)).schemaLocation,
        "$schema", "false schema rejects all instances", []⟩]) := fun _ => rfl
  constructor
  · rintro ⟨out, ⟨n, hn'⟩, hv⟩
    cases n with
    | zero => cases hn'
    | succ k =>
      cases k with
      | zero =>
        rw [evalFuel_mkOneOf_step reg 0 ctx ha [.bool false, s] v] at hn'
        simp [foldStepIdx, evalFuel, StepResult.map, StepResult.bind] at hn'
      | succ m =>
        rw [evalFuel_mkOneOf_step reg (m + 1) ctx ha [.bool false, s] v] at hn'
        simp only [foldStepIdx, hf0 m, StepResult.map, StepResult.bind, EvalOutcome.fail, Bool.false_eq_true, ↓reduceIte] at hn'
        cases hs : evalFuel reg (m + 1) (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs] at hn'; cases hn'
        | outOfFuel => rw [hs] at hn'; cases hn'
        | ok r =>
          rw [hs] at hn'; dsimp only at hn'
          cases hrv : r.valid with
          | false => simp [hrv] at hn'; subst hn'; cases hv
          | true => exact (validates_of_sameSemCtx reg hsem1 s v).mp ⟨r, ⟨m + 1, hs⟩, hrv⟩
  · intro hv
    obtain ⟨r, ⟨k, hr⟩, hrv⟩ := (validates_of_sameSemCtx reg hsem1 s v).mpr hv
    have hr1 : evalFuel reg (k + 1) (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v = .ok r := by
      have hm := evalFuel_mono reg (Nat.le_succ k)
        (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v
      rw [hr] at hm; exact hm
    refine ⟨EvalOutcome.pass (r.annotations ++ collectDirectAnnotations ctx { oneOf := some [.bool false, s] } v),
      ⟨k + 2, ?_⟩, rfl⟩
    rw [evalFuel_mkOneOf_step reg (k + 1) ctx ha [.bool false, s] v]
    simp only [foldStepIdx, hf0 k, hr1, hrv, StepResult.map, StepResult.bind, EvalOutcome.fail,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]; rfl

/-- **Generalized Identity Law**: `{ "oneOf": [false, s] } ≡ s` for ANY `noRootId` schema `s`. -/
theorem oneOf_false_equiv {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    SchemaEquiv spec (mkOneOf [.bool false, s]) s :=
  fun v => validates_oneOf_false_iff Registry.empty _ ha (sameSemCtx_enterSubschema_of_noRootId _ _ [] hn) v

/-- **Unconditional XOR-with-True Law (Full Spec, Arbitrary Registry & Context)**:
`{ "oneOf": [true, s] } ≡ { "not": s }` for ANY `reg`, `ctx`, and schema `s`! -/
theorem validates_oneOf_true_iff_not (reg : Registry) (ctx : EvalCtx)
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) (v : Value) :
    Validates reg ctx (mkOneOf [.bool true, s]) v ↔ Validates reg ctx (mkNot s) v := by
  have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
    ["oneOf", toString (1 : Nat)] ["not"] s
  constructor
  · rintro ⟨out, ⟨n, hn'⟩, hv⟩
    cases n with
    | zero => cases hn'
    | succ k =>
      cases k with
      | zero =>
        rw [evalFuel_mkOneOf_step reg 0 ctx ha [.bool true, s] v] at hn'
        simp [foldStepIdx, evalFuel, StepResult.map, StepResult.bind] at hn'
      | succ m =>
        rw [evalFuel_mkOneOf_step reg (m + 1) ctx ha [.bool true, s] v] at hn'
        have ht0 : evalFuel reg (m + 1) (ctx.enterSubschema reg ["oneOf", toString (0 : Nat)] (.bool true)) (.bool true) v =
            .ok (EvalOutcome.pass []) := rfl
        simp only [foldStepIdx, ht0, StepResult.map, StepResult.bind, EvalOutcome.pass, ↓reduceIte] at hn'
        cases hs : evalFuel reg (m + 1) (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs] at hn'; cases hn'
        | outOfFuel => rw [hs] at hn'; cases hn'
        | ok r =>
          rw [hs] at hn'; dsimp only at hn'
          cases hrv : r.valid with
          | true => simp [hrv, EvalOutcome.fail] at hn'; subst hn'; cases hv
          | false =>
            obtain ⟨r2, hr2, hveq, _⟩ := evalFuel_sameSemCtx reg (m + 1) _ _ s v r hsem hs
            have hr2f : r2.valid = false := hveq.symm.trans hrv
            exact ⟨_, ⟨m + 2, by rw [evalFuel_mkNot_step reg (m + 1) ctx ha s v, hr2]; simp [hr2f, StepResult.map]; rfl⟩, rfl⟩
  · rintro ⟨out, ⟨n, hn'⟩, hv⟩
    cases n with
    | zero => cases hn'
    | succ k =>
      rw [evalFuel_mkNot_step reg k ctx ha s v] at hn'
      obtain ⟨r2, hr2, houtEq⟩ := stepResult_map_ok' hn'
      subst houtEq
      have hr2f : r2.valid = false := by cases h : r2.valid <;> simp [h, EvalOutcome.fail] at hv ⊢
      obtain ⟨r, hr, hveq, _⟩ := evalFuel_sameSemCtx reg k _ _ s v r2 (sameSemCtx_symm hsem) hr2
      have hrf : r.valid = false := hveq.symm.trans hr2f
      have hr1 : evalFuel reg (k + 1) (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v = .ok r := by
        have hm := evalFuel_mono reg (Nat.le_succ k)
          (ctx.enterSubschema reg ["oneOf", toString (1 : Nat)] s) s v
        rw [hr] at hm; exact hm
      refine ⟨EvalOutcome.pass (collectDirectAnnotations ctx { oneOf := some [.bool true, s] } v),
        ⟨k + 2, ?_⟩, rfl⟩
      rw [evalFuel_mkOneOf_step reg (k + 1) ctx ha [.bool true, s] v]
      have ht0 : evalFuel reg (k + 1) (ctx.enterSubschema reg ["oneOf", toString (0 : Nat)] (.bool true)) (.bool true) v =
          .ok (EvalOutcome.pass []) := rfl
      simp only [foldStepIdx, ht0, hr1, hrf, StepResult.map, StepResult.bind, EvalOutcome.pass,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]; rfl

/-- **Unconditional XOR-with-True Law**: `{ "oneOf": [true, s] } ≡ { "not": s }` for ANY schema `s`! -/
theorem oneOf_true_equiv_not {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaEquiv spec (mkOneOf [.bool true, s]) (mkNot s) :=
  fun v => validates_oneOf_true_iff_not Registry.empty _ ha s v

/-! ### 5. Type, Enum, Bound, Length, Size, Required & MultipleOf Subsumption Theorems -/

/-- `{ "type": "integer" }` is subsumed by `{ "type": "number" }`. -/
theorem integer_subsumes_number (spec : Specification) :
    SchemaSubsumes spec (mkType .integer) (mkType .number) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkType at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkTypeB, SimpleType.matchesB] at hv ⊢

/-- Subset monotonicity of union `type`: if `ts1 ⊆ ts2`, then `{ "type": ts1 } ⊆ { "type": ts2 }`. -/
theorem type_subset_subsumes (spec : Specification) {ts1 ts2 : List SimpleType}
    (hsub : ∀ t ∈ ts1, t ∈ ts2) :
    SchemaSubsumes spec (mkTypes ts1) (mkTypes ts2) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkTypes at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    have hct : checkTypeB ts1 v = true → checkTypeB ts2 v = true := fun h => by
      rcases List.any_eq_true.mp h with ⟨t, hm, htm⟩
      exact List.any_eq_true.mpr ⟨t, hsub t hm, htm⟩
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool] at hv ⊢ <;> exact hct hv

/-- **Completeness of JSON's 6 Primitive Types**:
`{ "type": ["null", "boolean", "object", "array", "number", "string"] } ≡ true`. -/
theorem type_all_six_equiv_true (spec : Specification) :
    SchemaEquiv spec (mkTypes [.null, .boolean, .object, .array, .number, .string]) (.bool true) := by
  apply schemaEquiv_of_evalFast rfl rfl rfl rfl
  intro v
  unfold mkTypes
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, evalFastNoAnnot_bool']
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkTypeB, SimpleType.matchesB]

/-- **Disjoint JSON Types Are Unsatisfiable**: for any two distinct types `t1 ≠ t2` that are not
the `{number, integer}` pair, `{ "allOf": [{ "type": t1 }, { "type": t2 }] } ≡ false`. -/
theorem type_disjoint_unsat {spec : Specification}
    (hv : spec.vocabularies.validation = true) (ha : spec.vocabularies.applicator = true)
    {t1 t2 : SimpleType} (hne : t1 ≠ t2)
    (hni1 : ¬(t1 = .number ∧ t2 = .integer)) (hni2 : ¬(t1 = .integer ∧ t2 = .number)) :
    SchemaEquiv spec (mkAllOf [mkType t1, mkType t2]) (.bool false) := by
  apply schemaEquiv_of_evalFast
    (mkAllOf_mayNeed fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl)
    (noVocabSwitch_imp_noSub _ (mkAllOf_noVocab fun x hx => by
      simp at hx; rcases hx with rfl | rfl <;> (rw [mkType, noVocabSwitch_obj_unfold]; rfl)))
    rfl rfl
  intro v
  rw [evalFast_mkAllOf ha, evalFastNoAnnot_bool']
  simp only [List.all_cons, List.all_nil, Bool.and_true, mkType, evalFastNoAnnot_obj_unfold,
    evalValidationFast_eq]
  cases t1 <;> cases t2 <;> cases v <;>
    simp [evalValidationB, hv, ha, optBool, checkTypeB, SimpleType.matchesB] at hne hni1 hni2 ⊢

/-- **Generalized JSON-Equivalence Monotonicity of `enum`**: if every element of `es1` is
JSON-equivalent (`Value.eqv`, e.g. `1.0` ≈ `1` or permuted object keys) to some element of `es2`,
then `{ "enum": es1 } ⊆ { "enum": es2 }`! -/
theorem enum_eqv_subset_subsumes (spec : Specification) {es1 es2 : List Value}
    (hsub : ∀ e1 ∈ es1, ∃ e2 ∈ es2, e1.eqv e2) :
    SchemaSubsumes spec (mkEnum es1) (mkEnum es2) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkEnum at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    have hce : checkEnumB es1 v = true → checkEnumB es2 v = true := fun h => by
      rcases List.any_eq_true.mp h with ⟨e1, hm1, heq1⟩
      rcases hsub e1 hm1 with ⟨e2, hm2, he12⟩
      exact List.any_eq_true.mpr ⟨e2, hm2,
        (Value.eqvB_iff_eqv v e2).mpr (Value.eqv_trans ((Value.eqvB_iff_eqv v e1).mp heq1) he12)⟩
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool] at hv ⊢ <;> exact hce hv

/-- Subset monotonicity of `enum`: if `es1 ⊆ es2`, then `{ "enum": es1 } ⊆ { "enum": es2 }`. -/
theorem enum_subset_subsumes (spec : Specification) {es1 es2 : List Value}
    (hsub : ∀ e ∈ es1, e ∈ es2) :
    SchemaSubsumes spec (mkEnum es1) (mkEnum es2) :=
  enum_eqv_subset_subsumes spec fun e he => ⟨e, hsub e he, Value.eqv_refl e⟩

/-- Permutation invariance of `enum`: `{ "enum": es1 } ≡ { "enum": es2 }` whenever `es1.Perm es2`. -/
theorem enum_perm_equiv (spec : Specification) {es1 es2 : List Value} (hperm : es1.Perm es2) :
    SchemaEquiv spec (mkEnum es1) (mkEnum es2) :=
  SchemaSubsumes.antisymm_equiv
    (enum_subset_subsumes spec fun _ h => hperm.subset h)
    (enum_subset_subsumes spec fun _ h => hperm.symm.subset h)

/-- `{ "exclusiveMinimum": d }` is subsumed by `{ "minimum": d }`. -/
theorem exclusiveMin_subsumes_min (spec : Specification) (d : Decimal) :
    SchemaSubsumes spec (mkExclMin d) (mkMin d) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkExclMin at hv; unfold mkMin
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkExclusiveMinimumB, checkMinimumB] at hv ⊢
    · exact (Decimal.bleFast_iff_le d _).mpr (Decimal.le_of_lt ((Decimal.bltFast_iff_lt d _).mp hv))
    · exact (Decimal.bleFast_iff_le d _).mpr (Decimal.le_of_lt ((Decimal.bltFast_iff_lt d _).mp hv))

/-- `{ "exclusiveMaximum": d }` is subsumed by `{ "maximum": d }`. -/
theorem exclusiveMax_subsumes_max (spec : Specification) (d : Decimal) :
    SchemaSubsumes spec (mkExclMax d) (mkMax d) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkExclMax at hv; unfold mkMax
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkExclusiveMaximumB, checkMaximumB] at hv ⊢
    · exact (Decimal.bleFast_iff_le _ d).mpr (Decimal.le_of_lt ((Decimal.bltFast_iff_lt _ d).mp hv))
    · exact (Decimal.bleFast_iff_le _ d).mpr (Decimal.le_of_lt ((Decimal.bltFast_iff_lt _ d).mp hv))

/-- Monotonicity of `minimum`: if `a ≤ b`, then `{ "minimum": b } ⊆ { "minimum": a }`. -/
theorem min_monotonic (spec : Specification) {a b : Decimal} (hle : a.le b) :
    SchemaSubsumes spec (mkMin b) (mkMin a) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkMin at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMinimumB] at hv ⊢
    · exact (Decimal.bleFast_iff_le a _).mpr (Decimal.le_trans hle ((Decimal.bleFast_iff_le b _).mp hv))
    · exact (Decimal.bleFast_iff_le a _).mpr (Decimal.le_trans hle ((Decimal.bleFast_iff_le b _).mp hv))

/-- Monotonicity of `maximum`: if `a ≤ b`, then `{ "maximum": a } ⊆ { "maximum": b }`. -/
theorem max_monotonic (spec : Specification) {a b : Decimal} (hle : a.le b) :
    SchemaSubsumes spec (mkMax a) (mkMax b) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv
  unfold mkMax at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMaximumB] at hv ⊢
    · exact (Decimal.bleFast_iff_le _ b).mpr (Decimal.le_trans ((Decimal.bleFast_iff_le _ a).mp hv) hle)
    · exact (Decimal.bleFast_iff_le _ b).mpr (Decimal.le_trans ((Decimal.bleFast_iff_le _ a).mp hv) hle)

/-- `{ "const": c } ≡ { "enum": [c] }`. -/
theorem const_equiv_singleton_enum (spec : Specification) (c : Value) :
    SchemaEquiv spec (mkConst c) (mkEnum [c]) := by
  apply schemaEquiv_of_evalFast rfl rfl rfl rfl
  intro v
  unfold mkConst mkEnum
  rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold, evalValidationFast_eq, evalValidationFast_eq]
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkConstB, checkEnumB]

/-- Contradictory numeric bounds under `type: "number"` collapse to `false`. -/
theorem unsat_num_bounds_equiv_false {spec : Specification} (hv : spec.vocabularies.validation = true)
    {lo hi : Decimal} (hlt : hi.lt lo) :
    SchemaEquiv spec (.obj { «type» := some [.number], minimum := some lo, maximum := some hi }) (.bool false) := by
  apply schemaEquiv_of_evalFast rfl rfl rfl rfl
  intro v
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, evalFastNoAnnot_bool']
  cases v with
  | num n =>
    have hfalse : (lo.bleFast n && n.bleFast hi) = false := by
      cases h1 : lo.bleFast n with
      | false => rfl
      | true =>
        cases h2 : n.bleFast hi with
        | false => rfl
        | true =>
          have hle1 := (Decimal.bleFast_iff_le lo n).mp h1
          have hle2 := (Decimal.bleFast_iff_le n hi).mp h2
          exact absurd (Decimal.lt_of_le_of_lt (Decimal.le_trans hle1 hle2) hlt) (Decimal.lt_irrefl lo)
    simp only [evalValidationB, hv, optBool, checkTypeB, checkMinimumB, checkMaximumB,
      SimpleType.matchesB, List.any_cons, List.any_nil, Bool.or_false, Bool.true_and, Bool.and_true]
    cases h1 : n.bleFast hi <;> cases h2 : lo.bleFast n <;> simp_all
  | null | bool _ | str _ | arr _ | obj _ =>
    simp [evalValidationB, hv, optBool, checkTypeB, SimpleType.matchesB]

/-- Monotonicity of `minLength`: if `a ≤ b`, `{ "minLength": b } ⊆ { "minLength": a }`. -/
theorem minLength_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMinLength b) (mkMinLength a) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMinLength at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMinLengthB] at hv ⊢ <;> omega

/-- Monotonicity of `maxLength`: if `a ≤ b`, `{ "maxLength": a } ⊆ { "maxLength": b }`. -/
theorem maxLength_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMaxLength a) (mkMaxLength b) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMaxLength at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMaxLengthB] at hv ⊢ <;> omega

/-- Monotonicity of `minItems`: if `a ≤ b`, `{ "minItems": b } ⊆ { "minItems": a }`. -/
theorem minItems_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMinItems b) (mkMinItems a) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMinItems at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMinItemsB] at hv ⊢ <;> omega

/-- Monotonicity of `maxItems`: if `a ≤ b`, `{ "maxItems": a } ⊆ { "maxItems": b }`. -/
theorem maxItems_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMaxItems a) (mkMaxItems b) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMaxItems at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMaxItemsB] at hv ⊢ <;> omega

/-- Monotonicity of `minProperties`: if `a ≤ b`, `{ "minProperties": b } ⊆ { "minProperties": a }`. -/
theorem minProperties_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMinProperties b) (mkMinProperties a) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMinProperties at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMinPropertiesB] at hv ⊢ <;> omega

/-- Monotonicity of `maxProperties`: if `a ≤ b`, `{ "maxProperties": a } ⊆ { "maxProperties": b }`. -/
theorem maxProperties_monotonic (spec : Specification) {a b : Nat} (hle : a ≤ b) :
    SchemaSubsumes spec (mkMaxProperties a) (mkMaxProperties b) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMaxProperties at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMaxPropertiesB] at hv ⊢ <;> omega

/-- Monotonicity of `required`: requiring more keys is more restrictive (`r2 ⊆ r1 → required r1 ⊆ required r2`). -/
theorem required_subset_subsumes (spec : Specification) {r1 r2 : List String}
    (hsub : ∀ k ∈ r2, k ∈ r1) :
    SchemaSubsumes spec (mkRequired r1) (mkRequired r2) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkRequired at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkRequiredB] at hv ⊢ <;>
      exact fun k hk => hv k (hsub k hk)

/-- **Divisibility Subsumption for `multipleOf`**: if `d1` is a multiple of positive `d2`
(e.g., `multipleOf: 6` and `multipleOf: 3`), then `{ "multipleOf": d1 } ⊆ { "multipleOf": d2 }`.
(Note: `0 < d1.mantissa` is not needed — when `d1.mantissa ≤ 0`, `multipleOf` rejects all numbers vacuously.) -/
theorem multipleOf_div_subsumes (spec : Specification) {d1 d2 : Decimal}
    (hp2 : 0 < d2.mantissa) (hdiv : d1.isMultipleOf d2) :
    SchemaSubsumes spec (mkMultipleOf d1) (mkMultipleOf d2) := by
  apply schemaSubsumes_of_evalFast rfl rfl rfl rfl
  intro v hv; unfold mkMultipleOf at hv ⊢
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq] at hv ⊢
  cases hval : spec.vocabularies.validation with
  | false => cases spec.vocabularies.applicator <;> cases v <;> simp [evalValidationB, hval]
  | true =>
    have hstep : ∀ n : Decimal, n.isMultipleOfB d1 = true → n.isMultipleOfB d2 = true := by
      intro n hn
      by_cases hp1 : 0 < d1.mantissa
      · exact (Decimal.isMultipleOfB_iff n d2 hp2).mpr
          (Decimal.isMultipleOf_trans ((Decimal.isMultipleOfB_iff n d1 hp1).mp hn) hdiv)
      · have hle : d1.mantissa ≤ 0 := by omega
        simp [Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle] at hn
    cases spec.vocabularies.applicator <;> cases v <;>
      simp [evalValidationB, hval, optBool, checkMultipleOfB] at hv ⊢
    · exact hstep _ hv
    · exact hstep _ hv

/-! ### 6. Full-Spec Representation Invariance & Dialect Agreement Theorems -/

/--
**Master Full-Spec JSON Numeric Equivalence Invariance (`1 == 1.0 == 1.00`)**:
For **ANY** schema `s` (ZERO restrictions — works with `$ref`, `$dynamicRef`,
`unevaluatedProperties`, `unevaluatedItems`, and recursive schemas!), mathematically equal
JSON numbers validate identically under `ValidatesClosed`.
-/
theorem validatesClosed_of_decimal_eqv (spec : Specification) (s : Schema)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    ValidatesClosed spec s (.num d1) ↔ ValidatesClosed spec s (.num d2) :=
  validatesClosed_of_value_eqv spec s (by simp [Value.WellFormed]) (by simp [Value.WellFormed])
    (by rw [Value.eqv.eq_def]; exact he)

/--
**Master Full-Spec JSON Object Key-Order Invariance**:
For **ANY** schema `s` (ZERO restrictions — works with `$ref`, `$dynamicRef`,
`unevaluatedProperties`, `unevaluatedItems`, and recursive schemas!), permuting the keys of
a well-formed unique-key JSON object never changes validity under `ValidatesClosed`.
(Uniqueness of keys in `fs2` is derived automatically from `hwf1` and `hperm`!)
-/
theorem validatesClosed_of_obj_perm (spec : Specification) (s : Schema)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    ValidatesClosed spec s (.obj fs1) ↔ ValidatesClosed spec s (.obj fs2) := by
  have hwf1' := Value.wellFormed_obj_iff.mp hwf1
  have h2 : Value.UniqueKeys fs2 := Value.uniqueKeys_of_perm hwf1'.1 hperm
  have hwf2 : (Value.obj fs2).WellFormed :=
    Value.wellFormed_obj_iff.mpr ⟨h2, fun kv hm => hwf1'.2 kv (hperm.symm.subset hm)⟩
  exact validatesClosed_of_value_eqv spec s hwf1 hwf2 (Value.obj_eqv_of_perm hwf1'.1 hperm)

/-! ### 7. Verified Optimization Equivalence Re-Exports -/

theorem simplify_equiv (spec : Specification) (s : Schema)
    (hv : spec.vocabularies.validation = true) (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    SchemaEquiv spec (simplify s) s :=
  fun v => simplify_validatesClosed_iff spec s v hv ha hno hns

theorem tightenBounds_equiv (spec : Specification) (s : Schema)
    (hv : spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    SchemaEquiv spec (tightenBounds s) s :=
  fun v => tightenBounds_validates_iff Registry.empty
    { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
      spec := spec, dynamicScope := DynamicScope.singleton "" spec }
    s v hv hno hns

theorem pruneDeadKeywords_equiv (spec : Specification) (s : Schema)
    (hv : spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    SchemaEquiv spec (pruneDeadKeywords s) s :=
  fun v => pruneDeadKeywords_validates_iff Registry.empty
    { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
      spec := spec, dynamicScope := DynamicScope.singleton "" spec }
    s v hv hno hns

theorem simplifyBool_equiv (spec : Specification) (s : Schema)
    (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    SchemaEquiv spec (simplifyBool s) s :=
  fun v => simplifyBool_validates_iff Registry.empty
    { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
      spec := spec, dynamicScope := DynamicScope.singleton "" spec }
    s v ha hno hns

theorem compiled_validates_iff (spec : Specification) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    evalCompiled (compilePure spec.vocabularies s) v = true ↔ ValidatesClosed spec s v :=
  evalCompiled_iff_validatesClosed spec s v hno hns

/-! ### 8. Lifted Dialect-Specific Theorems (`Draft202012.Schema` & `V1.Schema`) -/

/-- Full-spec nested JSON equivalence invariance on `Draft202012.Schema` (ZERO restrictions on `s`). -/
theorem draft202012_of_value_eqv (s : Draft202012.Schema)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    Draft202012.ValidatesClosed s v1 ↔ Draft202012.ValidatesClosed s v2 :=
  validatesClosed_of_value_eqv Specification.draft202012 s.toCore hwf1 hwf2 heqv

/-- Full-spec numeric equivalence invariance on `Draft202012.Schema` (ZERO restrictions on `s`). -/
theorem draft202012_of_decimal_eqv (s : Draft202012.Schema)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    Draft202012.ValidatesClosed s (.num d1) ↔ Draft202012.ValidatesClosed s (.num d2) :=
  validatesClosed_of_decimal_eqv Specification.draft202012 s.toCore he

/-- Full-spec key-order invariance on `Draft202012.Schema` (ZERO restrictions on `s`). -/
theorem draft202012_of_obj_perm (s : Draft202012.Schema)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    Draft202012.ValidatesClosed s (.obj fs1) ↔ Draft202012.ValidatesClosed s (.obj fs2) :=
  validatesClosed_of_obj_perm Specification.draft202012 s.toCore hwf1 hperm

/-- Full-spec nested JSON equivalence invariance on `V1.Schema` (ZERO restrictions on `s`). -/
theorem v1_of_value_eqv (s : V1.Schema)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    V1.ValidatesClosed s v1 ↔ V1.ValidatesClosed s v2 :=
  validatesClosed_of_value_eqv Specification.v1 s.toCore hwf1 hwf2 heqv

/-- Full-spec numeric equivalence invariance on `V1.Schema` (ZERO restrictions on `s`). -/
theorem v1_of_decimal_eqv (s : V1.Schema)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    V1.ValidatesClosed s (.num d1) ↔ V1.ValidatesClosed s (.num d2) :=
  validatesClosed_of_decimal_eqv Specification.v1 s.toCore he

/-- Full-spec key-order invariance on `V1.Schema` (ZERO restrictions on `s`). -/
theorem v1_of_obj_perm (s : V1.Schema)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    V1.ValidatesClosed s (.obj fs1) ↔ V1.ValidatesClosed s (.obj fs2) :=
  validatesClosed_of_obj_perm Specification.v1 s.toCore hwf1 hperm

/-- **Dialect Agreement (Draft 2020-12 → v1)**: any self-contained `Draft202012.Schema` without
embedded `$id`+`$schema` switches validates identically under Draft 2020-12 and v1. -/
theorem draft202012_schema_iff_v1 (s : Draft202012.Schema) (v : Value)
    (hsc : s.toCore.isSelfContained = true) (hns : noSubDialectSwitch s.toCore = true) :
    Draft202012.ValidatesClosed s v ↔ ValidatesClosed Specification.v1 s.toCore v :=
  draft202012_iff_v1_of_selfContained s.toCore v hsc hns

/-- **Dialect Agreement (v1 → Draft 2020-12)**: any self-contained `V1.Schema` without
embedded `$id`+`$schema` switches validates identically under v1 and Draft 2020-12. -/
theorem v1_schema_iff_draft202012 (s : V1.Schema) (v : Value)
    (hsc : s.toCore.isSelfContained = true) (hns : noSubDialectSwitch s.toCore = true) :
    V1.ValidatesClosed s v ↔ ValidatesClosed Specification.draft202012 s.toCore v :=
  (draft202012_iff_v1_of_selfContained s.toCore v hsc hns).symm

/-- **Recursive Dialect Agreement (Draft 2020-12 ↔ v1)**: re-export of `Spec.draft202012_iff_v1_recursive`
supporting arbitrary recursive `"$ref": "#"`, `#/$defs/...`, AND `unevaluatedProperties`/`unevaluatedItems`! -/
theorem recursive_draft202012_iff_v1 (baseUri : String) (root : Schema) (v : Value)
    (hnd : noDynamicRef root = true)
    (hns : noSubDialectSwitch root = true)
    (hdefs : defsDialectSafe root = true) :
    Validates (mkRecursiveRegistry baseUri Specification.draft202012 root)
              (mkRecursiveCtx baseUri Specification.draft202012) root v ↔
    Validates (mkRecursiveRegistry baseUri Specification.v1 root)
              (mkRecursiveCtx baseUri Specification.v1) root v :=
  draft202012_iff_v1_recursive baseUri root v hnd hns hdefs

/-- **Annotation-Aware Context Congruence Re-Export**: replacing `s1` with `s2` anywhere inside
an arbitrary multi-layer dialect-preserving 17-keyword `SchemaCtx` (including embedded `$id`
frames with `schemaUri = none` and `unevaluatedProperties`/`unevaluatedItems`!) preserves both
validity AND annotations whenever `SchemaAnnotEquiv spec s1 s2`. -/
theorem annot_equiv_congr_ctx {spec : Specification} (C : SchemaCtx)
    (hnd : C.noDialectSwitch = true) {s1 s2 : Schema} (h : SchemaAnnotEquiv spec s1 s2) :
    SchemaAnnotEquiv spec (C.plug s1) (C.plug s2) :=
  SchemaAnnotEquiv.congr_ctx C hnd h

end Jsonschema.Theorems
