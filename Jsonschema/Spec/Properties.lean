module

public import Jsonschema.Spec.Semantics

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Fundamental Meta-Theorems of the Full JSON Schema Specification

Proves three deep, unrestricted structural theorems directly against the full declarative
specification (`evalFuel` / `EvaluatesTo` / `Validates`), covering **all** keywords including
`$ref`, `$dynamicRef`, `unevaluatedProperties`, `unevaluatedItems`, annotations, and recursion:

1. **Schema-Pointer Irrelevance** (`evalFuel_schemaPointer_irrel`, `validates_schemaPointer_irrel`):
   Changing `ctx.schemaPointer` never changes validity, termination, or evaluated-item /
   evaluated-property annotations — for *every* registry, context, schema, and value.
2. **Master Full-Spec JSON Equivalence Invariance** (`evalFuel_of_value_eqv`, `validates_of_value_eqv`):
   Any two well-formed, semantically equal JSON values (`1 == 1.00`, key-order permuted objects,
   arbitrarily nested inside arrays and objects) validate identically under *every* schema
   (including schemas using `$ref`, `$dynamicRef`, `unevaluatedProperties`, `unevaluatedItems`,
   and recursion).
3. **Draft 2020-12 / JSON Schema v1 Dialect Agreement** (`evalFuel_dialect_irrel_of_selfContained`,
   `draft202012_iff_v1_of_selfContained`):
   Draft 2020-12 and v1 produce the *exact* same `EvalOutcome` (validity, annotations, and errors)
   on every self-contained schema without embedded `$id`/`$schema` switches — including schemas
   using `unevaluatedProperties`, `unevaluatedItems`, metadata, format, content, and unknown keywords.
-/

/-! ### 0. Reusable Helpers for `ObjAcc`, `AnnotsEvalEquiv`, and `foldStep` -/

/-- Equivalence of two `ObjAcc` states: identical validity and evaluation-equivalent annotations. -/
def ObjAccEquiv (a1 a2 : ObjAcc) : Prop :=
  a1.valid = a2.valid ∧ Annotation.AnnotsEvalEquiv a1.annots a2.annots

theorem objAccEquiv_refl (a : ObjAcc) : ObjAccEquiv a a :=
  ⟨rfl, Annotation.AnnotsEvalEquiv.refl _⟩

theorem objAccEquiv_symm {a1 a2 : ObjAcc} (h : ObjAccEquiv a1 a2) : ObjAccEquiv a2 a1 :=
  ⟨h.1.symm, Annotation.AnnotsEvalEquiv.symm h.2⟩

theorem objAccEquiv_trans {a1 a2 a3 : ObjAcc} (h1 : ObjAccEquiv a1 a2) (h2 : ObjAccEquiv a2 a3) :
    ObjAccEquiv a1 a3 :=
  ⟨h1.1.trans h2.1, Annotation.AnnotsEvalEquiv.trans h1.2 h2.2⟩

theorem objAccEquiv_mergeOutcome {a1 a2 : ObjAcc} {r1 r2 : EvalOutcome}
    (ha : ObjAccEquiv a1 a2) (hv : r1.valid = r2.valid)
    (han : Annotation.AnnotsEvalEquiv r1.annotations r2.annotations) :
    ObjAccEquiv (a1.mergeOutcome r1) (a2.mergeOutcome r2) := by
  unfold ObjAcc.mergeOutcome
  rw [hv]
  cases r2.valid with
  | true =>
    simp only [↓reduceIte]
    exact ⟨ha.1, Annotation.AnnotsEvalEquiv.append ha.2 han⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, ha.2⟩

theorem objAccEquiv_addAnnots {a1 a2 : ObjAcc} {an1 an2 : List Annotation}
    (ha : ObjAccEquiv a1 a2) (han : Annotation.AnnotsEvalEquiv an1 an2) :
    ObjAccEquiv (a1.addAnnots an1) (a2.addAnnots an2) :=
  ⟨ha.1, Annotation.AnnotsEvalEquiv.append ha.2 han⟩

theorem objAccEquiv_addError {a1 a2 : ObjAcc} (ha : ObjAccEquiv a1 a2)
    (e1 e2 : ValidationError) :
    ObjAccEquiv (a1.addError e1) (a2.addError e2) :=
  ⟨rfl, ha.2⟩

private theorem stepResult_bind_ok {α β : Type} {r : StepResult α} {f : α → StepResult β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem stepResult_map_ok {α β : Type} {r : StepResult α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp only [StepResult.map, StepResult.ok.injEq] at h; exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Observational equivalence of two `EvalOutcome`s: identical validity and evaluation-equivalent
annotations (matching `isPropEvaluatedAt` / `isItemEvaluatedAt` at every instance location). -/
def OutcomeEquiv (o1 o2 : EvalOutcome) : Prop :=
  o1.valid = o2.valid ∧ Annotation.AnnotsEvalEquiv o1.annotations o2.annotations

theorem outcomeEquiv_refl (o : EvalOutcome) : OutcomeEquiv o o :=
  ⟨rfl, Annotation.AnnotsEvalEquiv.refl _⟩

theorem outcomeEquiv_symm {o1 o2 : EvalOutcome} (h : OutcomeEquiv o1 o2) : OutcomeEquiv o2 o1 :=
  ⟨h.1.symm, Annotation.AnnotsEvalEquiv.symm h.2⟩

theorem outcomeEquiv_trans {o1 o2 o3 : EvalOutcome}
    (h1 : OutcomeEquiv o1 o2) (h2 : OutcomeEquiv o2 o3) : OutcomeEquiv o1 o3 :=
  ⟨h1.1.trans h2.1, Annotation.AnnotsEvalEquiv.trans h1.2 h2.2⟩

def isStrValue : Value → Bool
  | .str _ => true
  | _ => false

theorem collectDirectAnnotations_schemaLoc_equiv (ctx1 ctx2 : EvalCtx)
    (hloc : ctx1.instanceLocation = ctx2.instanceLocation)
    (hvoc : ctx1.spec.vocabularies = ctx2.spec.vocabularies)
    (o : SchemaObj) (v1 v2 : Value)
    (hstr : isStrValue v1 = isStrValue v2) :
    Annotation.AnnotsEvalEquiv (collectDirectAnnotations ctx1 o v1) (collectDirectAnnotations ctx2 o v2) := by
  have hmap : ∀ (xs : List (String × Value)),
      Annotation.AnnotsEvalEquiv
        (xs.map fun (kw, val) => ⟨ctx1.instanceLocation, ctx1.schemaLocation, kw, val⟩)
        (xs.map fun (kw, val) => ⟨ctx2.instanceLocation, ctx2.schemaLocation, kw, val⟩) := by
    intro xs
    induction xs with
    | nil => exact Annotation.AnnotsEvalEquiv.refl []
    | cons p rest ih =>
      rcases p with ⟨kw, val⟩
      simp only [List.map_cons]
      have h1 : Annotation.AnnotsEvalEquiv
          [⟨ctx1.instanceLocation, ctx1.schemaLocation, kw, val⟩]
          [⟨ctx2.instanceLocation, ctx2.schemaLocation, kw, val⟩] := by
        rw [hloc]
        exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
      exact Annotation.AnnotsEvalEquiv.append h1 ih
  unfold collectDirectAnnotations
  rw [hvoc]
  apply Annotation.AnnotsEvalEquiv.append
  · apply Annotation.AnnotsEvalEquiv.append
    · apply Annotation.AnnotsEvalEquiv.append
      · cases ctx2.spec.vocabularies.metaData with
        | false => exact Annotation.AnnotsEvalEquiv.refl []
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          repeat apply Annotation.AnnotsEvalEquiv.append
          · cases o.title with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.description with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.default with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.deprecated with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.readOnly with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.writeOnly with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.examples with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
      · cases (ctx2.spec.vocabularies.formatAnnotation || ctx2.spec.vocabularies.formatAssertion) with
        | false => exact Annotation.AnnotsEvalEquiv.refl []
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases o.format with
          | none => exact Annotation.AnnotsEvalEquiv.refl []
          | some f =>
            rw [hloc]
            exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
    · cases ctx2.spec.vocabularies.content with
      | false => exact Annotation.AnnotsEvalEquiv.refl []
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases v1 <;> cases v2 <;> simp [isStrValue] at hstr <;> try exact Annotation.AnnotsEvalEquiv.refl []
        apply Annotation.AnnotsEvalEquiv.append
        · apply Annotation.AnnotsEvalEquiv.append
          · cases o.contentEncoding with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
          · cases o.contentMediaType with
            | none => exact Annotation.AnnotsEvalEquiv.refl []
            | some _ => rw [hloc]; exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        · cases o.contentMediaType <;> cases o.contentSchema <;> try exact Annotation.AnnotsEvalEquiv.refl []
          rw [hloc]
          exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
  · exact hmap o.unknown

/-! ### 1. Schema-Pointer Irrelevance (Full Specification — Zero Restrictions on `s`!) -/

/-- Two evaluation contexts agree on all semantically relevant fields (everything except `schemaPointer`). -/
def SameSemCtx (c1 c2 : EvalCtx) : Prop :=
  c1.instanceLocation = c2.instanceLocation ∧
  c1.baseUri = c2.baseUri ∧
  c1.spec = c2.spec ∧
  c1.dynamicScope = c2.dynamicScope

theorem sameSemCtx_refl (c : EvalCtx) : SameSemCtx c c :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameSemCtx_symm {c1 c2 : EvalCtx} (h : SameSemCtx c1 c2) : SameSemCtx c2 c1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem sameSemCtx_trans {c1 c2 c3 : EvalCtx} (h1 : SameSemCtx c1 c2) (h2 : SameSemCtx c2 c3) :
    SameSemCtx c1 c3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem sameSemCtx_withPtr (ctx : EvalCtx) (p : JsonPointer) :
    SameSemCtx { ctx with schemaPointer := p } ctx :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameSemCtx_enterSubschema_kws (reg : Registry) {c1 c2 : EvalCtx}
    (h : SameSemCtx c1 c2) (kws1 kws2 : List String) (sub : Schema) :
    SameSemCtx (c1.enterSubschema reg kws1 sub) (c2.enterSubschema reg kws2 sub) := by
  rcases h with ⟨hloc, hbase, hspec, hscope⟩
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => exact ⟨hloc, hbase, hspec, hscope⟩
  | obj o =>
    dsimp only
    cases o.id with
    | none => exact ⟨hloc, hbase, hspec, hscope⟩
    | some idStr =>
      dsimp only
      cases (Url.RFC3986.stripFragment idStr).isEmpty with
      | true => exact ⟨hloc, hbase, hspec, hscope⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte, SameSemCtx, hloc, hbase, hspec, hscope, and_self]

theorem sameSemCtx_enterSubschema (reg : Registry) {c1 c2 : EvalCtx}
    (h : SameSemCtx c1 c2) (kws : List String) (sub : Schema) :
    SameSemCtx (c1.enterSubschema reg kws sub) (c2.enterSubschema reg kws sub) :=
  sameSemCtx_enterSubschema_kws reg h kws kws sub

theorem sameSemCtx_withInstanceLoc {c1 c2 : EvalCtx} (h : SameSemCtx c1 c2) (loc : JsonPointer) :
    SameSemCtx (c1.withInstanceLoc loc) (c2.withInstanceLoc loc) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2⟩

theorem sameSemCtx_fromResolved {c1 c2 : EvalCtx} (h : SameSemCtx c1 c2) (t : ResolvedTarget) :
    SameSemCtx (c1.fromResolved t) (c2.fromResolved t) :=
  ⟨h.1, rfl, rfl, rfl⟩

/--
**Schema-Pointer Irrelevance (Step-Indexed)**:
For *any* registry, *any* schema (including `$ref`, `$dynamicRef`, `unevaluatedProperties`,
`unevaluatedItems`, embedded `$id`/`$schema`, and cyclic references), and *any* JSON value,
changing `ctx.schemaPointer` preserves `.ok` evaluation at the exact same fuel, with identical
validity and evaluation-equivalent annotations.
-/
theorem evalFuel_sameSemCtx (reg : Registry) :
    ∀ (n : Nat) (c1 c2 : EvalCtx) (s : Schema) (v : Value) (out1 : EvalOutcome),
      SameSemCtx c1 c2 →
      evalFuel reg n c1 s v = .ok out1 →
      ∃ out2, evalFuel reg n c2 s v = .ok out2 ∧
        out1.valid = out2.valid ∧
        Annotation.AnnotsEvalEquiv out1.annotations out2.annotations := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro c1 c2 s v out1 hctx hok
    have hrec : ∀ {d1 d2 : EvalCtx} {sub : Schema} {w : Value} {r1 : EvalOutcome},
        SameSemCtx d1 d2 →
        evalFuel reg k d1 sub w = .ok r1 →
        ∃ r2, evalFuel reg k d2 sub w = .ok r2 ∧ OutcomeEquiv r1 r2 :=
      fun hd hr => ih _ _ _ _ _ hd hr
    cases s with
    | bool b =>
      cases b with
      | true =>
        simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok ⊢
        subst hok
        exact ⟨EvalOutcome.pass [], rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
      | false =>
        simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok ⊢
        subst hok
        exact ⟨_, rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
    | obj o =>
      rcases hctx with ⟨hloc, hbase, hspec, hscope⟩
      have hctx' : SameSemCtx c1 c2 := ⟨hloc, hbase, hspec, hscope⟩
      simp only [evalFuel, evalNode] at hok ⊢
      rcases stepResult_map_ok hok with ⟨acc1, hbody1, hout1⟩
      -- Helper lifting step-by-step equivalence across all 17 keywords of `evalObjBody`
      have hbody : ∃ acc2, evalObjBody reg (evalFuel reg k) c2 o v = .ok acc2 ∧ ObjAccEquiv acc1 acc2 := by
        unfold evalObjBody at hbody1 ⊢
        -- Step 0: Validation errors
        let initAcc1 : ObjAcc :=
          { valid := (collectValidationErrors c1.instanceLocation c1.schemaLocation c1.spec.vocabularies o v).isEmpty
            annots := []
            errors := collectValidationErrors c1.instanceLocation c1.schemaLocation c1.spec.vocabularies o v }
        let initAcc2 : ObjAcc :=
          { valid := (collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v).isEmpty
            annots := []
            errors := collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v }
        have hinit : ObjAccEquiv initAcc1 initAcc2 := by
          refine ⟨?_, Annotation.AnnotsEvalEquiv.refl []⟩
          dsimp only [initAcc1, initAcc2]
          rw [collectValidationErrors_isEmpty_iff, collectValidationErrors_isEmpty_iff, hspec]
        -- Step 1: $ref
        rcases stepResult_bind_ok hbody1 with ⟨a1_1, hs1, hbody1⟩
        have hstep1 : ∃ a2_1, evalRefStep reg (evalFuel reg k) c2 o v initAcc2 = .ok a2_1 ∧ ObjAccEquiv a1_1 a2_1 := by
          change evalRefStep reg (evalFuel reg k) c1 o v initAcc1 = .ok a1_1 at hs1
          unfold evalRefStep at hs1 ⊢
          rw [← hspec, ← hscope]
          cases hcore : c1.spec.vocabularies.core with
          | false =>
            simp only [hcore, Bool.not_false, ↓reduceIte] at hs1 ⊢
            cases hs1; exact ⟨initAcc2, rfl, hinit⟩
          | true =>
            simp only [hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases href : o.ref with
            | none => simp only [href] at hs1 ⊢; cases hs1; exact ⟨initAcc2, rfl, hinit⟩
            | some refStr =>
              simp only [href] at hs1 ⊢
              cases hres : reg.resolveRef c1.dynamicScope c1.spec.dialect refStr with
              | none => simp only [hres] at hs1; cases hs1
              | some target =>
                simp only [hres] at hs1 ⊢
                rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
                rcases hrec (sameSemCtx_fromResolved hctx' target) hr1 with ⟨r2, hr2, hv, han⟩
                exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome hinit hv han⟩
        rcases hstep1 with ⟨a2_1, hs2_1, heq1⟩
        change ∃ acc2, StepResult.bind (evalRefStep reg (evalFuel reg k) c2 o v initAcc2) _ = .ok acc2 ∧ _
        rw [hs2_1]; dsimp only [StepResult.bind]
        -- Step 2: $dynamicRef
        rcases stepResult_bind_ok hbody1 with ⟨a1_2, hs1, hbody1⟩
        have hstep2 : ∃ a2_2, evalDynamicRefStep reg (evalFuel reg k) c2 o v a2_1 = .ok a2_2 ∧ ObjAccEquiv a1_2 a2_2 := by
          unfold evalDynamicRefStep at hs1 ⊢
          rw [← hspec, ← hscope]
          by_cases hvoc : (!c1.spec.vocabularies.core) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq1⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.dynamicRef with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq1⟩
            | some drefStr =>
              simp only [hkw] at hs1 ⊢
              cases hres : reg.resolveDynamicRef c1.dynamicScope c1.spec.dialect drefStr with
              | none => simp only [hres] at hs1; cases hs1
              | some target =>
                simp only [hres] at hs1 ⊢
                rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
                rcases hrec (sameSemCtx_fromResolved hctx' target) hr1 with ⟨r2, hr2, hv, han⟩
                exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq1 hv han⟩
        rcases hstep2 with ⟨a2_2, hs2_2, heq2⟩
        rw [hs2_2]; dsimp only [StepResult.bind]
        -- Step 3: allOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_3, hs1, hbody1⟩
        have hstep3 : ∃ a2_3, evalAllOfStep reg (evalFuel reg k) c2 o v a2_2 = .ok a2_3 ∧ ObjAccEquiv a1_3 a2_3 := by
          unfold evalAllOfStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq2⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.allOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq2⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c1.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss
                induction ss with
                | nil =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf1
                  cases hf1; exact ⟨_, rfl, hok', han'⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["allOf", toString idx] sub) hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 hok' (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl han' hrest1
              rcases hfold subs 0 true true [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
              refine ⟨_, rfl, ?_⟩
              dsimp only at hokEq; subst hokEq
              cases ok1 with
              | true => exact objAccEquiv_addAnnots heq2 hanEq
              | false => exact objAccEquiv_addError heq2 _ _
        rcases hstep3 with ⟨a2_3, hs2_3, heq3⟩
        rw [hs2_3]; dsimp only [StepResult.bind]
        -- Step 4: anyOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_4, hs1, hbody1⟩
        have hstep4 : ∃ a2_4, evalAnyOfStep reg (evalFuel reg k) c2 o v a2_3 = .ok a2_4 ∧ ObjAccEquiv a1_4 a2_4 := by
          unfold evalAnyOfStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq3⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.anyOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq3⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c1.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss
                induction ss with
                | nil =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf1
                  cases hf1; exact ⟨_, rfl, hok', han'⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["anyOf", toString idx] sub) hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 hok' han' hrest1
              rcases hfold subs 0 false false [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
              refine ⟨_, rfl, ?_⟩
              dsimp only at hokEq; subst hokEq
              cases ok1 with
              | true => exact objAccEquiv_addAnnots heq3 hanEq
              | false => exact objAccEquiv_addError heq3 _ _
        rcases hstep4 with ⟨a2_4, hs2_4, heq4⟩
        rw [hs2_4]; dsimp only [StepResult.bind]
        -- Step 5: oneOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_5, hs1, hbody1⟩
        have hstep5 : ∃ a2_5, evalOneOfStep reg (evalFuel reg k) c2 o v a2_4 = .ok a2_5 ∧ ObjAccEquiv a1_5 a2_5 := by
          unfold evalOneOfStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq4⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.oneOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq4⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨cnt1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (cA cB : Nat) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Nat × List Annotation × List ValidationError),
                  cA = cB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (c1.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss
                induction ss with
                | nil =>
                  intro idx cA cB anA anB erA erB st1 hc' han' hf1
                  cases hf1; exact ⟨_, rfl, hc', han'⟩
                | cons sub rest ihr =>
                  intro idx cA cB anA anB erA erB st1 hc' han' hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["oneOf", toString idx] sub) hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 (by omega) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ st1 hc' han' hrest1
              rcases hfold subs 0 0 0 [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨cnt2, an2, er2⟩, hfold2, hcEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
              refine ⟨_, rfl, ?_⟩
              dsimp only at hcEq; subst hcEq
              cases (cnt1 == 1) with
              | true => exact objAccEquiv_addAnnots heq4 hanEq
              | false => exact objAccEquiv_addError heq4 _ _
        rcases hstep5 with ⟨a2_5, hs2_5, heq5⟩
        rw [hs2_5]; dsimp only [StepResult.bind]
        -- Step 6: not
        rcases stepResult_bind_ok hbody1 with ⟨a1_6, hs1, hbody1⟩
        have hstep6 : ∃ a2_6, evalNotStep reg (evalFuel reg k) c2 o v a2_5 = .ok a2_6 ∧ ObjAccEquiv a1_6 a2_6 := by
          unfold evalNotStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq5⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.«not» with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq5⟩
            | some notS =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
              rcases hrec (sameSemCtx_enterSubschema reg hctx' ["not"] notS) hr1 with ⟨r2, hr2, hv, _⟩
              simp only [hr2, StepResult.map]
              refine ⟨_, rfl, ?_⟩
              rw [hv]
              cases r2.valid with
              | true => exact objAccEquiv_addError heq5 _ _
              | false => exact heq5
        rcases hstep6 with ⟨a2_6, hs2_6, heq6⟩
        rw [hs2_6]; dsimp only [StepResult.bind]
        -- Step 7: if/then/else
        rcases stepResult_bind_ok hbody1 with ⟨a1_7, hs1, hbody1⟩
        have hstep7 : ∃ a2_7, evalIfThenElseStep reg (evalFuel reg k) c2 o v a2_6 = .ok a2_7 ∧ ObjAccEquiv a1_7 a2_7 := by
          unfold evalIfThenElseStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq6⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.«if» with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq6⟩
            | some ifS =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_bind_ok hs1 with ⟨ifR1, hif1, hbr1⟩
              rcases hrec (sameSemCtx_enterSubschema reg hctx' ["if"] ifS) hif1 with ⟨ifR2, hif2, hifv, hifan⟩
              simp only [hif2, StepResult.bind]
              rw [hifv] at hbr1
              cases hifv2 : ifR2.valid with
              | true =>
                simp only [hifv2, ↓reduceIte] at hbr1 ⊢
                have heq6' := objAccEquiv_addAnnots heq6 hifan
                cases ht : o.«then» with
                | none => simp only [ht] at hbr1 ⊢; cases hbr1; exact ⟨_, rfl, heq6'⟩
                | some thenS =>
                  simp only [ht] at hbr1 ⊢
                  rcases stepResult_map_ok hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["then"] thenS) hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq6' hv han⟩
              | false =>
                simp only [hifv2, Bool.false_eq_true, ↓reduceIte] at hbr1 ⊢
                cases he : o.«else» with
                | none => simp only [he] at hbr1 ⊢; cases hbr1; exact ⟨_, rfl, heq6⟩
                | some elseS =>
                  simp only [he] at hbr1 ⊢
                  rcases stepResult_map_ok hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["else"] elseS) hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq6 hv han⟩
        rcases hstep7 with ⟨a2_7, hs2_7, heq7⟩
        rw [hs2_7]; dsimp only [StepResult.bind]
        -- Step 8: dependentSchemas
        rcases stepResult_bind_ok hbody1 with ⟨a1_8, hs1, hbody1⟩
        have hstep8 : ∃ a2_8, evalDependentSchemasStep reg (evalFuel reg k) c2 o v a2_7 = .ok a2_8 ∧ ObjAccEquiv a1_8 a2_8 := by
          unfold evalDependentSchemasStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq7⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.dependentSchemas <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq7⟩) | skip
            rename_i depSchemas fs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (ds : List (String × Schema)) (okA okB : Bool) (anA anB : List Annotation)
                (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                foldStep (fun (ok, an, er) (prop, sub) =>
                  if (Value.lookupField fs prop).isSome then
                    (evalFuel reg k (c1.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                  else .ok (ok, an, er)) (okA, anA, erA) ds = .ok st1 →
                ∃ st2, foldStep (fun (ok, an, er) (prop, sub) =>
                  if (Value.lookupField fs prop).isSome then
                    (evalFuel reg k (c2.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                  else .ok (ok, an, er)) (okB, anB, erB) ds = .ok st2 ∧
                  st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
              intro ds
              induction ds with
              | nil => intro okA okB anA anB erA erB st1 hok' han' hf1; cases hf1; exact ⟨_, rfl, hok', han'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨prop, sub⟩
                intro okA okB anA anB erA erB st1 hok' han' hf1
                simp only [foldStep] at hf1 ⊢
                cases hlu : (Value.lookupField fs prop).isSome with
                | false =>
                  simp only [hlu, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf1 ⊢
                  exact ihr okA okB anA anB erA erB st1 hok' han' hf1
                | true =>
                  simp only [hlu, ↓reduceIte] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec (sameSemCtx_enterSubschema reg hctx' ["dependentSchemas", prop] sub) hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ st1 hok' (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ st1 rfl han' hrest1
            rcases hfold depSchemas true true [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq; subst hokEq
            cases ok1 with
            | true => exact objAccEquiv_addAnnots heq7 hanEq
            | false => exact ⟨rfl, heq7.2⟩
        rcases hstep8 with ⟨a2_8, hs2_8, heq8⟩
        rw [hs2_8]; dsimp only [StepResult.bind]
        -- Step 9: prefixItems
        rcases stepResult_bind_ok hbody1 with ⟨a1_9, hs1, hbody1⟩
        have hstep9 : ∃ a2_9, evalPrefixItemsStep reg (evalFuel reg k) c2 o v a2_8 = .ok a2_9 ∧ ObjAccEquiv a1_9 a2_9 := by
          unfold evalPrefixItemsStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq8⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.prefixItems <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq8⟩) | skip
            rename_i ps xs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, m1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (mA mB : Option Nat)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Option Nat × List Annotation × List ValidationError),
                okA = okB → mA = mB → Annotation.AnnotsEvalEquiv anA anB →
                foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                  match xs[i]? with
                  | none => .ok (ok, mIdx, an, er)
                  | some item =>
                    let subCtx := (c1.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (c1.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx sub item).map fun res =>
                      if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                  idx (okA, mA, anA, erA) ss = .ok st1 →
                ∃ st2, foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                  match xs[i]? with
                  | none => .ok (ok, mIdx, an, er)
                  | some item =>
                    let subCtx := (c2.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (c2.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx sub item).map fun res =>
                      if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                  idx (okB, mB, anB, erB) ss = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro ss
              induction ss with
              | nil => intro idx okA okB mA mB anA anB erA erB st1 hok' hm' han' hf1; cases hf1; exact ⟨_, rfl, hok', hm', han'⟩
              | cons sub rest ihr =>
                intro idx okA okB mA mB anA anB erA erB st1 hok' hm' han' hf1
                simp only [foldStepIdx] at hf1 ⊢
                cases hx : xs[idx]? with
                | none =>
                  simp only [hx, StepResult.bind] at hf1 ⊢
                  exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' hm' han' hf1
                | some item =>
                  simp only [hx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["prefixItems", toString idx] sub).withInstanceLoc (c1.instanceLocation.pushIndex idx))
                      ((c2.enterSubschema reg ["prefixItems", toString idx] sub).withInstanceLoc (c2.instanceLocation.pushIndex idx)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' rfl (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl han' hrest1
            rcases hfold ps 0 true true none none [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, m2, an2, er2⟩, hfold2, hokEq, hmEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq hmEq; subst hokEq; subst hmEq
            cases ok1 with
            | false => exact ⟨rfl, heq8.2⟩
            | true =>
              have hbase' := objAccEquiv_addAnnots heq8 hanEq
              cases m1 with
              | none => exact hbase'
              | some maxIdx =>
                apply objAccEquiv_addAnnots hbase'
                rw [hloc]
                exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep9 with ⟨a2_9, hs2_9, heq9⟩
        rw [hs2_9]; dsimp only [StepResult.bind]
        -- Step 10: items
        rcases stepResult_bind_ok hbody1 with ⟨a1_10, hs1, hbody1⟩
        have hstep10 : ∃ a2_10, evalItemsStep reg (evalFuel reg k) c2 o v a2_9 = .ok a2_10 ∧ ObjAccEquiv a1_10 a2_10 := by
          unfold evalItemsStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq9⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.items <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq9⟩) | skip
            rename_i itemsS xs
            let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (ys : List Value) (idx : Nat) (okA okB appA appB : Bool)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Bool × List Annotation × List ValidationError),
                okA = okB → appA = appB → Annotation.AnnotsEvalEquiv anA anB →
                foldStepIdx (fun (ok, app, an, er) i item =>
                  if i < startIdx then .ok (ok, app, an, er)
                  else
                    let subCtx := (c1.enterSubschema reg ["items"] itemsS).withInstanceLoc (c1.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx itemsS item).map fun res =>
                      if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                  idx (okA, appA, anA, erA) ys = .ok st1 →
                ∃ st2, foldStepIdx (fun (ok, app, an, er) i item =>
                  if i < startIdx then .ok (ok, app, an, er)
                  else
                    let subCtx := (c2.enterSubschema reg ["items"] itemsS).withInstanceLoc (c2.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx itemsS item).map fun res =>
                      if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                  idx (okB, appB, anB, erB) ys = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro ys
              induction ys with
              | nil => intro idx okA okB appA appB anA anB erA erB st1 hok' happ' han' hf1; cases hf1; exact ⟨_, rfl, hok', happ', han'⟩
              | cons item rest ihr =>
                intro idx okA okB appA appB anA anB erA erB st1 hok' happ' han' hf1
                simp only [foldStepIdx] at hf1 ⊢
                by_cases hlt : idx < startIdx
                · simp only [hlt, ↓reduceIte, StepResult.bind] at hf1 ⊢
                  exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' happ' han' hf1
                · simp only [hlt, ↓reduceIte] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["items"] itemsS).withInstanceLoc (c1.instanceLocation.pushIndex idx))
                      ((c2.enterSubschema reg ["items"] itemsS).withInstanceLoc (c2.instanceLocation.pushIndex idx)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' rfl (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl han' hrest1
            rcases hfold xs 0 true true false false [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, app2, an2, er2⟩, hfold2, hokEq, happEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq happEq; subst hokEq; subst happEq
            cases ok1 with
            | false => exact ⟨rfl, heq9.2⟩
            | true =>
              have hbase' := objAccEquiv_addAnnots heq9 hanEq
              cases app1 with
              | false => exact hbase'
              | true =>
                apply objAccEquiv_addAnnots hbase'
                rw [hloc]
                exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep10 with ⟨a2_10, hs2_10, heq10⟩
        rw [hs2_10]; dsimp only [StepResult.bind]
        -- Step 11: contains
        rcases stepResult_bind_ok hbody1 with ⟨a1_11, hs1, hbody1⟩
        have hstep11 : ∃ a2_11, evalContainsStep reg (evalFuel reg k) c2 o v a2_10 = .ok a2_11 ∧ ObjAccEquiv a1_11 a2_11 := by
          unfold evalContainsStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq10⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.contains <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq10⟩) | skip
            rename_i contS xs
            rcases stepResult_map_ok hs1 with ⟨⟨idxs1, an1⟩, hfold1, rfl⟩
            have hfold : ∀ (ys : List Value) (idx : Nat) (idA idB : List Nat) (anA anB : List Annotation)
                (st1 : List Nat × List Annotation),
                idA = idB → Annotation.AnnotsEvalEquiv anA anB →
                foldStepIdx (fun (idxs, an) i item =>
                  let subCtx := (c1.enterSubschema reg ["contains"] contS).withInstanceLoc (c1.instanceLocation.pushIndex i)
                  (evalFuel reg k subCtx contS item).map fun res =>
                    if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idA, anA) ys = .ok st1 →
                ∃ st2, foldStepIdx (fun (idxs, an) i item =>
                  let subCtx := (c2.enterSubschema reg ["contains"] contS).withInstanceLoc (c2.instanceLocation.pushIndex i)
                  (evalFuel reg k subCtx contS item).map fun res =>
                    if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idB, anB) ys = .ok st2 ∧
                  st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2 st2.2 := by
              intro ys
              induction ys with
              | nil => intro idx idA idB anA anB st1 hid' han' hf1; cases hf1; exact ⟨_, rfl, hid', han'⟩
              | cons item rest ihr =>
                intro idx idA idB anA anB st1 hid' han' hf1
                simp only [foldStepIdx] at hf1 ⊢
                rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                have hsubCtx : SameSemCtx
                    ((c1.enterSubschema reg ["contains"] contS).withInstanceLoc (c1.instanceLocation.pushIndex idx))
                    ((c2.enterSubschema reg ["contains"] contS).withInstanceLoc (c2.instanceLocation.pushIndex idx)) := by
                  rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                simp only [hr2, StepResult.map, StepResult.bind]
                rw [hv] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1 ⊢
                  exact ihr (idx + 1) _ _ _ _ st1 (by rw [hid']) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                  exact ihr (idx + 1) _ _ _ _ st1 hid' han' hrest1
            rcases hfold xs 0 [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨idxs2, an2⟩, hfold2, hidEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hidEq; subst hidEq
            cases c1.spec.vocabularies.validation <;> cases o.maxContains <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> split
            all_goals first
              | (apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq10 hanEq); rw [hloc];
                 exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _)
              | exact objAccEquiv_addError heq10 _ _
        rcases hstep11 with ⟨a2_11, hs2_11, heq11⟩
        rw [hs2_11]; dsimp only [StepResult.bind]
        -- Step 12: properties
        rcases stepResult_bind_ok hbody1 with ⟨a1_12, hs1, hbody1⟩
        have hstep12 : ∃ a2_12, evalPropertiesStep reg (evalFuel reg k) c2 o v a2_11 = .ok a2_12 ∧ ObjAccEquiv a1_12 a2_12 := by
          unfold evalPropertiesStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq11⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.properties <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq11⟩) | skip
            rename_i props fs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
                foldStep (fun (ok, ks, an, er) (pk, sub) =>
                  match Value.lookupField fs pk with
                  | none => .ok (ok, ks, an, er)
                  | some val =>
                    let subCtx := (c1.enterSubschema reg ["properties", pk] sub).withInstanceLoc (c1.instanceLocation.push pk)
                    (evalFuel reg k subCtx sub val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okA, ksA, anA, erA) ps = .ok st1 →
                ∃ st2, foldStep (fun (ok, ks, an, er) (pk, sub) =>
                  match Value.lookupField fs pk with
                  | none => .ok (ok, ks, an, er)
                  | some val =>
                    let subCtx := (c2.enterSubschema reg ["properties", pk] sub).withInstanceLoc (c2.instanceLocation.push pk)
                    (evalFuel reg k subCtx sub val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okB, ksB, anB, erB) ps = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro ps
              induction ps with
              | nil => intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1; cases hf1; exact ⟨_, rfl, hok', hks', han'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, sub⟩
                intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1
                simp only [foldStep] at hf1 ⊢
                cases hlu : Value.lookupField fs pk with
                | none =>
                  simp only [hlu, StepResult.bind] at hf1 ⊢
                  exact ihr _ _ _ _ _ _ _ _ st1 hok' hks' han' hf1
                | some val =>
                  simp only [hlu] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["properties", pk] sub).withInstanceLoc (c1.instanceLocation.push pk))
                      ((c2.enterSubschema reg ["properties", pk] sub).withInstanceLoc (c2.instanceLocation.push pk)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 hok' (by rw [hks']) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [hks']) han' hrest1
            rcases hfold props true true [] [] [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq hksEq; subst hokEq; subst hksEq
            cases ok1 with
            | false => exact ⟨rfl, heq11.2⟩
            | true =>
              apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq11 hanEq)
              rw [hloc]
              exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep12 with ⟨a2_12, hs2_12, heq12⟩
        rw [hs2_12]; dsimp only [StepResult.bind]
        -- Step 13: patternProperties
        rcases stepResult_bind_ok hbody1 with ⟨a1_13, hs1, hbody1⟩
        have hstep13 : ∃ a2_13, evalPatternPropertiesStep reg (evalFuel reg k) c2 o v a2_12 = .ok a2_13 ∧ ObjAccEquiv a1_13 a2_13 := by
          unfold evalPatternPropertiesStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq12⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.patternProperties <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq12⟩) | skip
            rename_i patProps fs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
            have hinner : ∀ (pat : String) (sub : Schema) (entries : List (String × Value))
                (okA okB : Bool) (ksA ksB : List String) (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
                foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                  if Regex.test pat pk then
                    let subCtx := (c1.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c1.instanceLocation.push pk)
                    (evalFuel reg k subCtx sub val).map fun res =>
                      let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                      if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                  else .ok (ok1, ks1, an1, er1)) (okA, ksA, anA, erA) entries = .ok st1 →
                ∃ st2, foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                  if Regex.test pat pk then
                    let subCtx := (c2.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c2.instanceLocation.push pk)
                    (evalFuel reg k subCtx sub val).map fun res =>
                      let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                      if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                  else .ok (ok1, ks1, an1, er1)) (okB, ksB, anB, erB) entries = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro pat sub entries
              induction entries with
              | nil => intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1; cases hf1; exact ⟨_, rfl, hok', hks', han'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, val⟩
                intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1
                simp only [foldStep] at hf1 ⊢
                cases hrgx : Regex.test pat pk with
                | false =>
                  simp only [hrgx, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf1 ⊢
                  exact ihr _ _ _ _ _ _ _ _ st1 hok' hks' han' hf1
                | true =>
                  simp only [hrgx, ↓reduceIte] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c1.instanceLocation.push pk))
                      ((c2.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c2.instanceLocation.push pk)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 hok' (by rw [hks']) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [hks']) han' hrest1
            have houter : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
                foldStep (fun state (pat, sub) =>
                  foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                    if Regex.test pat pk then
                      let subCtx := (c1.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c1.instanceLocation.push pk)
                      (evalFuel reg k subCtx sub val).map fun res =>
                        let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                        if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                    else .ok (ok1, ks1, an1, er1)) state fs) (okA, ksA, anA, erA) ps = .ok st1 →
                ∃ st2, foldStep (fun state (pat, sub) =>
                  foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                    if Regex.test pat pk then
                      let subCtx := (c2.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (c2.instanceLocation.push pk)
                      (evalFuel reg k subCtx sub val).map fun res =>
                        let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                        if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                    else .ok (ok1, ks1, an1, er1)) state fs) (okB, ksB, anB, erB) ps = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro ps
              induction ps with
              | nil => intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1; cases hf1; exact ⟨_, rfl, hok', hks', han'⟩
              | cons p rest ihr =>
                rcases p with ⟨pat, sub⟩
                intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1
                simp only [foldStep] at hf1 ⊢
                rcases stepResult_bind_ok hf1 with ⟨⟨okM1, ksM1, anM1, erM1⟩, hmid1, hrest1⟩
                rcases hinner pat sub fs okA okB ksA ksB anA anB erA erB _ hok' hks' han' hmid1 with
                  ⟨⟨okM2, ksM2, anM2, erM2⟩, hmid2, hokM, hksM, hanM⟩
                simp only [hmid2, StepResult.bind]
                exact ihr _ _ _ _ _ _ _ _ st1 hokM hksM hanM hrest1
            rcases houter patProps true true [] [] [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq hksEq; subst hokEq; subst hksEq
            cases ok1 with
            | false => exact ⟨rfl, heq12.2⟩
            | true =>
              apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq12 hanEq)
              rw [hloc]
              exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep13 with ⟨a2_13, hs2_13, heq13⟩
        rw [hs2_13]; dsimp only [StepResult.bind]
        -- Step 14: additionalProperties
        rcases stepResult_bind_ok hbody1 with ⟨a1_14, hs1, hbody1⟩
        have hstep14 : ∃ a2_14, evalAdditionalPropertiesStep reg (evalFuel reg k) c2 o v a2_13 = .ok a2_14 ∧ ObjAccEquiv a1_14 a2_14 := by
          unfold evalAdditionalPropertiesStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq13⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.additionalProperties <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq13⟩) | skip
            rename_i addS fs
            let isCov := fun (k : String) =>
              (o.properties.getD []).any (fun (pk, _) => pk == k) ||
              (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (entries : List (String × Value)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
                foldStep (fun (ok, ks, an, er) (pk, val) =>
                  if isCov pk then .ok (ok, ks, an, er)
                  else
                    let subCtx := (c1.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (c1.instanceLocation.push pk)
                    (evalFuel reg k subCtx addS val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okA, ksA, anA, erA) entries = .ok st1 →
                ∃ st2, foldStep (fun (ok, ks, an, er) (pk, val) =>
                  if isCov pk then .ok (ok, ks, an, er)
                  else
                    let subCtx := (c2.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (c2.instanceLocation.push pk)
                    (evalFuel reg k subCtx addS val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okB, ksB, anB, erB) entries = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro entries
              induction entries with
              | nil => intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1; cases hf1; exact ⟨_, rfl, hok', hks', han'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, val⟩
                intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1
                simp only [foldStep] at hf1 ⊢
                cases hc : isCov pk with
                | true =>
                  simp only [hc, ↓reduceIte, StepResult.bind] at hf1 ⊢
                  exact ihr _ _ _ _ _ _ _ _ st1 hok' hks' han' hf1
                | false =>
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (c1.instanceLocation.push pk))
                      ((c2.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (c2.instanceLocation.push pk)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 hok' (by rw [hks']) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [hks']) han' hrest1
            rcases hfold fs true true [] [] [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq hksEq; subst hokEq; subst hksEq
            cases ok1 with
            | false => exact ⟨rfl, heq13.2⟩
            | true =>
              apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq13 hanEq)
              rw [hloc]
              exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep14 with ⟨a2_14, hs2_14, heq14⟩
        rw [hs2_14]; dsimp only [StepResult.bind]
        -- Step 15: propertyNames
        rcases stepResult_bind_ok hbody1 with ⟨a1_15, hs1, hbody1⟩
        have hstep15 : ∃ a2_15, evalPropertyNamesStep reg (evalFuel reg k) c2 o v a2_14 = .ok a2_15 ∧ ObjAccEquiv a1_15 a2_15 := by
          unfold evalPropertyNamesStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq14⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.propertyNames <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq14⟩) | skip
            rename_i pnS fs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (entries : List (String × Value)) (okA okB : Bool) (erA erB : List ValidationError)
                (st1 : Bool × List ValidationError),
                okA = okB →
                foldStep (fun (ok, er) (pk, _) =>
                  (evalFuel reg k (c1.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)).map fun res =>
                    if res.valid then (ok, er) else (false, er ++ res.errors)) (okA, erA) entries = .ok st1 →
                ∃ st2, foldStep (fun (ok, er) (pk, _) =>
                  (evalFuel reg k (c2.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)).map fun res =>
                    if res.valid then (ok, er) else (false, er ++ res.errors)) (okB, erB) entries = .ok st2 ∧
                  st1.1 = st2.1 := by
              intro entries
              induction entries with
              | nil => intro okA okB erA erB st1 hok' hf1; cases hf1; exact ⟨_, rfl, hok'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, _⟩
                intro okA okB erA erB st1 hok' hf1
                simp only [foldStep] at hf1 ⊢
                rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                rcases hrec (sameSemCtx_enterSubschema reg hctx' ["propertyNames"] pnS) hr1 with ⟨r2, hr2, hv, _⟩
                simp only [hr2, StepResult.map, StepResult.bind]
                rw [hv] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1 ⊢
                  exact ihr _ _ _ _ st1 hok' hrest1
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                  exact ihr _ _ _ _ st1 rfl hrest1
            rcases hfold fs true true [] [] _ rfl hfold1 with ⟨⟨ok2, er2⟩, hfold2, hokEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq; subst hokEq
            cases ok1 with
            | true => exact heq14
            | false => exact ⟨rfl, heq14.2⟩
        rcases hstep15 with ⟨a2_15, hs2_15, heq15⟩
        rw [hs2_15]; dsimp only [StepResult.bind]
        -- Step 16: unevaluatedItems
        rcases stepResult_bind_ok hbody1 with ⟨a1_16, hs1, hbody1⟩
        have hstep16 : ∃ a2_16, evalUnevaluatedItemsStep reg (evalFuel reg k) c2 o v a2_15 = .ok a2_16 ∧ ObjAccEquiv a1_16 a2_16 := by
          unfold evalUnevaluatedItemsStep at hs1 ⊢
          rw [← hspec]
          by_cases hvoc : (!c1.spec.vocabularies.unevaluated) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq15⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.unevaluatedItems <;> cases hv : v <;> simp only [hkw, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq15⟩) | skip
            rename_i uiS xs
            rcases stepResult_map_ok hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfold1, rfl⟩
            have hfold : ∀ (ys : List Value) (idx : Nat) (okA okB appA appB : Bool)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Bool × List Annotation × List ValidationError),
                okA = okB → appA = appB → Annotation.AnnotsEvalEquiv anA anB →
                foldStepIdx (fun (ok, app, an, er) i item =>
                  if Annotation.isItemEvaluatedAt a1_15.annots c1.instanceLocation i then .ok (ok, app, an, er)
                  else
                    let subCtx := (c1.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (c1.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx uiS item).map fun res =>
                      if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                  idx (okA, appA, anA, erA) ys = .ok st1 →
                ∃ st2, foldStepIdx (fun (ok, app, an, er) i item =>
                  if Annotation.isItemEvaluatedAt a2_15.annots c2.instanceLocation i then .ok (ok, app, an, er)
                  else
                    let subCtx := (c2.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (c2.instanceLocation.pushIndex i)
                    (evalFuel reg k subCtx uiS item).map fun res =>
                      if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                  idx (okB, appB, anB, erB) ys = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
              intro ys
              induction ys with
              | nil => intro idx okA okB appA appB anA anB erA erB st1 hok' happ' han' hf1; cases hf1; exact ⟨_, rfl, hok', happ', han'⟩
              | cons item rest ihr =>
                intro idx okA okB appA appB anA anB erA erB st1 hok' happ' han' hf1
                simp only [foldStepIdx] at hf1 ⊢
                have hev : Annotation.isItemEvaluatedAt a1_15.annots c1.instanceLocation idx =
                    Annotation.isItemEvaluatedAt a2_15.annots c2.instanceLocation idx := by
                  rw [hloc]; exact heq15.2.1 c2.instanceLocation idx
                rw [hev] at hf1
                cases hchk : Annotation.isItemEvaluatedAt a2_15.annots c2.instanceLocation idx with
                | true =>
                  simp only [hchk, ↓reduceIte, StepResult.bind] at hf1 ⊢
                  exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' happ' han' hf1
                | false =>
                  simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  have hsubCtx : SameSemCtx
                      ((c1.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (c1.instanceLocation.pushIndex idx))
                      ((c2.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (c2.instanceLocation.pushIndex idx)) := by
                    rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                  rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]
                  rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 hok' rfl (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                    exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl han' hrest1
            rcases hfold xs 0 true true false false [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
              ⟨⟨ok2, app2, an2, er2⟩, hfold2, hokEq, happEq, hanEq⟩
            (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
            refine ⟨_, rfl, ?_⟩
            dsimp only at hokEq happEq; subst hokEq; subst happEq
            cases ok1 with
            | false => exact ⟨rfl, heq15.2⟩
            | true =>
              have hbase' := objAccEquiv_addAnnots heq15 hanEq
              cases app1 with
              | false => exact hbase'
              | true =>
                apply objAccEquiv_addAnnots hbase'
                rw [hloc]
                exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
        rcases hstep16 with ⟨a2_16, hs2_16, heq16⟩
        rw [hs2_16]; dsimp only [StepResult.bind]
        -- Step 17: unevaluatedProperties
        unfold evalUnevaluatedPropertiesStep at hbody1 ⊢
        rw [← hspec]
        by_cases hvoc : (!c1.spec.vocabularies.unevaluated) = true
        · simp only [hvoc, ↓reduceIte] at hbody1 ⊢; cases hbody1; exact ⟨_, rfl, heq16⟩
        · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hbody1 ⊢
          cases hkw : o.unevaluatedProperties <;> cases hv : v <;> simp only [hkw, hv] at hbody1 ⊢ <;>
            first | (cases hbody1; exact ⟨_, rfl, heq16⟩) | skip
          rename_i upS fs
          rcases stepResult_map_ok hbody1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
          have hfold : ∀ (entries : List (String × Value)) (okA okB : Bool) (ksA ksB : List String)
              (anA anB : List Annotation) (erA erB : List ValidationError)
              (st1 : Bool × List String × List Annotation × List ValidationError),
              okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
              foldStep (fun (ok, ks, an, er) (pk, val) =>
                if Annotation.isPropEvaluatedAt a1_16.annots c1.instanceLocation pk then .ok (ok, ks, an, er)
                else
                  let subCtx := (c1.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (c1.instanceLocation.push pk)
                  (evalFuel reg k subCtx upS val).map fun res =>
                    if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                (okA, ksA, anA, erA) entries = .ok st1 →
              ∃ st2, foldStep (fun (ok, ks, an, er) (pk, val) =>
                if Annotation.isPropEvaluatedAt a2_16.annots c2.instanceLocation pk then .ok (ok, ks, an, er)
                else
                  let subCtx := (c2.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (c2.instanceLocation.push pk)
                  (evalFuel reg k subCtx upS val).map fun res =>
                    if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                (okB, ksB, anB, erB) entries = .ok st2 ∧
                st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
            intro entries
            induction entries with
            | nil => intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1; cases hf1; exact ⟨_, rfl, hok', hks', han'⟩
            | cons kv rest ihr =>
              rcases kv with ⟨pk, val⟩
              intro okA okB ksA ksB anA anB erA erB st1 hok' hks' han' hf1
              simp only [foldStep] at hf1 ⊢
              have hev : Annotation.isPropEvaluatedAt a1_16.annots c1.instanceLocation pk =
                  Annotation.isPropEvaluatedAt a2_16.annots c2.instanceLocation pk := by
                rw [hloc]; exact heq16.2.2 c2.instanceLocation pk
              rw [hev] at hf1
              cases hchk : Annotation.isPropEvaluatedAt a2_16.annots c2.instanceLocation pk with
              | true =>
                simp only [hchk, ↓reduceIte, StepResult.bind] at hf1 ⊢
                exact ihr _ _ _ _ _ _ _ _ st1 hok' hks' han' hf1
              | false =>
                simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢
                rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                have hsubCtx : SameSemCtx
                    ((c1.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (c1.instanceLocation.push pk))
                    ((c2.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (c2.instanceLocation.push pk)) := by
                  rw [hloc]; exact sameSemCtx_withInstanceLoc (sameSemCtx_enterSubschema reg hctx' _ _) _
                rcases hrec hsubCtx hr1 with ⟨r2, hr2, hv, hanr⟩
                simp only [hr2, StepResult.map, StepResult.bind]
                rw [hv] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1 ⊢
                  exact ihr _ _ _ _ _ _ _ _ st1 hok' (by rw [hks']) (Annotation.AnnotsEvalEquiv.append han' hanr) hrest1
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
                  exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [hks']) han' hrest1
          rcases hfold fs true true [] [] [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
            ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
          (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]
          refine ⟨_, rfl, ?_⟩
          dsimp only at hokEq hksEq; subst hokEq; subst hksEq
          cases ok1 with
          | false => exact ⟨rfl, heq16.2⟩
          | true =>
            apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq16 hanEq)
            rw [hloc]
            exact Annotation.AnnotsEvalEquiv.singleton_schemaLoc_irrel _ _ _ _ _
      rcases hbody with ⟨acc2, hbody2, hvalEq, hanEq⟩
      rw [hbody2, StepResult.map]
      subst hout1
      refine ⟨_, rfl, ?_⟩
      rw [hvalEq]
      cases acc2.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        refine ⟨trivial, Annotation.AnnotsEvalEquiv.append hanEq ?_⟩
        exact collectDirectAnnotations_schemaLoc_equiv c1 c2 hloc (by rw [hspec]) o v v rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl []⟩

/--
**Schema-Pointer Irrelevance (Declarative `Validates`)**:
Changing `ctx.schemaPointer` never affects validity under the full JSON Schema specification,
for *every* registry, context, schema (including `$ref`, `$dynamicRef`, `unevaluated*`, recursion),
and JSON instance.
-/
theorem validates_schemaPointer_irrel (reg : Registry) (ctx : EvalCtx) (p : JsonPointer)
    (s : Schema) (v : Value) :
    Validates reg { ctx with schemaPointer := p } s v ↔ Validates reg ctx s v := by
  constructor
  · rintro ⟨out1, ⟨n, hn⟩, hv1⟩
    rcases evalFuel_sameSemCtx reg n { ctx with schemaPointer := p } ctx s v out1
        (sameSemCtx_withPtr ctx p) hn with ⟨out2, hn2, hveq, _⟩
    exact ⟨out2, ⟨n, hn2⟩, by rw [← hveq, hv1]⟩
  · rintro ⟨out1, ⟨n, hn⟩, hv1⟩
    rcases evalFuel_sameSemCtx reg n ctx { ctx with schemaPointer := p } s v out1
        ⟨rfl, rfl, rfl, rfl⟩ hn with ⟨out2, hn2, hveq, _⟩
    exact ⟨out2, ⟨n, hn2⟩, by rw [← hveq, hv1]⟩

theorem evaluatesTo_schemaPointer_irrel_iff (reg : Registry) (ctx : EvalCtx) (p : JsonPointer)
    (s : Schema) (v : Value) :
    (∃ out, EvaluatesTo reg { ctx with schemaPointer := p } s v out) ↔
    (∃ out, EvaluatesTo reg ctx s v out) := by
  constructor
  · rintro ⟨out1, ⟨n, hn⟩⟩
    rcases evalFuel_sameSemCtx reg n { ctx with schemaPointer := p } ctx s v out1
        (sameSemCtx_withPtr ctx p) hn with ⟨out2, hn2, _⟩
    exact ⟨out2, ⟨n, hn2⟩⟩
  · rintro ⟨out1, ⟨n, hn⟩⟩
    rcases evalFuel_sameSemCtx reg n ctx { ctx with schemaPointer := p } s v out1
        ⟨rfl, rfl, rfl, rfl⟩ hn with ⟨out2, hn2, _⟩
    exact ⟨out2, ⟨n, hn2⟩⟩

/-! ### 2. Master Full-Spec JSON Equivalence Invariance (`Value.eqv`!) -/

/-- `evalValidationB` respects arbitrary well-formed JSON semantic equivalence (`1 == 1.00`,
nested arrays, and arbitrarily nested key-permuted objects). -/
theorem evalValidationB_of_value_eqv (vocabs : Vocabularies) (o : SchemaObj)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    evalValidationB vocabs o v1 = evalValidationB vocabs o v2 := by
  apply bool_eq_of_iff
  rw [evalValidationB_iff, evalValidationB_iff]
  unfold SatisfiesValidation
  cases vocabs.validation with
  | false => simp
  | true =>
    simp only [true_implies]
    have hopt : ∀ {α : Type} (x : Option α) (P Q : α → Prop), (∀ a, P a ↔ Q a) → (optProp x P ↔ optProp x Q) := by
      intro α x P Q h; cases x <;> simp [optProp, h]
    -- Type, enum, const:
    have htype : ∀ ts, SatisfiesType ts v1 ↔ SatisfiesType ts v2 := fun ts => by
      simp only [SatisfiesType]
      exact ⟨fun ⟨t, hm, ht⟩ => ⟨t, hm, (SimpleType.matchesProp_eqv heqv).mp ht⟩,
             fun ⟨t, hm, ht⟩ => ⟨t, hm, (SimpleType.matchesProp_eqv heqv).mpr ht⟩⟩
    have henum : ∀ es, SatisfiesEnum es v1 ↔ SatisfiesEnum es v2 := fun es => by
      simp only [SatisfiesEnum]
      exact ⟨fun ⟨e, hm, h⟩ => ⟨e, hm, Value.eqv_trans (Value.eqv_symm heqv) h⟩,
             fun ⟨e, hm, h⟩ => ⟨e, hm, Value.eqv_trans heqv h⟩⟩
    have hconst : ∀ c, SatisfiesConst c v1 ↔ SatisfiesConst c v2 := fun c =>
      ⟨fun h => Value.eqv_trans (Value.eqv_symm heqv) h, fun h => Value.eqv_trans heqv h⟩
    -- Numeric keywords:
    have hmof : ∀ d, SatisfiesMultipleOf d v1 ↔ SatisfiesMultipleOf d v2 := fun d => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMultipleOf] at heqv ⊢
      intro _; exact Decimal.eqv_isMultipleOf_left heqv
    have hmax : ∀ m, SatisfiesMaximum m v1 ↔ SatisfiesMaximum m v2 := fun m => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMaximum] at heqv ⊢
      exact Decimal.eqv_le_left heqv
    have hemax : ∀ m, SatisfiesExclusiveMaximum m v1 ↔ SatisfiesExclusiveMaximum m v2 := fun m => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesExclusiveMaximum] at heqv ⊢
      exact Decimal.eqv_lt_left heqv
    have hmin : ∀ m, SatisfiesMinimum m v1 ↔ SatisfiesMinimum m v2 := fun m => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMinimum] at heqv ⊢
      exact Decimal.eqv_le_right heqv
    have hemin : ∀ m, SatisfiesExclusiveMinimum m v1 ↔ SatisfiesExclusiveMinimum m v2 := fun m => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesExclusiveMinimum] at heqv ⊢
      exact Decimal.eqv_lt_right heqv
    -- String keywords:
    have hmaxL : ∀ k, SatisfiesMaxLength k v1 ↔ SatisfiesMaxLength k v2 := fun k => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMaxLength] at heqv ⊢; subst heqv; rfl
    have hminL : ∀ k, SatisfiesMinLength k v1 ↔ SatisfiesMinLength k v2 := fun k => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMinLength] at heqv ⊢; subst heqv; rfl
    have hpat : ∀ p, SatisfiesPattern p v1 ↔ SatisfiesPattern p v2 := fun p => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesPattern] at heqv ⊢; subst heqv; rfl
    -- Array keywords:
    have hmaxI : ∀ k, SatisfiesMaxItems k v1 ↔ SatisfiesMaxItems k v2 := fun k => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMaxItems] at heqv ⊢; rw [heqv.1]
    have hminI : ∀ k, SatisfiesMinItems k v1 ↔ SatisfiesMinItems k v2 := fun k => by
      cases v1 <;> cases v2 <;> simp [Value.eqv, SatisfiesMinItems] at heqv ⊢; rw [heqv.1]
    have huniq : ∀ u, SatisfiesUniqueItems u v1 ↔ SatisfiesUniqueItems u v2 := fun u => by
      cases u with
      | false => cases v1 <;> cases v2 <;> simp [SatisfiesUniqueItems]
      | true =>
        cases v1 with
        | arr xs =>
          cases v2 with
          | arr ys =>
            rw [Value.eqv.eq_def] at heqv
            rcases heqv with ⟨hlen, hel⟩
            simp only [SatisfiesUniqueItems, Value.arr.injEq, forall_eq']
            constructor
            · intro h _ i j hi hj hne hyeqv
              have hi1 : i < xs.length := by omega
              have hj1 : j < xs.length := by omega
              exact h trivial i j hi1 hj1 hne (Value.eqv_trans (hel i hi1 hi) (Value.eqv_trans hyeqv (Value.eqv_symm (hel j hj1 hj))))
            · intro h _ i j hi hj hne hxeqv
              have hi2 : i < ys.length := by omega
              have hj2 : j < ys.length := by omega
              exact h trivial i j hi2 hj2 hne (Value.eqv_trans (Value.eqv_symm (hel i hi hi2)) (Value.eqv_trans hxeqv (hel j hj hj2)))
          | null | bool _ | num _ | str _ | obj _ => exfalso; simp [Value.eqv] at heqv
        | null | bool _ | num _ | str _ | obj _ =>
          cases v2 <;> first | (simp [SatisfiesUniqueItems]; done) | (exfalso; simp [Value.eqv] at heqv)
    -- Object keywords:
    have hmaxP : ∀ k, SatisfiesMaxProperties k v1 ↔ SatisfiesMaxProperties k v2 := fun k => by
      cases v1 with
      | obj fs1 =>
        cases v2 with
        | obj fs2 =>
          rw [Value.wellFormed_obj_iff] at hwf1 hwf2
          simp [SatisfiesMaxProperties, Value.eqv_obj_length_eq hwf1.1 hwf2.1 heqv]
        | null | bool _ | num _ | str _ | arr _ => exfalso; simp [Value.eqv] at heqv
      | null | bool _ | num _ | str _ | arr _ =>
        cases v2 <;> first | (simp [SatisfiesMaxProperties]; done) | (exfalso; simp [Value.eqv] at heqv)
    have hminP : ∀ k, SatisfiesMinProperties k v1 ↔ SatisfiesMinProperties k v2 := fun k => by
      cases v1 with
      | obj fs1 =>
        cases v2 with
        | obj fs2 =>
          rw [Value.wellFormed_obj_iff] at hwf1 hwf2
          simp [SatisfiesMinProperties, Value.eqv_obj_length_eq hwf1.1 hwf2.1 heqv]
        | null | bool _ | num _ | str _ | arr _ => exfalso; simp [Value.eqv] at heqv
      | null | bool _ | num _ | str _ | arr _ =>
        cases v2 <;> first | (simp [SatisfiesMinProperties]; done) | (exfalso; simp [Value.eqv] at heqv)
    have hreq : ∀ req, SatisfiesRequired req v1 ↔ SatisfiesRequired req v2 := fun req => by
      cases v1 with
      | obj fs1 =>
        cases v2 with
        | obj fs2 =>
          have hisSome : ∀ k, (Value.lookupField fs1 k).isSome = (Value.lookupField fs2 k).isSome := fun k => by
            have hk := (Value.eqv_obj_iff fs1 fs2).mp heqv k
            cases h1 : Value.lookupField fs1 k <;> cases h2 : Value.lookupField fs2 k <;> simp [h1, h2] at hk ⊢
          simp [SatisfiesRequired, hisSome]
        | null | bool _ | num _ | str _ | arr _ => exfalso; simp [Value.eqv] at heqv
      | null | bool _ | num _ | str _ | arr _ =>
        cases v2 <;> first | (simp [SatisfiesRequired]; done) | (exfalso; simp [Value.eqv] at heqv)
    have hdreq : ∀ deps, SatisfiesDependentRequired deps v1 ↔ SatisfiesDependentRequired deps v2 := fun deps => by
      cases v1 with
      | obj fs1 =>
        cases v2 with
        | obj fs2 =>
          have hisSome : ∀ k, (Value.lookupField fs1 k).isSome = (Value.lookupField fs2 k).isSome := fun k => by
            have hk := (Value.eqv_obj_iff fs1 fs2).mp heqv k
            cases h1 : Value.lookupField fs1 k <;> cases h2 : Value.lookupField fs2 k <;> simp [h1, h2] at hk ⊢
          simp [SatisfiesDependentRequired, hisSome]
        | null | bool _ | num _ | str _ | arr _ => exfalso; simp [Value.eqv] at heqv
      | null | bool _ | num _ | str _ | arr _ =>
        cases v2 <;> first | (simp [SatisfiesDependentRequired]; done) | (exfalso; simp [Value.eqv] at heqv)
    rw [hopt _ _ _ htype, hopt _ _ _ henum, hopt _ _ _ hconst, hopt _ _ _ hmof,
        hopt _ _ _ hmax, hopt _ _ _ hemax, hopt _ _ _ hmin, hopt _ _ _ hemin,
        hopt _ _ _ hmaxL, hopt _ _ _ hminL, hopt _ _ _ hpat,
        hopt _ _ _ hmaxI, hopt _ _ _ hminI, hopt _ _ _ huniq,
        hopt _ _ _ hmaxP, hopt _ _ _ hminP, hopt _ _ _ hreq, hopt _ _ _ hdreq]

/-! Order-independent characterization of object property folds for `evalFuel_of_value_eqv`. -/

private theorem foldObjProp_extract
    (skip : String → Bool) (run : String → Value → StepResult EvalOutcome) (dedup : Bool) :
    ∀ (fs : List (String × Value)) (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError)
      (st : Bool × List String × List Annotation × List ValidationError),
      foldStep (fun (ok, ks, an, er) (k, val) =>
        if skip k then .ok (ok, ks, an, er)
        else (run k val).map fun res =>
          let ks' := if dedup then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
          if res.valid then (ok, ks', an ++ res.annotations, er)
          else (false, ks', an, er ++ res.errors)) (ok0, ks0, an0, er0) fs = .ok st →
      (∀ k v, (k, v) ∈ fs → skip k = false → ∃ res, run k v = .ok res) ∧
      (st.1 = true ↔ ok0 = true ∧ ∀ k v res, (k, v) ∈ fs → skip k = false → run k v = .ok res → res.valid = true) ∧
      (∀ k, k ∈ st.2.1 ↔ k ∈ ks0 ∨ (skip k = false ∧ ∃ v, (k, v) ∈ fs)) ∧
      (∀ loc idx, Annotation.isItemEvaluatedAt st.2.2.1 loc idx = true ↔
        Annotation.isItemEvaluatedAt an0 loc idx = true ∨
        ∃ k v res, (k, v) ∈ fs ∧ skip k = false ∧ run k v = .ok res ∧ res.valid = true ∧
          Annotation.isItemEvaluatedAt res.annotations loc idx = true) ∧
      (∀ loc p, Annotation.isPropEvaluatedAt st.2.2.1 loc p = true ↔
        Annotation.isPropEvaluatedAt an0 loc p = true ∨
        ∃ k v res, (k, v) ∈ fs ∧ skip k = false ∧ run k v = .ok res ∧ res.valid = true ∧
          Annotation.isPropEvaluatedAt res.annotations loc p = true) := by
  intro fs
  induction fs with
  | nil =>
    intro ok0 ks0 an0 er0 st h
    cases h
    exact ⟨(fun _ _ hm => by cases hm),
           ⟨fun h => ⟨h, (fun _ _ _ hm => by cases hm)⟩, fun h => h.1⟩,
           (fun k => by simp),
           (fun l i => by simp),
           (fun l p => by simp)⟩
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    intro ok0 ks0 an0 er0 st h
    simp only [foldStep] at h
    cases hsk : skip k0 with
    | true =>
      simp only [hsk, ↓reduceIte, StepResult.bind] at h
      rcases ih ok0 ks0 an0 er0 st h with ⟨hex, hok, hks, hit, hpr⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k v hm hns
        cases hm with
        | head => rw [hsk] at hns; cases hns
        | tail _ hm' => exact hex k v hm' hns
      · rw [hok]
        constructor
        · rintro ⟨h0, hall⟩; refine ⟨h0, fun k v res hm hns hr => ?_⟩
          cases hm with
          | head => rw [hsk] at hns; cases hns
          | tail _ hm' => exact hall k v res hm' hns hr
        · rintro ⟨h0, hall⟩; exact ⟨h0, fun k v res hm' hns hr => hall k v res (List.mem_cons_of_mem _ hm') hns hr⟩
      · intro k; rw [hks]
        constructor
        · rintro (h0 | ⟨hns, v, hm'⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨hns, v, List.mem_cons_of_mem _ hm'⟩
        · rintro (h0 | ⟨hns, v, hm⟩)
          · exact Or.inl h0
          · cases hm with
            | head => rw [hsk] at hns; cases hns
            | tail _ hm' => exact Or.inr ⟨hns, v, hm'⟩
      · intro loc idx; rw [hit]
        constructor
        · rintro (h0 | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
        · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
          · exact Or.inl h0
          · cases hm with
            | head => rw [hsk] at hns; cases hns
            | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩
      · intro loc p; rw [hpr]
        constructor
        · rintro (h0 | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
        · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
          · exact Or.inl h0
          · cases hm with
            | head => rw [hsk] at hns; cases hns
            | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩
    | false =>
      simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
      rcases stepResult_bind_ok h with ⟨mid, hmid, hrest⟩
      rcases stepResult_map_ok hmid with ⟨res0, hrun0, rfl⟩
      have hksMem : ∀ k, k ∈ (if dedup then (if ks0.contains k0 then ks0 else ks0 ++ [k0]) else ks0 ++ [k0]) ↔
          k ∈ ks0 ∨ k = k0 := by
        intro k
        cases dedup with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          cases hc : ks0.contains k0 with
          | true =>
            simp only [↓reduceIte, iff_self_or]
            intro heq; subst heq; exact List.contains_iff_mem.mp hc
          | false => simp
      cases hrv : res0.valid with
      | true =>
        simp only [hrv, ↓reduceIte] at hrest
        rcases ih ok0 _ (an0 ++ res0.annotations) er0 st hrest with ⟨hex, hok, hks, hit, hpr⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro k v hm hns
          cases hm with
          | head => exact ⟨res0, hrun0⟩
          | tail _ hm' => exact hex k v hm' hns
        · rw [hok]
          constructor
          · rintro ⟨h0, hall⟩; refine ⟨h0, fun k v res hm hns hr => ?_⟩
            cases hm with
            | head => rw [hrun0] at hr; cases hr; exact hrv
            | tail _ hm' => exact hall k v res hm' hns hr
          · rintro ⟨h0, hall⟩; exact ⟨h0, fun k v res hm' hns hr => hall k v res (List.mem_cons_of_mem _ hm') hns hr⟩
        · intro k; rw [hks, hksMem]
          constructor
          · rintro ((h0 | rfl) | ⟨hns, v, hm'⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨hsk, v0, List.mem_cons_self⟩
            · exact Or.inr ⟨hns, v, List.mem_cons_of_mem _ hm'⟩
          · rintro (h0 | ⟨hns, v, hm⟩)
            · exact Or.inl (Or.inl h0)
            · cases hm with
              | head => exact Or.inl (Or.inr rfl)
              | tail _ hm' => exact Or.inr ⟨hns, v, hm'⟩
        · intro loc idx; rw [hit, Annotation.isItemEvaluatedAt_append, Bool.or_eq_true]
          constructor
          · rintro ((h0 | hr0) | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨k0, v0, res0, List.mem_cons_self, hsk, hrun0, hrv, hr0⟩
            · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
          · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
            · exact Or.inl (Or.inl h0)
            · cases hm with
              | head => rw [hrun0] at hr; cases hr; exact Or.inl (Or.inr ha)
              | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩
        · intro loc p; rw [hpr, Annotation.isPropEvaluatedAt_append, Bool.or_eq_true]
          constructor
          · rintro ((h0 | hr0) | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨k0, v0, res0, List.mem_cons_self, hsk, hrun0, hrv, hr0⟩
            · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
          · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
            · exact Or.inl (Or.inl h0)
            · cases hm with
              | head => rw [hrun0] at hr; cases hr; exact Or.inl (Or.inr ha)
              | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩
      | false =>
        simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest
        rcases ih false _ an0 (er0 ++ res0.errors) st hrest with ⟨hex, hok, hks, hit, hpr⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro k v hm hns
          cases hm with
          | head => exact ⟨res0, hrun0⟩
          | tail _ hm' => exact hex k v hm' hns
        · rw [hok]
          constructor
          · rintro ⟨hf, _⟩; cases hf
          · rintro ⟨_, hall⟩
            have := hall k0 v0 res0 List.mem_cons_self hsk hrun0
            rw [hrv] at this; cases this
        · intro k; rw [hks, hksMem]
          constructor
          · rintro ((h0 | rfl) | ⟨hns, v, hm'⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨hsk, v0, List.mem_cons_self⟩
            · exact Or.inr ⟨hns, v, List.mem_cons_of_mem _ hm'⟩
          · rintro (h0 | ⟨hns, v, hm⟩)
            · exact Or.inl (Or.inl h0)
            · cases hm with
              | head => exact Or.inl (Or.inr rfl)
              | tail _ hm' => exact Or.inr ⟨hns, v, hm'⟩
        · intro loc idx; rw [hit]
          constructor
          · rintro (h0 | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
          · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · cases hm with
              | head => rw [hrun0] at hr; cases hr; rw [hrv] at hv; cases hv
              | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩
        · intro loc p; rw [hpr]
          constructor
          · rintro (h0 | ⟨k, v, res, hm', hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨k, v, res, List.mem_cons_of_mem _ hm', hns, hr, hv, ha⟩
          · rintro (h0 | ⟨k, v, res, hm, hns, hr, hv, ha⟩)
            · exact Or.inl h0
            · cases hm with
              | head => rw [hrun0] at hr; cases hr; rw [hrv] at hv; cases hv
              | tail _ hm' => exact Or.inr ⟨k, v, res, hm', hns, hr, hv, ha⟩

private theorem foldObjProp_exists
    (skip : String → Bool) (run : String → Value → StepResult EvalOutcome) (dedup : Bool) :
    ∀ (fs : List (String × Value)) (init : Bool × List String × List Annotation × List ValidationError),
      (∀ k v, (k, v) ∈ fs → skip k = false → ∃ res, run k v = .ok res) →
      ∃ st, foldStep (fun (ok, ks, an, er) (k, val) =>
        if skip k then .ok (ok, ks, an, er)
        else (run k val).map fun res =>
          let ks' := if dedup then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
          if res.valid then (ok, ks', an ++ res.annotations, er)
          else (false, ks', an, er ++ res.errors)) init fs = .ok st := by
  intro fs
  induction fs with
  | nil => intro init _; exact ⟨init, rfl⟩
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    intro ⟨ok0, ks0, an0, er0⟩ hall
    simp only [foldStep]
    cases hsk : skip k0 with
    | true =>
      simp only [↓reduceIte, StepResult.bind]
      exact ih _ fun k v hm => hall k v (List.mem_cons_of_mem _ hm)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hall k0 v0 List.mem_cons_self hsk with ⟨res0, hrun0⟩
      simp only [hrun0, StepResult.map, StepResult.bind]
      exact ih _ fun k v hm => hall k v (List.mem_cons_of_mem _ hm)

/-- Transfer any object-entry fold from `fs1` to an equivalent well-formed `fs2` (regardless of key order!). -/
private theorem foldObjProp_transfer
    {skip1 skip2 : String → Bool}
    {run1 run2 : String → Value → StepResult EvalOutcome}
    {dedup : Bool}
    {fs1 fs2 : List (String × Value)}
    (hu1 : Value.UniqueKeys fs1) (hu2 : Value.UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2))
    (hskip : ∀ k, skip1 k = skip2 k)
    (hrun : ∀ k v1 v2 r1, (k, v1) ∈ fs1 → (k, v2) ∈ fs2 → v1.eqv v2 →
      run1 k v1 = .ok r1 → ∃ r2, run2 k v2 = .ok r2 ∧ OutcomeEquiv r1 r2)
    {ok1 ok2 : Bool} {ks1 ks2 : List String} {an1 an2 : List Annotation} {er1 er2 : List ValidationError}
    {st1 : Bool × List String × List Annotation × List ValidationError}
    (hok : ok1 = ok2) (hks : ∀ k, k ∈ ks1 ↔ k ∈ ks2) (han : Annotation.AnnotsEvalEquiv an1 an2)
    (hfold1 : foldStep (fun (ok, ks, an, er) (k, val) =>
      if skip1 k then .ok (ok, ks, an, er)
      else (run1 k val).map fun res =>
        let ks' := if dedup then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
        if res.valid then (ok, ks', an ++ res.annotations, er)
        else (false, ks', an, er ++ res.errors)) (ok1, ks1, an1, er1) fs1 = .ok st1) :
    ∃ st2, foldStep (fun (ok, ks, an, er) (k, val) =>
      if skip2 k then .ok (ok, ks, an, er)
      else (run2 k val).map fun res =>
        let ks' := if dedup then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
        if res.valid then (ok, ks', an ++ res.annotations, er)
        else (false, ks', an, er ++ res.errors)) (ok2, ks2, an2, er2) fs2 = .ok st2 ∧
      st1.1 = st2.1 ∧ (∀ k, k ∈ st1.2.1 ↔ k ∈ st2.2.1) ∧
      Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
  have hmatch12 : ∀ k v1, (k, v1) ∈ fs1 → ∃ v2, (k, v2) ∈ fs2 ∧ v1.eqv v2 := by
    intro k v1 hm1
    have hl1 := Value.lookupField_eq_some_of_uniqueKeys hu1 hm1
    rcases Value.eqv_obj_lookup_some heqv hl1 with ⟨v2, hl2, hv⟩
    exact ⟨v2, Value.mem_of_lookupField hl2, hv⟩
  have hmatch21 : ∀ k v2, (k, v2) ∈ fs2 → ∃ v1, (k, v1) ∈ fs1 ∧ v1.eqv v2 := by
    intro k v2 hm2
    have hl2 := Value.lookupField_eq_some_of_uniqueKeys hu2 hm2
    rcases Value.eqv_obj_lookup_some (Value.eqv_symm heqv) hl2 with ⟨v1, hl1, hv⟩
    exact ⟨v1, Value.mem_of_lookupField hl1, Value.eqv_symm hv⟩
  rcases foldObjProp_extract skip1 run1 dedup fs1 ok1 ks1 an1 er1 st1 hfold1 with
    ⟨hex1, hok1, hks1, hit1, hpr1⟩
  have hex2 : ∀ k v2, (k, v2) ∈ fs2 → skip2 k = false → ∃ r2, run2 k v2 = .ok r2 := by
    intro k v2 hm2 hns2
    rcases hmatch21 k v2 hm2 with ⟨v1, hm1, hv⟩
    rcases hex1 k v1 hm1 (by rw [hskip]; exact hns2) with ⟨r1, hr1⟩
    rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2, hr2, _⟩
    exact ⟨r2, hr2⟩
  rcases foldObjProp_exists skip2 run2 dedup fs2 (ok2, ks2, an2, er2) hex2 with ⟨st2, hfold2⟩
  rcases foldObjProp_extract skip2 run2 dedup fs2 ok2 ks2 an2 er2 st2 hfold2 with
    ⟨_, hok2, hks2, hit2, hpr2⟩
  refine ⟨st2, hfold2, ?_, ?_, ?_⟩
  · apply bool_eq_of_iff
    rw [hok1, hok2, hok]
    constructor
    · rintro ⟨h0, hall1⟩; refine ⟨h0, fun k v2 r2 hm2 hns2 hr2 => ?_⟩
      rcases hmatch21 k v2 hm2 with ⟨v1, hm1, hv⟩
      rcases hex1 k v1 hm1 (by rw [hskip]; exact hns2) with ⟨r1, hr1⟩
      rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2', hr2', hveq, _⟩
      rw [hr2] at hr2'; cases hr2'
      rw [← hveq]
      exact hall1 k v1 r1 hm1 (by rw [hskip]; exact hns2) hr1
    · rintro ⟨h0, hall2⟩; refine ⟨h0, fun k v1 r1 hm1 hns1 hr1 => ?_⟩
      rcases hmatch12 k v1 hm1 with ⟨v2, hm2, hv⟩
      rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2, hr2, hveq, _⟩
      rw [hveq]
      exact hall2 k v2 r2 hm2 (by rw [← hskip]; exact hns1) hr2
  · intro k; rw [hks1, hks2, hks, hskip]
    constructor
    · rintro (h0 | ⟨hns, v1, hm1⟩)
      · exact Or.inl h0
      · rcases hmatch12 k v1 hm1 with ⟨v2, hm2, _⟩
        exact Or.inr ⟨hns, v2, hm2⟩
    · rintro (h0 | ⟨hns, v2, hm2⟩)
      · exact Or.inl h0
      · rcases hmatch21 k v2 hm2 with ⟨v1, hm1, _⟩
        exact Or.inr ⟨hns, v1, hm1⟩
  · constructor
    · intro loc idx; apply bool_eq_of_iff
      rw [hit1, hit2, han.1 loc idx]
      constructor
      · rintro (h0 | ⟨k, v1, r1, hm1, hns1, hr1, hv1, hi1⟩)
        · exact Or.inl h0
        · rcases hmatch12 k v1 hm1 with ⟨v2, hm2, hv⟩
          rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2, hr2, hveq, haneq⟩
          exact Or.inr ⟨k, v2, r2, hm2, by rw [← hskip]; exact hns1, hr2, by rw [← hveq, hv1], by rw [← haneq.1, hi1]⟩
      · rintro (h0 | ⟨k, v2, r2, hm2, hns2, hr2, hv2, hi2⟩)
        · exact Or.inl h0
        · rcases hmatch21 k v2 hm2 with ⟨v1, hm1, hv⟩
          rcases hex1 k v1 hm1 (by rw [hskip]; exact hns2) with ⟨r1, hr1⟩
          rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2', hr2', hveq, haneq⟩
          rw [hr2] at hr2'; cases hr2'
          exact Or.inr ⟨k, v1, r1, hm1, by rw [hskip]; exact hns2, hr1, by rw [hveq, hv2], by rw [haneq.1, hi2]⟩
    · intro loc p; apply bool_eq_of_iff
      rw [hpr1, hpr2, han.2 loc p]
      constructor
      · rintro (h0 | ⟨k, v1, r1, hm1, hns1, hr1, hv1, hp1⟩)
        · exact Or.inl h0
        · rcases hmatch12 k v1 hm1 with ⟨v2, hm2, hv⟩
          rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2, hr2, hveq, haneq⟩
          exact Or.inr ⟨k, v2, r2, hm2, by rw [← hskip]; exact hns1, hr2, by rw [← hveq, hv1], by rw [← haneq.2, hp1]⟩
      · rintro (h0 | ⟨k, v2, r2, hm2, hns2, hr2, hv2, hp2⟩)
        · exact Or.inl h0
        · rcases hmatch21 k v2 hm2 with ⟨v1, hm1, hv⟩
          rcases hex1 k v1 hm1 (by rw [hskip]; exact hns2) with ⟨r1, hr1⟩
          rcases hrun k v1 v2 r1 hm1 hm2 hv hr1 with ⟨r2, hr2', hveq, haneq⟩
          rw [hr2] at hr2'; cases hr2'
          exact Or.inr ⟨k, v1, r1, hm1, by rw [hskip]; exact hns2, hr1, by rw [hveq, hv2], by rw [haneq.2, hp2]⟩

private theorem foldObjProp_transfer_nodedup
    (skip1 skip2 : String → Bool)
    (run1 run2 : String → Value → StepResult EvalOutcome)
    {fs1 fs2 : List (String × Value)}
    (hu1 : Value.UniqueKeys fs1) (hu2 : Value.UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2))
    (hskip : ∀ k, skip1 k = skip2 k)
    (hrun : ∀ k v1 v2 r1, (k, v1) ∈ fs1 → (k, v2) ∈ fs2 → v1.eqv v2 →
      run1 k v1 = .ok r1 → ∃ r2, run2 k v2 = .ok r2 ∧ OutcomeEquiv r1 r2)
    {ok1 ok2 : Bool} {ks1 ks2 : List String} {an1 an2 : List Annotation} {er1 er2 : List ValidationError}
    {st1 : Bool × List String × List Annotation × List ValidationError}
    (hok : ok1 = ok2) (hks : ∀ k, k ∈ ks1 ↔ k ∈ ks2) (han : Annotation.AnnotsEvalEquiv an1 an2)
    (hfold1 : foldStep (fun x kv =>
      if skip1 kv.1 then .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)
      else (run1 kv.1 kv.2).map fun res =>
        if res.valid then (x.1, x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
        else (false, x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)) (ok1, ks1, an1, er1) fs1 = .ok st1) :
    ∃ st2, foldStep (fun x kv =>
      if skip2 kv.1 then .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)
      else (run2 kv.1 kv.2).map fun res =>
        if res.valid then (x.1, x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
        else (false, x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)) (ok2, ks2, an2, er2) fs2 = .ok st2 ∧
      st1.1 = st2.1 ∧ (∀ k, k ∈ st1.2.1 ↔ k ∈ st2.2.1) ∧
      Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
  have hrew : ∀ (sk : String → Bool) (rn : String → Value → StepResult EvalOutcome) (fs : List (String × Value))
      (init : Bool × List String × List Annotation × List ValidationError),
      foldStep (fun x kv =>
        if sk kv.1 then .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)
        else (rn kv.1 kv.2).map fun res =>
          if res.valid then (x.1, x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
          else (false, x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)) init fs =
      foldStep (fun (ok, ks, an, er) (k, val) =>
        if sk k then .ok (ok, ks, an, er)
        else (rn k val).map fun res =>
          let ks' := if false then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
          if res.valid then (ok, ks', an ++ res.annotations, er)
          else (false, ks', an, er ++ res.errors)) init fs := by
    intro sk rn fs init; rfl
  rw [hrew] at hfold1 ⊢
  exact foldObjProp_transfer (dedup := false) hu1 hu2 heqv hskip hrun hok hks han hfold1

private theorem foldObjProp_transfer_match
    (pat : String)
    (run1 run2 : String → Value → StepResult EvalOutcome)
    {fs1 fs2 : List (String × Value)}
    (hu1 : Value.UniqueKeys fs1) (hu2 : Value.UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2))
    (hrun : ∀ k v1 v2 r1, (k, v1) ∈ fs1 → (k, v2) ∈ fs2 → v1.eqv v2 →
      run1 k v1 = .ok r1 → ∃ r2, run2 k v2 = .ok r2 ∧ OutcomeEquiv r1 r2)
    {ok1 ok2 : Bool} {ks1 ks2 : List String} {an1 an2 : List Annotation} {er1 er2 : List ValidationError}
    {st1 : Bool × List String × List Annotation × List ValidationError}
    (hok : ok1 = ok2) (hks : ∀ k, k ∈ ks1 ↔ k ∈ ks2) (han : Annotation.AnnotsEvalEquiv an1 an2)
    (hfold1 : foldStep (fun x kv =>
      if Regex.test pat kv.1 then
        (run1 kv.1 kv.2).map fun res =>
          if res.valid then
            (x.1, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
          else
            (false, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)
      else .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)) (ok1, ks1, an1, er1) fs1 = .ok st1) :
    ∃ st2, foldStep (fun x kv =>
      if Regex.test pat kv.1 then
        (run2 kv.1 kv.2).map fun res =>
          if res.valid then
            (x.1, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
          else
            (false, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)
      else .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)) (ok2, ks2, an2, er2) fs2 = .ok st2 ∧
      st1.1 = st2.1 ∧ (∀ k, k ∈ st1.2.1 ↔ k ∈ st2.2.1) ∧
      Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
  have hrew : ∀ (rn : String → Value → StepResult EvalOutcome) (fs : List (String × Value))
      (init : Bool × List String × List Annotation × List ValidationError),
      foldStep (fun x kv =>
        if Regex.test pat kv.1 then
          (rn kv.1 kv.2).map fun res =>
            if res.valid then
              (x.1, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1 ++ res.annotations, x.2.2.2)
            else
              (false, if x.2.1.contains kv.1 then x.2.1 else x.2.1 ++ [kv.1], x.2.2.1, x.2.2.2 ++ res.errors)
        else .ok (x.1, x.2.1, x.2.2.1, x.2.2.2)) init fs =
      foldStep (fun (ok, ks, an, er) (k, val) =>
        if (!Regex.test pat k) then .ok (ok, ks, an, er)
        else (rn k val).map fun res =>
          have ks' := if true then (if ks.contains k then ks else ks ++ [k]) else ks ++ [k]
          if res.valid then (ok, ks', an ++ res.annotations, er)
          else (false, ks', an, er ++ res.errors)) init fs := by
    intro rn fs init; congr 1; funext x kv; rcases x with ⟨a, b, c, d⟩; rcases kv with ⟨pk, val⟩
    cases h : Regex.test pat pk <;> simp [h]
  rw [hrew] at hfold1 ⊢
  exact foldObjProp_transfer (skip1 := fun k => !Regex.test pat k) (skip2 := fun k => !Regex.test pat k)
    (dedup := true) hu1 hu2 heqv (fun _ => rfl) hrun hok hks han hfold1

private theorem foldPropertyNames_extract (run : String → StepResult EvalOutcome) :
    ∀ (fs : List (String × Value)) (ok0 : Bool) (er0 : List ValidationError) (st : Bool × List ValidationError),
      foldStep (fun (ok, er) (k, _) =>
        (run k).map fun res => if res.valid then (ok, er) else (false, er ++ res.errors)) (ok0, er0) fs = .ok st →
      (∀ k v, (k, v) ∈ fs → ∃ res, run k = .ok res) ∧
      (st.1 = true ↔ ok0 = true ∧ ∀ k v res, (k, v) ∈ fs → run k = .ok res → res.valid = true) := by
  intro fs
  induction fs with
  | nil =>
    intro ok0 er0 st h; cases h
    exact ⟨(fun _ _ hm => by cases hm), ⟨fun h => ⟨h, (fun _ _ _ hm => by cases hm)⟩, fun h => h.1⟩⟩
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    intro ok0 er0 st h
    simp only [foldStep] at h
    rcases stepResult_bind_ok h with ⟨mid, hmid, hrest⟩
    rcases stepResult_map_ok hmid with ⟨res0, hrun0, rfl⟩
    cases hrv : res0.valid with
    | true =>
      simp only [hrv, ↓reduceIte] at hrest
      rcases ih ok0 er0 st hrest with ⟨hex, hok⟩
      refine ⟨fun k v hm => ?_, ?_⟩
      · cases hm with
        | head => exact ⟨res0, hrun0⟩
        | tail _ hm' => exact hex k v hm'
      · rw [hok]
        constructor
        · rintro ⟨h0, hall⟩; refine ⟨h0, fun k v res hm hr => ?_⟩
          cases hm with
          | head => rw [hrun0] at hr; cases hr; exact hrv
          | tail _ hm' => exact hall k v res hm' hr
        · rintro ⟨h0, hall⟩; exact ⟨h0, fun k v res hm' hr => hall k v res (List.mem_cons_of_mem _ hm') hr⟩
    | false =>
      simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases ih false (er0 ++ res0.errors) st hrest with ⟨hex, hok⟩
      refine ⟨fun k v hm => ?_, ?_⟩
      · cases hm with
        | head => exact ⟨res0, hrun0⟩
        | tail _ hm' => exact hex k v hm'
      · rw [hok]
        constructor
        · rintro ⟨hf, _⟩; cases hf
        · rintro ⟨_, hall⟩
          have := hall k0 v0 res0 List.mem_cons_self hrun0
          rw [hrv] at this; cases this

private theorem foldPropertyNames_exists (run : String → StepResult EvalOutcome) :
    ∀ (fs : List (String × Value)) (init : Bool × List ValidationError),
      (∀ k v, (k, v) ∈ fs → ∃ res, run k = .ok res) →
      ∃ st, foldStep (fun (ok, er) (k, _) =>
        (run k).map fun res => if res.valid then (ok, er) else (false, er ++ res.errors)) init fs = .ok st := by
  intro fs
  induction fs with
  | nil => intro init _; exact ⟨init, rfl⟩
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    intro init hall
    simp only [foldStep]
    rcases hall k0 v0 List.mem_cons_self with ⟨res0, hrun0⟩
    simp only [hrun0, StepResult.map, StepResult.bind]
    exact ih _ fun k v hm => hall k v (List.mem_cons_of_mem _ hm)

/--
**Master Full-Spec JSON Equivalence Invariance (Step-Indexed)**:
For *any* registry, *any* context, *any* schema `s` (ZERO restrictions on `s` — works with `$ref`,
`$dynamicRef`, `unevaluatedProperties`, `unevaluatedItems`, embedded `$id`/`$schema`, recursion),
and *any* two well-formed, semantically equal JSON values `v1.eqv v2`:
evaluation at fuel `n` preserves `.ok`, validity, and evaluated-item / evaluated-property annotations.
-/
theorem evalFuel_of_value_eqv (reg : Registry) :
    ∀ (n : Nat) (ctx : EvalCtx) (s : Schema) {v1 v2 : Value} (out1 : EvalOutcome),
      v1.WellFormed → v2.WellFormed → v1.eqv v2 →
      evalFuel reg n ctx s v1 = .ok out1 →
      ∃ out2, evalFuel reg n ctx s v2 = .ok out2 ∧
        out1.valid = out2.valid ∧
        Annotation.AnnotsEvalEquiv out1.annotations out2.annotations := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro ctx s v1 v2 out1 hwf1 hwf2 heqv hok
    have hrec : ∀ {d : EvalCtx} {sub : Schema} {w1 w2 : Value} {r1 : EvalOutcome},
        w1.WellFormed → w2.WellFormed → w1.eqv w2 →
        evalFuel reg k d sub w1 = .ok r1 →
        ∃ r2, evalFuel reg k d sub w2 = .ok r2 ∧ OutcomeEquiv r1 r2 :=
      fun {d} {sub} {_w1} {_w2} {r1} hw1 hw2 he hr => ih d sub r1 hw1 hw2 he hr
    cases s with
    | bool b =>
      cases b with
      | true =>
        simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok ⊢
        subst hok
        exact ⟨_, rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
      | false =>
        simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok ⊢
        subst hok
        exact ⟨_, rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
    | obj o =>
      simp only [evalFuel, evalNode] at hok ⊢
      rcases stepResult_map_ok hok with ⟨acc1, hbody1, hout1⟩
      have hbody : ∃ acc2, evalObjBody reg (evalFuel reg k) ctx o v2 = .ok acc2 ∧ ObjAccEquiv acc1 acc2 := by
        unfold evalObjBody at hbody1 ⊢
        -- Step 0: Validation
        let initAcc1 : ObjAcc :=
          { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v1).isEmpty
            annots := []
            errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v1 }
        let initAcc2 : ObjAcc :=
          { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v2).isEmpty
            annots := []
            errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v2 }
        have hinit : ObjAccEquiv initAcc1 initAcc2 := by
          refine ⟨?_, Annotation.AnnotsEvalEquiv.refl []⟩
          dsimp only [initAcc1, initAcc2]
          rw [collectValidationErrors_isEmpty_iff, collectValidationErrors_isEmpty_iff]
          exact evalValidationB_of_value_eqv ctx.spec.vocabularies o hwf1 hwf2 heqv
        -- Step 1: $ref
        rcases stepResult_bind_ok hbody1 with ⟨a1_1, hs1, hbody1⟩
        have hstep1 : ∃ a2_1, evalRefStep reg (evalFuel reg k) ctx o v2 initAcc2 = .ok a2_1 ∧ ObjAccEquiv a1_1 a2_1 := by
          change evalRefStep reg (evalFuel reg k) ctx o v1 initAcc1 = .ok a1_1 at hs1
          unfold evalRefStep at hs1 ⊢
          cases hcore : ctx.spec.vocabularies.core with
          | false =>
            simp only [hcore, Bool.not_false, ↓reduceIte] at hs1 ⊢
            cases hs1; exact ⟨initAcc2, rfl, hinit⟩
          | true =>
            simp only [hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases href : o.ref with
            | none => simp only [href] at hs1 ⊢; cases hs1; exact ⟨initAcc2, rfl, hinit⟩
            | some refStr =>
              simp only [href] at hs1 ⊢
              cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
              | none => simp only [hres] at hs1; cases hs1
              | some target =>
                simp only [hres] at hs1 ⊢
                rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
                rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, han⟩
                exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome hinit hv han⟩
        rcases hstep1 with ⟨a2_1, hs2_1, heq1⟩
        change ∃ acc2, StepResult.bind (evalRefStep reg (evalFuel reg k) ctx o v2 initAcc2) _ = .ok acc2 ∧ _
        rw [hs2_1]; dsimp only [StepResult.bind]
        -- Step 2: $dynamicRef
        rcases stepResult_bind_ok hbody1 with ⟨a1_2, hs1, hbody1⟩
        have hstep2 : ∃ a2_2, evalDynamicRefStep reg (evalFuel reg k) ctx o v2 a2_1 = .ok a2_2 ∧ ObjAccEquiv a1_2 a2_2 := by
          unfold evalDynamicRefStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.core) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq1⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.dynamicRef with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq1⟩
            | some drefStr =>
              simp only [hkw] at hs1 ⊢
              cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
              | none => simp only [hres] at hs1; cases hs1
              | some target =>
                simp only [hres] at hs1 ⊢
                rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
                rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, han⟩
                exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq1 hv han⟩
        rcases hstep2 with ⟨a2_2, hs2_2, heq2⟩
        rw [hs2_2]; dsimp only [StepResult.bind]
        -- Step 3: allOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_3, hs1, hbody1⟩
        have hstep3 : ∃ a2_3, evalAllOfStep reg (evalFuel reg k) ctx o v2 a2_2 = .ok a2_3 ∧ ObjAccEquiv a1_3 a2_3 := by
          unfold evalAllOfStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq2⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.allOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq2⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v1).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v2).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ h1 h2 hf1; cases hf1; exact ⟨_, rfl, h1, h2⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 h1 h2 hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 h1 (Annotation.AnnotsEvalEquiv.append h2 hanr) hrest1
                  | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl h2 hrest1
              rcases hfold subs 0 true true [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hokEq; subst hokEq; cases ok1 with
              | true => exact objAccEquiv_addAnnots heq2 hanEq
              | false => exact objAccEquiv_addError heq2 _ _
        rcases hstep3 with ⟨a2_3, hs2_3, heq3⟩
        rw [hs2_3]; dsimp only [StepResult.bind]
        -- Step 4: anyOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_4, hs1, hbody1⟩
        have hstep4 : ∃ a2_4, evalAnyOfStep reg (evalFuel reg k) ctx o v2 a2_3 = .ok a2_4 ∧ ObjAccEquiv a1_4 a2_4 := by
          unfold evalAnyOfStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq3⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.anyOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq3⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v1).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v2).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ h1 h2 hf1; cases hf1; exact ⟨_, rfl, h1, h2⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 h1 h2 hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl (Annotation.AnnotsEvalEquiv.append h2 hanr) hrest1
                  | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 h1 h2 hrest1
              rcases hfold subs 0 false false [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hokEq; subst hokEq; cases ok1 with
              | true => exact objAccEquiv_addAnnots heq3 hanEq
              | false => exact objAccEquiv_addError heq3 _ _
        rcases hstep4 with ⟨a2_4, hs2_4, heq4⟩
        rw [hs2_4]; dsimp only [StepResult.bind]
        -- Step 5: oneOf
        rcases stepResult_bind_ok hbody1 with ⟨a1_5, hs1, hbody1⟩
        have hstep5 : ∃ a2_5, evalOneOfStep reg (evalFuel reg k) ctx o v2 a2_4 = .ok a2_5 ∧ ObjAccEquiv a1_5 a2_5 := by
          unfold evalOneOfStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq4⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.oneOf with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq4⟩
            | some subs =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨⟨cnt1, an1, er1⟩, hfold1, rfl⟩
              have hfold : ∀ (ss : List Schema) (idx : Nat) (cA cB : Nat) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Nat × List Annotation × List ValidationError),
                  cA = cB → Annotation.AnnotsEvalEquiv anA anB →
                  foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v1).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v2).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ h1 h2 hf1; cases hf1; exact ⟨_, rfl, h1, h2⟩
                | cons sub rest ihr =>
                  intro idx cA cB anA anB erA erB st1 h1 h2 hf1
                  simp only [foldStepIdx] at hf1 ⊢
                  rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                  rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                  rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, hanr⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                  cases hrv : r2.valid with
                  | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 (by omega) (Annotation.AnnotsEvalEquiv.append h2 hanr) hrest1
                  | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ st1 h1 h2 hrest1
              rcases hfold subs 0 0 0 [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                ⟨⟨cnt2, an2, er2⟩, hfold2, hcEq, hanEq⟩
              (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hcEq; subst hcEq; cases (cnt1 == 1) with
              | true => exact objAccEquiv_addAnnots heq4 hanEq
              | false => exact objAccEquiv_addError heq4 _ _
        rcases hstep5 with ⟨a2_5, hs2_5, heq5⟩
        rw [hs2_5]; dsimp only [StepResult.bind]
        -- Step 6: not
        rcases stepResult_bind_ok hbody1 with ⟨a1_6, hs1, hbody1⟩
        have hstep6 : ∃ a2_6, evalNotStep reg (evalFuel reg k) ctx o v2 a2_5 = .ok a2_6 ∧ ObjAccEquiv a1_6 a2_6 := by
          unfold evalNotStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq5⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.«not» with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq5⟩
            | some notS =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_map_ok hs1 with ⟨r1, hr1, rfl⟩
              rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, _⟩
              simp only [hr2, StepResult.map]; refine ⟨_, rfl, ?_⟩
              rw [hv]; cases r2.valid with
              | true => exact objAccEquiv_addError heq5 _ _
              | false => exact heq5
        rcases hstep6 with ⟨a2_6, hs2_6, heq6⟩
        rw [hs2_6]; dsimp only [StepResult.bind]
        -- Step 7: if/then/else
        rcases stepResult_bind_ok hbody1 with ⟨a1_7, hs1, hbody1⟩
        have hstep7 : ∃ a2_7, evalIfThenElseStep reg (evalFuel reg k) ctx o v2 a2_6 = .ok a2_7 ∧ ObjAccEquiv a1_7 a2_7 := by
          unfold evalIfThenElseStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq6⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.«if» with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq6⟩
            | some ifS =>
              simp only [hkw] at hs1 ⊢
              rcases stepResult_bind_ok hs1 with ⟨ifR1, hif1, hbr1⟩
              rcases hrec hwf1 hwf2 heqv hif1 with ⟨ifR2, hif2, hifv, hifan⟩
              simp only [hif2, StepResult.bind]
              rw [hifv] at hbr1
              cases hifv2 : ifR2.valid with
              | true =>
                simp only [hifv2, ↓reduceIte] at hbr1 ⊢
                have heq6' := objAccEquiv_addAnnots heq6 hifan
                cases ht : o.«then» with
                | none => simp only [ht] at hbr1 ⊢; cases hbr1; exact ⟨_, rfl, heq6'⟩
                | some thenS =>
                  simp only [ht] at hbr1 ⊢
                  rcases stepResult_map_ok hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq6' hv han⟩
              | false =>
                simp only [hifv2, Bool.false_eq_true, ↓reduceIte] at hbr1 ⊢
                cases he : o.«else» with
                | none => simp only [he] at hbr1 ⊢; cases hbr1; exact ⟨_, rfl, heq6⟩
                | some elseS =>
                  simp only [he] at hbr1 ⊢
                  rcases stepResult_map_ok hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], objAccEquiv_mergeOutcome heq6 hv han⟩
        rcases hstep7 with ⟨a2_7, hs2_7, heq7⟩
        rw [hs2_7]; dsimp only [StepResult.bind]
        -- Step 8: dependentSchemas
        rcases stepResult_bind_ok hbody1 with ⟨a1_8, hs1, hbody1⟩
        have hstep8 : ∃ a2_8, evalDependentSchemasStep reg (evalFuel reg k) ctx o v2 a2_7 = .ok a2_8 ∧ ObjAccEquiv a1_8 a2_8 := by
          unfold evalDependentSchemasStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq7⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.dependentSchemas with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq7⟩
            | some depSchemas =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | obj fs1 =>
                cases v2 with
                | obj fs2 =>
                  dsimp only at hs1 ⊢
                  have hisSome : ∀ p, (Value.lookupField fs1 p).isSome = (Value.lookupField fs2 p).isSome := fun p => by
                    have hk := (Value.eqv_obj_iff fs1 fs2).mp heqv p
                    cases h1 : Value.lookupField fs1 p <;> cases h2 : Value.lookupField fs2 p <;> simp [h1, h2] at hk ⊢
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, an1, er1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ds : List (String × Schema)) (okA okB : Bool) (anA anB : List Annotation)
                      (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                      okA = okB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStep (fun (ok, an, er) (prop, sub) =>
                        if (Value.lookupField fs1 prop).isSome then
                          (evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs1)).map fun res =>
                            if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                        else .ok (ok, an, er)) (okA, anA, erA) ds = .ok st1 →
                      ∃ st2, foldStep (fun (ok, an, er) (prop, sub) =>
                        if (Value.lookupField fs2 prop).isSome then
                          (evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs2)).map fun res =>
                            if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                        else .ok (ok, an, er)) (okB, anB, erB) ds = .ok st2 ∧
                        st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.1 st2.2.1 := by
                    intro ds; induction ds with
                    | nil => intro _ _ _ _ _ _ _ h1 h2 hf1; cases hf1; exact ⟨_, rfl, h1, h2⟩
                    | cons kv rest ihr =>
                      rcases kv with ⟨prop, sub⟩
                      intro okA okB anA anB erA erB st1 h1 h2 hf1
                      simp only [foldStep] at hf1 ⊢
                      rw [hisSome prop] at hf1
                      cases hlu : (Value.lookupField fs2 prop).isSome with
                      | false =>
                        simp only [hlu, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf1 ⊢
                        exact ihr _ _ _ _ _ _ st1 h1 h2 hf1
                      | true =>
                        simp only [hlu, ↓reduceIte] at hf1 ⊢
                        rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                        rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                        rcases hrec hwf1 hwf2 heqv hr1 with ⟨r2, hr2, hv, hanr⟩
                        simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                        cases hrv : r2.valid with
                        | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr _ _ _ _ _ _ st1 h1 (Annotation.AnnotsEvalEquiv.append h2 hanr) hrest1
                        | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr _ _ _ _ _ _ st1 rfl h2 hrest1
                  rcases hfold depSchemas true true [] [] [] [] _ rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, an2, er2⟩, hfold2, hokEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq; subst hokEq; cases ok1 with
                  | true => exact objAccEquiv_addAnnots heq7 hanEq
                  | false => exact ⟨rfl, heq7.2⟩
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | obj _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq7⟩
        rcases hstep8 with ⟨a2_8, hs2_8, heq8⟩
        rw [hs2_8]; dsimp only [StepResult.bind]
        -- Step 9: prefixItems
        rcases stepResult_bind_ok hbody1 with ⟨a1_9, hs1, hbody1⟩
        have hstep9 : ∃ a2_9, evalPrefixItemsStep reg (evalFuel reg k) ctx o v2 a2_8 = .ok a2_9 ∧ ObjAccEquiv a1_9 a2_9 := by
          unfold evalPrefixItemsStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq8⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.prefixItems with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq8⟩
            | some ps =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | arr xs1 =>
                cases v2 with
                | arr xs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.eqv.eq_def] at heqv; rcases heqv with ⟨hlen, hel⟩
                  rw [Value.wellFormed_arr_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, m1, an1, er1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (mA mB : Option Nat)
                      (anA anB : List Annotation) (erA erB : List ValidationError)
                      (st1 : Bool × Option Nat × List Annotation × List ValidationError),
                      okA = okB → mA = mB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                        match xs1[i]? with
                        | none => .ok (ok, mIdx, an, er)
                        | some item =>
                          let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx sub item).map fun res =>
                            if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                        idx (okA, mA, anA, erA) ss = .ok st1 →
                      ∃ st2, foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                        match xs2[i]? with
                        | none => .ok (ok, mIdx, an, er)
                        | some item =>
                          let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx sub item).map fun res =>
                            if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                        idx (okB, mB, anB, erB) ss = .ok st2 ∧
                        st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
                    intro ss; induction ss with
                    | nil => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hf1; cases hf1; exact ⟨_, rfl, h1, h2, h3⟩
                    | cons sub rest ihr =>
                      intro idx okA okB mA mB anA anB erA erB st1 h1 h2 h3 hf1
                      simp only [foldStepIdx] at hf1 ⊢
                      by_cases hi : idx < xs1.length
                      · have hi2 : idx < xs2.length := by omega
                        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at hf1 ⊢
                        rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                        rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                        rcases hrec (hwf1 _ (List.getElem_mem hi)) (hwf2 _ (List.getElem_mem hi2)) (hel idx hi hi2) hr1 with
                          ⟨r2, hr2, hv, hanr⟩
                        simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                        cases hrv : r2.valid with
                        | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 rfl (Annotation.AnnotsEvalEquiv.append h3 hanr) hrest1
                        | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl h3 hrest1
                      · have hi2 : ¬(idx < xs2.length) := by omega
                        simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hi2), StepResult.bind] at hf1 ⊢
                        exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf1
                  rcases hfold ps 0 true true none none [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, m2, an2, er2⟩, hfold2, hokEq, hmEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq hmEq; subst hokEq; subst hmEq; rw [hlen]
                  cases ok1 with
                  | false => exact ⟨rfl, heq8.2⟩
                  | true =>
                    have hbase' := objAccEquiv_addAnnots heq8 hanEq
                    cases m1 with
                    | none => exact hbase'
                    | some maxIdx => exact objAccEquiv_addAnnots hbase' (Annotation.AnnotsEvalEquiv.refl _)
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | arr _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq8⟩
        rcases hstep9 with ⟨a2_9, hs2_9, heq9⟩
        rw [hs2_9]; dsimp only [StepResult.bind]
        -- Step 10: items
        rcases stepResult_bind_ok hbody1 with ⟨a1_10, hs1, hbody1⟩
        have hstep10 : ∃ a2_10, evalItemsStep reg (evalFuel reg k) ctx o v2 a2_9 = .ok a2_10 ∧ ObjAccEquiv a1_10 a2_10 := by
          unfold evalItemsStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq9⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.items with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq9⟩
            | some itemsS =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | arr xs1 =>
                cases v2 with
                | arr xs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.eqv.eq_def] at heqv; rcases heqv with ⟨hlen, hel⟩
                  rw [Value.wellFormed_arr_iff] at hwf1 hwf2
                  let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ys1 ys2 : List Value) (idx : Nat) (okA okB appA appB : Bool)
                      (anA anB : List Annotation) (erA erB : List ValidationError)
                      (st1 : Bool × Bool × List Annotation × List ValidationError),
                      ys1.length = ys2.length →
                      (∀ i (h1 : i < ys1.length) (h2 : i < ys2.length), ys1[i].WellFormed ∧ ys2[i].WellFormed ∧ ys1[i].eqv ys2[i]) →
                      okA = okB → appA = appB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStepIdx (fun (ok, app, an, er) i item =>
                        if i < startIdx then .ok (ok, app, an, er)
                        else
                          let subCtx := (ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx itemsS item).map fun res =>
                            if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                        idx (okA, appA, anA, erA) ys1 = .ok st1 →
                      ∃ st2, foldStepIdx (fun (ok, app, an, er) i item =>
                        if i < startIdx then .ok (ok, app, an, er)
                        else
                          let subCtx := (ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx itemsS item).map fun res =>
                            if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                        idx (okB, appB, anB, erB) ys2 = .ok st2 ∧
                        st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
                    intro ys1; induction ys1 with
                    | nil =>
                      intro ys2 idx _ _ _ _ _ _ _ _ _ hyl _ h1 h2 h3 hf1
                      cases ys2 with
                      | nil => cases hf1; exact ⟨_, rfl, h1, h2, h3⟩
                      | cons _ _ => cases hyl
                    | cons x1 r1 ihr =>
                      intro ys2 idx okA okB appA appB anA anB erA erB st1 hyl hpair h1 h2 h3 hf1
                      cases ys2 with
                      | nil => cases hyl
                      | cons x2 r2 =>
                        have hrl : r1.length = r2.length := by simpa using hyl
                        have h0 : x1.WellFormed ∧ x2.WellFormed ∧ x1.eqv x2 := by
                          have h := hpair 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                          simpa [List.getElem_cons_zero] using h
                        have htail : ∀ i (hi1 : i < r1.length) (hi2 : i < r2.length), r1[i].WellFormed ∧ r2[i].WellFormed ∧ r1[i].eqv r2[i] :=
                          fun i hi1 hi2 => hpair (i + 1) (by simp; omega) (by simp; omega)
                        simp only [foldStepIdx] at hf1 ⊢
                        by_cases hlt : idx < startIdx
                        · simp only [hlt, ↓reduceIte, StepResult.bind] at hf1 ⊢
                          exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail h1 h2 h3 hf1
                        · simp only [hlt, ↓reduceIte] at hf1 ⊢
                          rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                          rcases stepResult_map_ok hmid1 with ⟨res1, hres1, rfl⟩
                          rcases hrec h0.1 h0.2.1 h0.2.2 hres1 with ⟨res2, hres2, hv, hanr⟩
                          rw [hres2]; dsimp only [StepResult.map, StepResult.bind]; rw [hv] at hrest1
                          cases hrv : res2.valid with
                          | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail h1 rfl (Annotation.AnnotsEvalEquiv.append h3 hanr) hrest1
                          | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail rfl rfl h3 hrest1
                  rcases hfold xs1 xs2 0 true true false false [] [] [] [] _ hlen
                      (fun i hi1 hi2 => ⟨hwf1 _ (List.getElem_mem hi1), hwf2 _ (List.getElem_mem hi2), hel i hi1 hi2⟩)
                      rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, app2, an2, er2⟩, hfold2, hokEq, happEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq happEq; subst hokEq; subst happEq
                  cases ok1 with
                  | false => exact ⟨rfl, heq9.2⟩
                  | true =>
                    have hbase' := objAccEquiv_addAnnots heq9 hanEq
                    cases app1 with
                    | false => exact hbase'
                    | true => exact objAccEquiv_addAnnots hbase' (Annotation.AnnotsEvalEquiv.refl _)
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | arr _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq9⟩
        rcases hstep10 with ⟨a2_10, hs2_10, heq10⟩
        rw [hs2_10]; dsimp only [StepResult.bind]
        -- Step 11: contains
        rcases stepResult_bind_ok hbody1 with ⟨a1_11, hs1, hbody1⟩
        have hstep11 : ∃ a2_11, evalContainsStep reg (evalFuel reg k) ctx o v2 a2_10 = .ok a2_11 ∧ ObjAccEquiv a1_11 a2_11 := by
          unfold evalContainsStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq10⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.contains with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq10⟩
            | some contS =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | arr xs1 =>
                cases v2 with
                | arr xs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.eqv.eq_def] at heqv; rcases heqv with ⟨hlen, hel⟩
                  rw [Value.wellFormed_arr_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨idxs1, an1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ys1 ys2 : List Value) (idx : Nat) (idA idB : List Nat) (anA anB : List Annotation)
                      (st1 : List Nat × List Annotation),
                      ys1.length = ys2.length →
                      (∀ i (h1 : i < ys1.length) (h2 : i < ys2.length), ys1[i].WellFormed ∧ ys2[i].WellFormed ∧ ys1[i].eqv ys2[i]) →
                      idA = idB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStepIdx (fun (idxs, an) i item =>
                        let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                        (evalFuel reg k subCtx contS item).map fun res =>
                          if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idA, anA) ys1 = .ok st1 →
                      ∃ st2, foldStepIdx (fun (idxs, an) i item =>
                        let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                        (evalFuel reg k subCtx contS item).map fun res =>
                          if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idB, anB) ys2 = .ok st2 ∧
                        st1.1 = st2.1 ∧ Annotation.AnnotsEvalEquiv st1.2 st2.2 := by
                    intro ys1; induction ys1 with
                    | nil =>
                      intro ys2 _ _ _ _ _ _ hyl _ h1 h2 hf1
                      cases ys2 with
                      | nil => cases hf1; exact ⟨_, rfl, h1, h2⟩
                      | cons _ _ => cases hyl
                    | cons x1 r1 ihr =>
                      intro ys2 idx idA idB anA anB st1 hyl hpair h1 h2 hf1
                      cases ys2 with
                      | nil => cases hyl
                      | cons x2 r2 =>
                        have hrl : r1.length = r2.length := by simpa using hyl
                        have h0 : x1.WellFormed ∧ x2.WellFormed ∧ x1.eqv x2 := by
                          have h := hpair 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                          simpa [List.getElem_cons_zero] using h
                        have htail : ∀ i (hi1 : i < r1.length) (hi2 : i < r2.length), r1[i].WellFormed ∧ r2[i].WellFormed ∧ r1[i].eqv r2[i] :=
                          fun i hi1 hi2 => hpair (i + 1) (by simp; omega) (by simp; omega)
                        simp only [foldStepIdx] at hf1 ⊢
                        rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                        rcases stepResult_map_ok hmid1 with ⟨res1, hres1, rfl⟩
                        rcases hrec h0.1 h0.2.1 h0.2.2 hres1 with ⟨res2, hres2, hv, hanr⟩
                        rw [hres2]; dsimp only [StepResult.map, StepResult.bind]; rw [hv] at hrest1
                        cases hrv : res2.valid with
                        | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ st1 hrl htail (by rw [h1]) (Annotation.AnnotsEvalEquiv.append h2 hanr) hrest1
                        | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ st1 hrl htail h1 h2 hrest1
                  rcases hfold xs1 xs2 0 [] [] [] [] _ hlen
                      (fun i hi1 hi2 => ⟨hwf1 _ (List.getElem_mem hi1), hwf2 _ (List.getElem_mem hi2), hel i hi1 hi2⟩)
                      rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨idxs2, an2⟩, hfold2, hidEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hidEq; subst hidEq
                  cases ctx.spec.vocabularies.validation <;> cases o.maxContains <;>
                    simp only [Bool.false_eq_true, ↓reduceIte] <;> split
                  all_goals first
                    | exact objAccEquiv_addAnnots (objAccEquiv_addAnnots heq10 hanEq) (Annotation.AnnotsEvalEquiv.refl _)
                    | exact objAccEquiv_addError heq10 _ _
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | arr _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq10⟩
        rcases hstep11 with ⟨a2_11, hs2_11, heq11⟩
        rw [hs2_11]; dsimp only [StepResult.bind]
        -- Step 12: properties
        rcases stepResult_bind_ok hbody1 with ⟨a1_12, hs1, hbody1⟩
        have hstep12 : ∃ a2_12, evalPropertiesStep reg (evalFuel reg k) ctx o v2 a2_11 = .ok a2_12 ∧ ObjAccEquiv a1_12 a2_12 := by
          unfold evalPropertiesStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq11⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.properties with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq11⟩
            | some props =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | obj fs1 =>
                cases v2 with
                | obj fs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.wellFormed_obj_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                      (anA anB : List Annotation) (erA erB : List ValidationError)
                      (st1 : Bool × List String × List Annotation × List ValidationError),
                      okA = okB → ksA = ksB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStep (fun (ok, ks, an, er) (pk, sub) =>
                        match Value.lookupField fs1 pk with
                        | none => .ok (ok, ks, an, er)
                        | some val =>
                          let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                          (evalFuel reg k subCtx sub val).map fun res =>
                            if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                        (okA, ksA, anA, erA) ps = .ok st1 →
                      ∃ st2, foldStep (fun (ok, ks, an, er) (pk, sub) =>
                        match Value.lookupField fs2 pk with
                        | none => .ok (ok, ks, an, er)
                        | some val =>
                          let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                          (evalFuel reg k subCtx sub val).map fun res =>
                            if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                        (okB, ksB, anB, erB) ps = .ok st2 ∧
                        st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
                    intro ps; induction ps with
                    | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf1; cases hf1; exact ⟨_, rfl, h1, h2, h3⟩
                    | cons kv rest ihr =>
                      rcases kv with ⟨pk, sub⟩
                      intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf1
                      simp only [foldStep] at hf1 ⊢
                      have hpk := (Value.eqv_obj_iff fs1 fs2).mp heqv pk
                      cases hl1 : Value.lookupField fs1 pk <;> cases hl2 : Value.lookupField fs2 pk <;>
                        simp only [hl1, hl2] at hpk hf1 ⊢
                      · simp only [StepResult.bind] at hf1 ⊢
                        exact ihr _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf1
                      · rename_i val1 val2
                        rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                        rcases stepResult_map_ok hmid1 with ⟨r1, hr1, rfl⟩
                        have hw1 := hwf1.2 (pk, val1) (Value.mem_of_lookupField hl1)
                        have hw2 := hwf2.2 (pk, val2) (Value.mem_of_lookupField hl2)
                        rcases hrec hw1 hw2 hpk hr1 with ⟨r2, hr2, hv, hanr⟩
                        simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest1
                        cases hrv : r2.valid with
                        | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr _ _ _ _ _ _ _ _ st1 h1 (by rw [h2]) (Annotation.AnnotsEvalEquiv.append h3 hanr) hrest1
                        | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [h2]) h3 hrest1
                  rcases hfold props true true [] [] [] [] [] [] _ rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq hksEq; subst hokEq; subst hksEq; cases ok1 with
                  | false => exact ⟨rfl, heq11.2⟩
                  | true => exact objAccEquiv_addAnnots (objAccEquiv_addAnnots heq11 hanEq) (Annotation.AnnotsEvalEquiv.refl _)
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | obj _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq11⟩
        rcases hstep12 with ⟨a2_12, hs2_12, heq12⟩
        rw [hs2_12]; dsimp only [StepResult.bind]
        -- Step 13: patternProperties
        rcases stepResult_bind_ok hbody1 with ⟨a1_13, hs1, hbody1⟩
        have hstep13 : ∃ a2_13, evalPatternPropertiesStep reg (evalFuel reg k) ctx o v2 a2_12 = .ok a2_13 ∧ ObjAccEquiv a1_13 a2_13 := by
          unfold evalPatternPropertiesStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq12⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.patternProperties with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq12⟩
            | some patProps =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | obj fs1 =>
                cases v2 with
                | obj fs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.wellFormed_obj_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
                  have houter : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                      (anA anB : List Annotation) (erA erB : List ValidationError)
                      (st1 : Bool × List String × List Annotation × List ValidationError),
                      okA = okB → (∀ pk, pk ∈ ksA ↔ pk ∈ ksB) → Annotation.AnnotsEvalEquiv anA anB →
                      foldStep (fun state (pat, sub) =>
                        foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                          if Regex.test pat pk then
                            let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                            (evalFuel reg k subCtx sub val).map fun res =>
                              let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                              if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                          else .ok (ok1, ks1, an1, er1)) state fs1) (okA, ksA, anA, erA) ps = .ok st1 →
                      ∃ st2, foldStep (fun state (pat, sub) =>
                        foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                          if Regex.test pat pk then
                            let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                            (evalFuel reg k subCtx sub val).map fun res =>
                              let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                              if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                          else .ok (ok1, ks1, an1, er1)) state fs2) (okB, ksB, anB, erB) ps = .ok st2 ∧
                        st1.1 = st2.1 ∧ (∀ pk, pk ∈ st1.2.1 ↔ pk ∈ st2.2.1) ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
                    intro ps; induction ps with
                    | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf1; cases hf1; exact ⟨_, rfl, h1, h2, h3⟩
                    | cons p rest ihr =>
                      rcases p with ⟨pat, sub⟩
                      intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf1
                      simp only [foldStep] at hf1 ⊢
                      rcases stepResult_bind_ok hf1 with ⟨⟨okM1, ksM1, anM1, erM1⟩, hmid1, hrest1⟩
                      rcases foldObjProp_transfer_match pat
                          (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val)
                          (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val)
                          hwf1.1 hwf2.1 heqv
                          (fun pk val1 val2 r1 hm1 hm2 hv hr1 => hrec (hwf1.2 _ hm1) (hwf2.2 _ hm2) hv hr1)
                          h1 h2 h3 hmid1 with ⟨⟨okM2, ksM2, anM2, erM2⟩, hmid2, hokM, hksM, hanM⟩
                      rw [hmid2]; dsimp only [StepResult.bind]
                      exact ihr _ _ _ _ _ _ _ _ st1 hokM hksM hanM hrest1
                  rcases houter patProps true true [] [] [] [] [] [] _ rfl (fun _ => Iff.rfl) (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq; subst hokEq; cases ok1 with
                  | false => exact ⟨rfl, heq12.2⟩
                  | true =>
                    apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq12 hanEq)
                    exact Annotation.AnnotsEvalEquiv.singleton_propKeys_of_mem_iff _ _ _ _ hksEq
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | obj _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq12⟩
        rcases hstep13 with ⟨a2_13, hs2_13, heq13⟩
        rw [hs2_13]; dsimp only [StepResult.bind]
        -- Step 14: additionalProperties
        rcases stepResult_bind_ok hbody1 with ⟨a1_14, hs1, hbody1⟩
        have hstep14 : ∃ a2_14, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o v2 a2_13 = .ok a2_14 ∧ ObjAccEquiv a1_14 a2_14 := by
          unfold evalAdditionalPropertiesStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq13⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.additionalProperties with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq13⟩
            | some addS =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | obj fs1 =>
                cases v2 with
                | obj fs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.wellFormed_obj_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
                  rcases foldObjProp_transfer_nodedup (er2 := [])
                      (fun pk => ((o.properties.getD []).any fun x => x.fst == pk) || (o.patternProperties.getD []).any fun x => Regex.test x.fst pk)
                      (fun pk => ((o.properties.getD []).any fun x => x.fst == pk) || (o.patternProperties.getD []).any fun x => Regex.test x.fst pk)
                      (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push pk)) addS val)
                      (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push pk)) addS val)
                      hwf1.1 hwf2.1 heqv (fun _ => rfl)
                      (fun pk val1 val2 r1 hm1 hm2 hv hr1 => hrec (hwf1.2 _ hm1) (hwf2.2 _ hm2) hv hr1)
                      rfl (fun _ => Iff.rfl) (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq; subst hokEq; cases ok1 with
                  | false => exact ⟨rfl, heq13.2⟩
                  | true =>
                    apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq13 hanEq)
                    exact Annotation.AnnotsEvalEquiv.singleton_propKeys_of_mem_iff _ _ _ _ hksEq
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | obj _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq13⟩
        rcases hstep14 with ⟨a2_14, hs2_14, heq14⟩
        rw [hs2_14]; dsimp only [StepResult.bind]
        -- Step 15: propertyNames
        rcases stepResult_bind_ok hbody1 with ⟨a1_15, hs1, hbody1⟩
        have hstep15 : ∃ a2_15, evalPropertyNamesStep reg (evalFuel reg k) ctx o v2 a2_14 = .ok a2_15 ∧ ObjAccEquiv a1_15 a2_15 := by
          unfold evalPropertyNamesStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq14⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.propertyNames with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq14⟩
            | some pnS =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | obj fs1 =>
                cases v2 with
                | obj fs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.wellFormed_obj_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, er1⟩, hfold1, rfl⟩
                  let runPn := fun pk => evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)
                  rcases foldPropertyNames_extract runPn fs1 true [] (ok1, er1) hfold1 with ⟨hex1, hok1⟩
                  have hex2 : ∀ pk val2, (pk, val2) ∈ fs2 → ∃ res, runPn pk = .ok res := by
                    intro pk val2 hm2
                    have hl2 := Value.lookupField_eq_some_of_uniqueKeys hwf2.1 hm2
                    rcases Value.eqv_obj_lookup_some (Value.eqv_symm heqv) hl2 with ⟨val1, hl1, _⟩
                    exact hex1 pk val1 (Value.mem_of_lookupField hl1)
                  rcases foldPropertyNames_exists runPn fs2 (true, []) hex2 with ⟨⟨ok2, er2⟩, hfold2⟩
                  rcases foldPropertyNames_extract runPn fs2 true [] (ok2, er2) hfold2 with ⟨_, hok2⟩
                  have hokEq : ok1 = ok2 := by
                    apply bool_eq_of_iff
                    rw [hok1, hok2]
                    constructor
                    · rintro ⟨_, hall⟩; refine ⟨rfl, fun pk val2 res hm2 hr => ?_⟩
                      have hl2 := Value.lookupField_eq_some_of_uniqueKeys hwf2.1 hm2
                      rcases Value.eqv_obj_lookup_some (Value.eqv_symm heqv) hl2 with ⟨val1, hl1, _⟩
                      exact hall pk val1 res (Value.mem_of_lookupField hl1) hr
                    · rintro ⟨_, hall⟩; refine ⟨rfl, fun pk val1 res hm1 hr => ?_⟩
                      have hl1 := Value.lookupField_eq_some_of_uniqueKeys hwf1.1 hm1
                      rcases Value.eqv_obj_lookup_some heqv hl1 with ⟨val2, hl2, _⟩
                      exact hall pk val2 res (Value.mem_of_lookupField hl2) hr
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  subst hokEq; cases ok1 with
                  | true => exact heq14
                  | false => exact ⟨rfl, heq14.2⟩
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | obj _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq14⟩
        rcases hstep15 with ⟨a2_15, hs2_15, heq15⟩
        rw [hs2_15]; dsimp only [StepResult.bind]
        -- Step 16: unevaluatedItems
        rcases stepResult_bind_ok hbody1 with ⟨a1_16, hs1, hbody1⟩
        have hstep16 : ∃ a2_16, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx o v2 a2_15 = .ok a2_16 ∧ ObjAccEquiv a1_16 a2_16 := by
          unfold evalUnevaluatedItemsStep at hs1 ⊢
          by_cases hvoc : (!ctx.spec.vocabularies.unevaluated) = true
          · simp only [hvoc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq15⟩
          · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases hkw : o.unevaluatedItems with
            | none => simp only [hkw] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq15⟩
            | some uiS =>
              simp only [hkw] at hs1 ⊢
              cases v1 with
              | arr xs1 =>
                cases v2 with
                | arr xs2 =>
                  dsimp only at hs1 ⊢
                  rw [Value.eqv.eq_def] at heqv; rcases heqv with ⟨hlen, hel⟩
                  rw [Value.wellFormed_arr_iff] at hwf1 hwf2
                  rcases stepResult_map_ok hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfold1, rfl⟩
                  have hfold : ∀ (ys1 ys2 : List Value) (idx : Nat) (okA okB appA appB : Bool)
                      (anA anB : List Annotation) (erA erB : List ValidationError)
                      (st1 : Bool × Bool × List Annotation × List ValidationError),
                      ys1.length = ys2.length →
                      (∀ i (h1 : i < ys1.length) (h2 : i < ys2.length), ys1[i].WellFormed ∧ ys2[i].WellFormed ∧ ys1[i].eqv ys2[i]) →
                      okA = okB → appA = appB → Annotation.AnnotsEvalEquiv anA anB →
                      foldStepIdx (fun (ok, app, an, er) i item =>
                        if Annotation.isItemEvaluatedAt a1_15.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                        else
                          let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx uiS item).map fun res =>
                            if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                        idx (okA, appA, anA, erA) ys1 = .ok st1 →
                      ∃ st2, foldStepIdx (fun (ok, app, an, er) i item =>
                        if Annotation.isItemEvaluatedAt a2_15.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                        else
                          let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                          (evalFuel reg k subCtx uiS item).map fun res =>
                            if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                        idx (okB, appB, anB, erB) ys2 = .ok st2 ∧
                        st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ Annotation.AnnotsEvalEquiv st1.2.2.1 st2.2.2.1 := by
                    intro ys1; induction ys1 with
                    | nil =>
                      intro ys2 _ _ _ _ _ _ _ _ _ _ hyl _ h1 h2 h3 hf1
                      cases ys2 with
                      | nil => cases hf1; exact ⟨_, rfl, h1, h2, h3⟩
                      | cons _ _ => cases hyl
                    | cons x1 r1 ihr =>
                      intro ys2 idx okA okB appA appB anA anB erA erB st1 hyl hpair h1 h2 h3 hf1
                      cases ys2 with
                      | nil => cases hyl
                      | cons x2 r2 =>
                        have hrl : r1.length = r2.length := by simpa using hyl
                        have h0 : x1.WellFormed ∧ x2.WellFormed ∧ x1.eqv x2 := by
                          have h := hpair 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                          simpa [List.getElem_cons_zero] using h
                        have htail : ∀ i (hi1 : i < r1.length) (hi2 : i < r2.length), r1[i].WellFormed ∧ r2[i].WellFormed ∧ r1[i].eqv r2[i] :=
                          fun i hi1 hi2 => hpair (i + 1) (by simp; omega) (by simp; omega)
                        simp only [foldStepIdx] at hf1 ⊢
                        rw [heq15.2.1 ctx.instanceLocation idx] at hf1
                        cases hchk : Annotation.isItemEvaluatedAt a2_15.annots ctx.instanceLocation idx with
                        | true =>
                          simp only [hchk, ↓reduceIte, StepResult.bind] at hf1 ⊢
                          exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail h1 h2 h3 hf1
                        | false =>
                          simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢
                          rcases stepResult_bind_ok hf1 with ⟨mid1, hmid1, hrest1⟩
                          rcases stepResult_map_ok hmid1 with ⟨res1, hres1, rfl⟩
                          rcases hrec h0.1 h0.2.1 h0.2.2 hres1 with ⟨res2, hres2, hv, hanr⟩
                          rw [hres2]; dsimp only [StepResult.map, StepResult.bind]; rw [hv] at hrest1
                          cases hrv : res2.valid with
                          | true => simp only [hrv, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail h1 rfl (Annotation.AnnotsEvalEquiv.append h3 hanr) hrest1
                          | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢; exact ihr r2 (idx + 1) _ _ _ _ _ _ _ _ st1 hrl htail rfl rfl h3 hrest1
                  rcases hfold xs1 xs2 0 true true false false [] [] [] [] _ hlen
                      (fun i hi1 hi2 => ⟨hwf1 _ (List.getElem_mem hi1), hwf2 _ (List.getElem_mem hi2), hel i hi1 hi2⟩)
                      rfl rfl (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                    ⟨⟨ok2, app2, an2, er2⟩, hfold2, hokEq, happEq, hanEq⟩
                  (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                  dsimp only at hokEq happEq; subst hokEq; subst happEq
                  cases ok1 with
                  | false => exact ⟨rfl, heq15.2⟩
                  | true =>
                    have hbase' := objAccEquiv_addAnnots heq15 hanEq
                    cases app1 with
                    | false => exact hbase'
                    | true => exact objAccEquiv_addAnnots hbase' (Annotation.AnnotsEvalEquiv.refl _)
                | _ => exfalso; simp [Value.eqv] at heqv
              | _ =>
                cases v2 with
                | arr _ => exfalso; simp [Value.eqv] at heqv
                | _ => dsimp only at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq15⟩
        rcases hstep16 with ⟨a2_16, hs2_16, heq16⟩
        rw [hs2_16]; dsimp only [StepResult.bind]
        -- Step 17: unevaluatedProperties
        unfold evalUnevaluatedPropertiesStep at hbody1 ⊢
        by_cases hvoc : (!ctx.spec.vocabularies.unevaluated) = true
        · simp only [hvoc, ↓reduceIte] at hbody1 ⊢; cases hbody1; exact ⟨_, rfl, heq16⟩
        · simp only [hvoc, Bool.false_eq_true, ↓reduceIte] at hbody1 ⊢
          cases hkw : o.unevaluatedProperties with
          | none => simp only [hkw] at hbody1 ⊢; cases hbody1; exact ⟨_, rfl, heq16⟩
          | some upS =>
            simp only [hkw] at hbody1 ⊢
            cases v1 with
            | obj fs1 =>
              cases v2 with
              | obj fs2 =>
                dsimp only at hbody1 ⊢
                rw [Value.wellFormed_obj_iff] at hwf1 hwf2
                rcases stepResult_map_ok hbody1 with ⟨⟨ok1, ks1, an1, er1⟩, hfold1, rfl⟩
                rcases foldObjProp_transfer_nodedup (er2 := [])
                    (fun pk => Annotation.isPropEvaluatedAt a1_16.annots ctx.instanceLocation pk)
                    (fun pk => Annotation.isPropEvaluatedAt a2_16.annots ctx.instanceLocation pk)
                    (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push pk)) upS val)
                    (fun pk val => evalFuel reg k ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push pk)) upS val)
                    hwf1.1 hwf2.1 heqv
                    (fun pk => heq16.2.2 ctx.instanceLocation pk)
                    (fun pk val1 val2 r1 hm1 hm2 hv hr1 => hrec (hwf1.2 _ hm1) (hwf2.2 _ hm2) hv hr1)
                    rfl (fun _ => Iff.rfl) (Annotation.AnnotsEvalEquiv.refl []) hfold1 with
                  ⟨⟨ok2, ks2, an2, er2⟩, hfold2, hokEq, hksEq, hanEq⟩
                (try dsimp only at hfold2); erw [hfold2]; dsimp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
                dsimp only at hokEq; subst hokEq; cases ok1 with
                | false => exact ⟨rfl, heq16.2⟩
                | true =>
                  apply objAccEquiv_addAnnots (objAccEquiv_addAnnots heq16 hanEq)
                  exact Annotation.AnnotsEvalEquiv.singleton_propKeys_of_mem_iff _ _ _ _ hksEq
              | _ => exfalso; simp [Value.eqv] at heqv
            | _ =>
              cases v2 with
              | obj _ => exfalso; simp [Value.eqv] at heqv
              | _ => dsimp only at hbody1 ⊢; cases hbody1; exact ⟨_, rfl, heq16⟩
      rcases hbody with ⟨acc2, hbody2, hvalEq, hanEq⟩
      rw [hbody2, StepResult.map]
      subst hout1
      refine ⟨_, rfl, ?_⟩
      rw [hvalEq]
      cases acc2.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        have hstr : isStrValue v1 = isStrValue v2 := by
          cases v1 <;> cases v2 <;> simp [isStrValue, Value.eqv] at heqv ⊢
        exact ⟨trivial, Annotation.AnnotsEvalEquiv.append hanEq
          (collectDirectAnnotations_schemaLoc_equiv ctx ctx rfl rfl o v1 v2 hstr)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl []⟩

/--
**Master Full-Spec JSON Equivalence Invariance Theorem**:
Any two well-formed, semantically equal JSON values (`1 == 1.00`, key-order permuted objects,
arbitrarily nested inside arrays and objects) validate identically under **every** schema `s`
— with **zero** restrictions on `s` (works with `$ref`, `$dynamicRef`, `unevaluatedProperties`,
`unevaluatedItems`, embedded `$id`/`$schema`, and recursive schemas!).
-/
theorem validates_of_value_eqv (reg : Registry) (ctx : EvalCtx) (s : Schema)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    Validates reg ctx s v1 ↔ Validates reg ctx s v2 := by
  constructor
  · rintro ⟨out1, ⟨n, hn⟩, hv1⟩
    rcases evalFuel_of_value_eqv reg n ctx s out1 hwf1 hwf2 heqv hn with ⟨out2, hn2, hveq, _⟩
    exact ⟨out2, ⟨n, hn2⟩, by rw [← hveq, hv1]⟩
  · rintro ⟨out2, ⟨n, hn⟩, hv2⟩
    rcases evalFuel_of_value_eqv reg n ctx s out2 hwf2 hwf1 (Value.eqv_symm heqv) hn with ⟨out1, hn1, hveq, _⟩
    exact ⟨out1, ⟨n, hn1⟩, by rw [← hveq, hv2]⟩

/-- Closed-schema specialization of `validates_of_value_eqv` (zero restrictions on `s`). -/
theorem validatesClosed_of_value_eqv (spec : Specification) (s : Schema)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    ValidatesClosed spec s v1 ↔ ValidatesClosed spec s v2 :=
  validates_of_value_eqv Registry.empty _ s hwf1 hwf2 heqv

/-! ### 3. Draft 2020-12 / JSON Schema v1 Dialect Agreement Theorem -/

mutual
/-- Static check covering **all** lexical subschemas (including `unevaluatedItems` and
`unevaluatedProperties`): true iff no subschema declares both `$id` and `$schema`
(so entering any subschema cannot switch active vocabularies via a custom metaschema).
Structurally recursive so `by decide` reduces directly in the kernel. -/
def noDialectSwitch : Schema → Bool
  | .bool _ => true
  | .obj o =>
    !(o.id.isSome && o.schemaUri.isSome) && objNoSubDialectSwitch o

def objNoSubDialectSwitch : SchemaObj → Bool
  | { allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties,
      additionalProperties, propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    optListNDS allOf && optListNDS anyOf && optListNDS oneOf &&
    optNDS «not» && optNDS «if» && optNDS «then» && optNDS «else» &&
    optAssocNDS dependentSchemas && optListNDS prefixItems &&
    optNDS items && optNDS contains &&
    optAssocNDS properties && optAssocNDS patternProperties &&
    optNDS additionalProperties && optNDS propertyNames &&
    optNDS unevaluatedItems && optNDS unevaluatedProperties

def optNDS : Option Schema → Bool
  | none => true
  | some s => noDialectSwitch s

def listNDS : List Schema → Bool
  | [] => true
  | s :: rest => noDialectSwitch s && listNDS rest

def optListNDS : Option (List Schema) → Bool
  | none => true
  | some xs => listNDS xs

def assocNDS : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => noDialectSwitch s && assocNDS rest

def optAssocNDS : Option (List (String × Schema)) → Bool
  | none => true
  | some xs => assocNDS xs
end

theorem objNoSubDialectSwitch_unfold (o : SchemaObj) :
    objNoSubDialectSwitch o =
      (optListNDS o.allOf && optListNDS o.anyOf && optListNDS o.oneOf &&
       optNDS o.«not» && optNDS o.«if» && optNDS o.«then» && optNDS o.«else» &&
       optAssocNDS o.dependentSchemas && optListNDS o.prefixItems &&
       optNDS o.items && optNDS o.contains &&
       optAssocNDS o.properties && optAssocNDS o.patternProperties &&
       optNDS o.additionalProperties && optNDS o.propertyNames &&
       optNDS o.unevaluatedItems && optNDS o.unevaluatedProperties) := by
  cases o; rfl

/-- True iff no proper subschema of `s` performs a `$id`+`$schema` vocabulary switch
(allows the root itself to declare both `$id` and `$schema`). -/
def noSubDialectSwitch : Schema → Bool
  | .bool _ => true
  | .obj o => objNoSubDialectSwitch o

theorem noDialectSwitch_imp_noSub (s : Schema) (h : noDialectSwitch s = true) :
    noSubDialectSwitch s = true := by
  cases s with
  | bool _ => rfl
  | obj o =>
    rw [noDialectSwitch.eq_def] at h
    simp only [Bool.and_eq_true] at h
    exact h.2

theorem listNDS_mem {ss : List Schema} (h : listNDS ss = true) {s : Schema} (hm : s ∈ ss) :
    noDialectSwitch s = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    rw [listNDS.eq_def] at h
    simp only [Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

theorem assocNDS_mem {ps : List (String × Schema)} (h : assocNDS ps = true)
    {k : String} {s : Schema} (hm : (k, s) ∈ ps) :
    noDialectSwitch s = true := by
  induction ps with
  | nil => cases hm
  | cons kv rest ih =>
    rcases kv with ⟨k', x⟩
    rw [assocNDS.eq_def] at h
    simp only [Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem objIsSelfContained_unfold (o : SchemaObj) :
    Schema.isSelfContained (.obj o) =
      (o.ref.isNone && o.dynamicRef.isNone &&
       Schema.optListSC o.allOf && Schema.optListSC o.anyOf && Schema.optListSC o.oneOf &&
       Schema.optSC o.«not» && Schema.optSC o.«if» && Schema.optSC o.«then» && Schema.optSC o.«else» &&
       Schema.optAssocSC o.dependentSchemas && Schema.optListSC o.prefixItems &&
       Schema.optSC o.items && Schema.optSC o.contains &&
       Schema.optAssocSC o.properties && Schema.optAssocSC o.patternProperties &&
       Schema.optSC o.additionalProperties && Schema.optSC o.propertyNames &&
       Schema.optSC o.unevaluatedItems && Schema.optSC o.unevaluatedProperties) := by
  cases o; rfl

private theorem listSC_mem {ss : List Schema} (h : Schema.listSC ss = true) {s : Schema} (hm : s ∈ ss) :
    s.isSelfContained = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    simp only [Schema.listSC, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem assocSC_mem {ps : List (String × Schema)} (h : Schema.assocSC ps = true)
    {k : String} {s : Schema} (hm : (k, s) ∈ ps) :
    s.isSelfContained = true := by
  induction ps with
  | nil => cases hm
  | cons kv rest ih =>
    rcases kv with ⟨k', x⟩
    simp only [Schema.assocSC, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem enterSubschema_preserves_loc_base_ptr_voc
    (reg1 reg2 : Registry) {c1 c2 : EvalCtx} (kws : List String) {sub : Schema}
    (hloc : c1.instanceLocation = c2.instanceLocation)
    (hbase : c1.baseUri = c2.baseUri)
    (hptr : c1.schemaPointer = c2.schemaPointer)
    (hvoc : c1.spec.vocabularies = c2.spec.vocabularies)
    (hns : noDialectSwitch sub = true) :
    let d1 := c1.enterSubschema reg1 kws sub
    let d2 := c2.enterSubschema reg2 kws sub
    d1.instanceLocation = d2.instanceLocation ∧
    d1.baseUri = d2.baseUri ∧
    d1.schemaPointer = d2.schemaPointer ∧
    d1.spec.vocabularies = d2.spec.vocabularies := by
  dsimp only
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => exact ⟨hloc, hbase, by rw [hptr], hvoc⟩
  | obj o =>
    rw [noDialectSwitch.eq_def] at hns
    simp only [Bool.and_eq_true] at hns
    dsimp only
    cases hid : o.id with
    | none => exact ⟨hloc, hbase, by rw [hptr], hvoc⟩
    | some idStr =>
      dsimp only
      cases (Url.RFC3986.stripFragment idStr).isEmpty with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hloc, hbase, by rw [hptr], hvoc⟩
      | false =>
        have hsu : o.schemaUri = none := by
          cases h : o.schemaUri with
          | none => rfl
          | some _ => simp [hid, h] at hns
        simp only [Bool.not_false, ↓reduceIte, hsu, Registry.resolveSpecification]
        exact ⟨hloc, by rw [hbase], trivial, hvoc⟩

private theorem stepResult_bind_congr {α β : Type} {r1 r2 : StepResult α}
    {f1 f2 : α → StepResult β} (hr : r1 = r2) (hf : ∀ a, f1 a = f2 a) :
    r1.bind f1 = r2.bind f2 := by
  rw [hr]; congr 1; funext a; exact hf a

/--
**Dialect Agreement (Step-Indexed)**:
Any two contexts with identical `instanceLocation`, `baseUri`, `schemaPointer`, and
`spec.vocabularies` (differing arbitrarily in `spec.dialect`, `dynamicScope`, and `Registry`!)
produce the *exact* same `StepResult EvalOutcome` (including annotations and errors) on every
self-contained schema without embedded `$id`+`$schema` vocabulary switches — including schemas
using `unevaluatedProperties`, `unevaluatedItems`, metadata, format, content, and unknown keywords!
-/
theorem evalFuel_dialect_irrel_of_selfContained (reg1 reg2 : Registry) :
    ∀ (n : Nat) (c1 c2 : EvalCtx) (s : Schema) (v : Value),
      c1.instanceLocation = c2.instanceLocation →
      c1.baseUri = c2.baseUri →
      c1.schemaPointer = c2.schemaPointer →
      c1.spec.vocabularies = c2.spec.vocabularies →
      s.isSelfContained = true →
      noSubDialectSwitch s = true →
      evalFuel reg1 n c1 s v = evalFuel reg2 n c2 s v := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro c1 c2 s v hloc hbase hptr hvoc hsc hns
    have hsloc : c1.schemaLocation = c2.schemaLocation := by
      simp [EvalCtx.schemaLocation, hbase, hptr]
    have hrec : ∀ (kws : List String) (sub : Schema) (w : Value) (loc : JsonPointer),
        sub.isSelfContained = true → noDialectSwitch sub = true →
        evalFuel reg1 k ((c1.enterSubschema reg1 kws sub).withInstanceLoc loc) sub w =
        evalFuel reg2 k ((c2.enterSubschema reg2 kws sub).withInstanceLoc loc) sub w := by
      intro kws sub w loc hsc' hnv'
      rcases enterSubschema_preserves_loc_base_ptr_voc reg1 reg2 kws hloc hbase hptr hvoc hnv' with
        ⟨_, hb', hp', hv'⟩
      exact ih _ _ sub w rfl hb' hp' hv' hsc' (noDialectSwitch_imp_noSub sub hnv')
    have hrecSame : ∀ (kws : List String) (sub : Schema) (w : Value),
        sub.isSelfContained = true → noDialectSwitch sub = true →
        evalFuel reg1 k (c1.enterSubschema reg1 kws sub) sub w =
        evalFuel reg2 k (c2.enterSubschema reg2 kws sub) sub w := by
      intro kws sub w hsc' hnv'
      rcases enterSubschema_preserves_loc_base_ptr_voc reg1 reg2 kws hloc hbase hptr hvoc hnv' with
        ⟨hl', hb', hp', hv'⟩
      exact ih _ _ sub w hl' hb' hp' hv' hsc' (noDialectSwitch_imp_noSub sub hnv')
    cases s with
    | bool b =>
      cases b <;> simp [evalFuel, evalNode, hloc, hsloc]
    | obj o =>
      rw [objIsSelfContained_unfold] at hsc
      simp only [Bool.and_eq_true] at hsc
      rcases hsc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨href, hdref⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩, hthen⟩, helse⟩,
        hdep⟩, hpre⟩, hit⟩, hcont⟩, hprop⟩, hpat⟩, hadd⟩, hpn⟩, hui⟩, hup⟩
      simp only [noSubDialectSwitch] at hns
      rw [objNoSubDialectSwitch_unfold] at hns
      simp only [Bool.and_eq_true] at hns
      rcases hns with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallN, hanyN⟩, honeN⟩, hnotN⟩, hifN⟩, hthenN⟩, helseN⟩,
        hdepN⟩, hpreN⟩, hitN⟩, hcontN⟩, hpropN⟩, hpatN⟩, haddN⟩, hpnN⟩, huiN⟩, hupN⟩
      have hrefNone : o.ref = none := by cases h : o.ref <;> simp [h] at href ⊢
      have hdrefNone : o.dynamicRef = none := by cases h : o.dynamicRef <;> simp [h] at hdref ⊢
      have hfoldEq : ∀ {α β : Type} {f1 f2 : β → α → StepResult β} (xs : List α) (acc : β),
          (∀ a x, x ∈ xs → f1 a x = f2 a x) → foldStep f1 acc xs = foldStep f2 acc xs := by
        intro α β f1 f2 xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ihr =>
          intro acc hf
          simp only [foldStep, hf acc x List.mem_cons_self]
          cases f2 acc x with
          | outOfFuel => rfl
          | err _ => rfl
          | ok acc' => exact ihr acc' fun a y hy => hf a y (List.mem_cons_of_mem _ hy)
      have hfoldIdxEq : ∀ {α β : Type} {f1 f2 : β → Nat → α → StepResult β} (xs : List α) (idx : Nat) (acc : β),
          (∀ a i x, x ∈ xs → f1 a i x = f2 a i x) → foldStepIdx f1 idx acc xs = foldStepIdx f2 idx acc xs := by
        intro α β f1 f2 xs
        induction xs with
        | nil => intro idx acc _; rfl
        | cons x rest ihr =>
          intro idx acc hf
          simp only [foldStepIdx, hf acc idx x List.mem_cons_self]
          cases f2 acc idx x with
          | outOfFuel => rfl
          | err _ => rfl
          | ok acc' => exact ihr (idx + 1) acc' fun a i y hy => hf a i y (List.mem_cons_of_mem _ hy)
      have hmeta : collectDirectAnnotations c1 o v = collectDirectAnnotations c2 o v := by
        simp [collectDirectAnnotations, hloc, hsloc, hvoc]
      have hbodyEq : evalObjBody reg1 (evalFuel reg1 k) c1 o v = evalObjBody reg2 (evalFuel reg2 k) c2 o v := by
        unfold evalObjBody
        have hvalE : collectValidationErrors c1.instanceLocation c1.schemaLocation c1.spec.vocabularies o v =
            collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v := by
          rw [hloc, hsloc, hvoc]
        rw [hvalE]
        have hs1 : ∀ acc, evalRefStep reg1 (evalFuel reg1 k) c1 o v acc = evalRefStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; simp [evalRefStep, hvoc, hrefNone]
        have hs2 : ∀ acc, evalDynamicRefStep reg1 (evalFuel reg1 k) c1 o v acc = evalDynamicRefStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; simp [evalDynamicRefStep, hvoc, hdrefNone]
        have hs3 : ∀ acc, evalAllOfStep reg1 (evalFuel reg1 k) c1 o v acc = evalAllOfStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalAllOfStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.allOf with
            | none => rfl
            | some subs =>
              dsimp only
              rw [h] at hall hallN; rw [optListNDS.eq_def] at hallN
              congr 1; apply hfoldIdxEq; intro st i sub hm
              rw [hrecSame ["allOf", toString i] sub v (listSC_mem hall hm) (listNDS_mem hallN hm)]
        have hs4 : ∀ acc, evalAnyOfStep reg1 (evalFuel reg1 k) c1 o v acc = evalAnyOfStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalAnyOfStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.anyOf with
            | none => rfl
            | some subs =>
              dsimp only
              rw [h] at hany hanyN; rw [optListNDS.eq_def] at hanyN
              congr 1; apply hfoldIdxEq; intro st i sub hm
              rw [hrecSame ["anyOf", toString i] sub v (listSC_mem hany hm) (listNDS_mem hanyN hm)]
        have hs5 : ∀ acc, evalOneOfStep reg1 (evalFuel reg1 k) c1 o v acc = evalOneOfStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalOneOfStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.oneOf with
            | none => rfl
            | some subs =>
              dsimp only
              rw [h] at hone honeN; rw [optListNDS.eq_def] at honeN
              congr 1; apply hfoldIdxEq; intro st i sub hm
              rw [hrecSame ["oneOf", toString i] sub v (listSC_mem hone hm) (listNDS_mem honeN hm)]
        have hs6 : ∀ acc, evalNotStep reg1 (evalFuel reg1 k) c1 o v acc = evalNotStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalNotStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.«not» with
            | none => rfl
            | some sub =>
              dsimp only
              rw [h] at hnot hnotN; rw [optNDS.eq_def] at hnotN
              rw [hrecSame ["not"] sub v hnot hnotN]
        have hs7 : ∀ acc, evalIfThenElseStep reg1 (evalFuel reg1 k) c1 o v acc = evalIfThenElseStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalIfThenElseStep; rw [hvoc]
          split
          · rfl
          · cases h : o.«if» with
            | none => rfl
            | some ifS =>
              dsimp only
              rw [h] at hif hifN; rw [optNDS.eq_def] at hifN
              rw [hrecSame ["if"] ifS v hif hifN]
              congr 1; funext ifRes; split
              · cases ht : o.«then» with
                | none => rfl
                | some thenS =>
                  dsimp only
                  rw [ht] at hthen hthenN; rw [optNDS.eq_def] at hthenN
                  rw [hrecSame ["then"] thenS v hthen hthenN]
              · cases he : o.«else» with
                | none => rfl
                | some elseS =>
                  dsimp only
                  rw [he] at helse helseN; rw [optNDS.eq_def] at helseN
                  rw [hrecSame ["else"] elseS v helse helseN]
        have hs8 : ∀ acc, evalDependentSchemasStep reg1 (evalFuel reg1 k) c1 o v acc = evalDependentSchemasStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalDependentSchemasStep; rw [hvoc]
          split
          · rfl
          · cases h : o.dependentSchemas <;> cases v <;> try rfl
            rename_i ds fs
            dsimp only
            rw [h] at hdep hdepN; rw [optAssocNDS.eq_def] at hdepN
            congr 1; apply hfoldEq; intro st ⟨prop, sub⟩ hm
            split
            · rw [hrecSame ["dependentSchemas", prop] sub (.obj fs) (assocSC_mem hdep hm) (assocNDS_mem hdepN hm)]
            · rfl
        have hs9 : ∀ acc, evalPrefixItemsStep reg1 (evalFuel reg1 k) c1 o v acc = evalPrefixItemsStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalPrefixItemsStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.prefixItems <;> cases v <;> try rfl
            rename_i ps xs
            dsimp only
            rw [h] at hpre hpreN; rw [optListNDS.eq_def] at hpreN
            congr 1; apply hfoldIdxEq; intro st i sub hm
            cases xs[i]? with
            | none => rfl
            | some item =>
              dsimp only
              rw [hrec ["prefixItems", toString i] sub item (c2.instanceLocation.pushIndex i) (listSC_mem hpre hm) (listNDS_mem hpreN hm)]
        have hs10 : ∀ acc, evalItemsStep reg1 (evalFuel reg1 k) c1 o v acc = evalItemsStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalItemsStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.items <;> cases v <;> try rfl
            rename_i itemsS xs
            dsimp only
            rw [h] at hit hitN; rw [optNDS.eq_def] at hitN
            congr 1; apply hfoldIdxEq; intro st i item _
            cases o.prefixItems with
            | none =>
              dsimp only; split
              · rfl
              · rw [hrec ["items"] itemsS item (c2.instanceLocation.pushIndex i) hit hitN]
            | some ps =>
              dsimp only; split
              · rfl
              · rw [hrec ["items"] itemsS item (c2.instanceLocation.pushIndex i) hit hitN]
        have hs11 : ∀ acc, evalContainsStep reg1 (evalFuel reg1 k) c1 o v acc = evalContainsStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalContainsStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.contains <;> cases v <;> try rfl
            rename_i contS xs
            dsimp only
            rw [h] at hcont hcontN; rw [optNDS.eq_def] at hcontN
            congr 1; apply hfoldIdxEq; intro st i item _
            rw [hrec ["contains"] contS item (c2.instanceLocation.pushIndex i) hcont hcontN]
        have hs12 : ∀ acc, evalPropertiesStep reg1 (evalFuel reg1 k) c1 o v acc = evalPropertiesStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalPropertiesStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.properties <;> cases v <;> try rfl
            rename_i props fs
            dsimp only
            rw [h] at hprop hpropN; rw [optAssocNDS.eq_def] at hpropN
            congr 1; apply hfoldEq; intro st ⟨pk, sub⟩ hm
            cases Value.lookupField fs pk with
            | none => rfl
            | some val =>
              dsimp only
              rw [hrec ["properties", pk] sub val (c2.instanceLocation.push pk) (assocSC_mem hprop hm) (assocNDS_mem hpropN hm)]
        have hs13 : ∀ acc, evalPatternPropertiesStep reg1 (evalFuel reg1 k) c1 o v acc = evalPatternPropertiesStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalPatternPropertiesStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.patternProperties <;> cases v <;> try rfl
            rename_i patProps fs
            dsimp only
            rw [h] at hpat hpatN; rw [optAssocNDS.eq_def] at hpatN
            congr 1; apply hfoldEq; intro st ⟨pat, sub⟩ hm
            apply hfoldEq; intro st2 ⟨pk, val⟩ _
            split
            · rw [hrec ["patternProperties", pat] sub val (c2.instanceLocation.push pk) (assocSC_mem hpat hm) (assocNDS_mem hpatN hm)]
            · rfl
        have hs14 : ∀ acc, evalAdditionalPropertiesStep reg1 (evalFuel reg1 k) c1 o v acc = evalAdditionalPropertiesStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalAdditionalPropertiesStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.additionalProperties <;> cases v <;> try rfl
            rename_i addS fs
            dsimp only
            rw [h] at hadd haddN; rw [optNDS.eq_def] at haddN
            congr 1; apply hfoldEq; intro st ⟨pk, val⟩ _
            split
            · rfl
            · rw [hrec ["additionalProperties"] addS val (c2.instanceLocation.push pk) hadd haddN]
        have hs15 : ∀ acc, evalPropertyNamesStep reg1 (evalFuel reg1 k) c1 o v acc = evalPropertyNamesStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalPropertyNamesStep; rw [hvoc]
          split
          · rfl
          · cases h : o.propertyNames <;> cases v <;> try rfl
            rename_i pnS fs
            dsimp only
            rw [h] at hpn hpnN; rw [optNDS.eq_def] at hpnN
            congr 1; apply hfoldEq; intro st ⟨pk, _⟩ _
            rw [hrecSame ["propertyNames"] pnS (.str pk) hpn hpnN]
        have hs16 : ∀ acc, evalUnevaluatedItemsStep reg1 (evalFuel reg1 k) c1 o v acc = evalUnevaluatedItemsStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalUnevaluatedItemsStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.unevaluatedItems <;> cases v <;> try rfl
            rename_i uiS xs
            dsimp only
            rw [h] at hui huiN; rw [optNDS.eq_def] at huiN
            congr 1; apply hfoldIdxEq; intro st i item _
            split
            · rfl
            · rw [hrec ["unevaluatedItems"] uiS item (c2.instanceLocation.pushIndex i) hui huiN]
        have hs17 : ∀ acc, evalUnevaluatedPropertiesStep reg1 (evalFuel reg1 k) c1 o v acc = evalUnevaluatedPropertiesStep reg2 (evalFuel reg2 k) c2 o v acc := by
          intro acc; unfold evalUnevaluatedPropertiesStep; rw [hvoc, hloc, hsloc]
          split
          · rfl
          · cases h : o.unevaluatedProperties <;> cases v <;> try rfl
            rename_i upS fs
            dsimp only
            rw [h] at hup hupN; rw [optNDS.eq_def] at hupN
            congr 1; apply hfoldEq; intro st ⟨pk, val⟩ _
            split
            · rfl
            · rw [hrec ["unevaluatedProperties"] upS val (c2.instanceLocation.push pk) hup hupN]
        refine stepResult_bind_congr (hs1 _) fun _ =>
          stepResult_bind_congr (hs2 _) fun _ =>
          stepResult_bind_congr (hs3 _) fun _ =>
          stepResult_bind_congr (hs4 _) fun _ =>
          stepResult_bind_congr (hs5 _) fun _ =>
          stepResult_bind_congr (hs6 _) fun _ =>
          stepResult_bind_congr (hs7 _) fun _ =>
          stepResult_bind_congr (hs8 _) fun _ =>
          stepResult_bind_congr (hs9 _) fun _ =>
          stepResult_bind_congr (hs10 _) fun _ =>
          stepResult_bind_congr (hs11 _) fun _ =>
          stepResult_bind_congr (hs12 _) fun _ =>
          stepResult_bind_congr (hs13 _) fun _ =>
          stepResult_bind_congr (hs14 _) fun _ =>
          stepResult_bind_congr (hs15 _) fun _ =>
          stepResult_bind_congr (hs16 _) fun _ => hs17 _
      simp only [evalFuel, evalNode, hbodyEq, hmeta]

/--
**Draft 2020-12 / JSON Schema v1 Dialect Agreement Theorem**:
On every self-contained schema without embedded `$id`+`$schema` vocabulary switches — **including**
schemas using `unevaluatedProperties`, `unevaluatedItems`, metadata, format, content, and unknown
keywords — Draft 2020-12 and JSON Schema v1 validate the exact same JSON instances (and even emit
identical annotations and errors).
-/
theorem draft202012_iff_v1_of_selfContained (s : Schema) (v : Value)
    (hsc : s.isSelfContained = true) (hns : noSubDialectSwitch s = true) :
    ValidatesClosed Specification.draft202012 s v ↔ ValidatesClosed Specification.v1 s v := by
  have heq : ∀ n,
      evalFuel Registry.empty n
        { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
          spec := Specification.draft202012, dynamicScope := DynamicScope.singleton "" Specification.draft202012 } s v =
      evalFuel Registry.empty n
        { instanceLocation := JsonPointer.empty, baseUri := "", schemaPointer := JsonPointer.empty,
          spec := Specification.v1, dynamicScope := DynamicScope.singleton "" Specification.v1 } s v :=
    fun n => evalFuel_dialect_irrel_of_selfContained Registry.empty Registry.empty n _ _ s v rfl rfl rfl rfl hsc hns
  unfold ValidatesClosed Validates EvaluatesTo
  simp only [heq]

end Jsonschema.Spec
