module

public import Jsonschema.Spec.Properties

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Annotation-Aware Schema Equivalence & Master 17-Keyword Congruence

Plain validation equivalence (`Validates s1 v ↔ Validates s2 v`) is **not** a congruence for JSON
Schema because `unevaluatedProperties` and `unevaluatedItems` observe the evaluation annotations
emitted by sibling applicators (e.g. `{"not": {"not": {"properties": {"a": true}}}}` validates the
same instances as `{"properties": {"a": true}}` at top level, yet emits no `"properties"` annotation
and therefore behaves differently next to `"unevaluatedProperties": false`).

This module defines **annotation-aware equivalence** (`SchemaAnnotEquivIn`, `SchemaAnnotEquiv`,
`SchemaAnnotEquivAll`), which requires identical termination/validity *and* evaluation-equivalent
annotations (`OutcomeEquiv`) at every JSON Pointer instance location. We then prove:

1. **Master Simultaneous Congruence (`congr_obj`)**: Replacing arbitrarily many subschemas across
   *all 17* subschema-bearing keyword positions of a `SchemaObj` (all 15 applicators **plus**
   `unevaluatedItems` and `unevaluatedProperties`, with arbitrary sibling keywords including `$ref`,
   `$dynamicRef`, and validations) preserves `SchemaAnnotEquivIn` — with **no** termination,
   annotation-freedom, or `$ref`-freedom restrictions.
2. **Multi-Layer Context Congruence (`congr_ctx`)**: Plugging annotation-equivalent schemas into
   any arbitrarily nested one-hole context `SchemaCtx` preserves `SchemaAnnotEquivIn` (whenever the
   context introduces no `$id`) and preserves `SchemaAnnotEquivAll` unconditionally.
3. **Annotation-Preserving Rewrites**: Permutations of `allOf`/`anyOf`/`oneOf`, identity/idempotence
   (`allOf [true, s]`, `anyOf [false, s]`, `allOf [s, s]`, `anyOf [s, s]`), and **double negation
   `not (not s) ≈ s`** for every schema emitting no evaluation annotations (`emitsNoEvalAnnots s = true`),
   lifting directly into any `unevaluatedProperties`/`unevaluatedItems` context!
-/

/-! ### 1. Declarative Outcome Agreement & Annotation-Aware Equivalence -/

/-- Two `(ctx, schema)` evaluations agree observationally on `v`: whenever either produces an
`EvalOutcome`, the other produces an `OutcomeEquiv` outcome (identical `valid` flag and
evaluation-equivalent annotations at every instance location). -/
def OutcomesAgree (reg : Registry) (c1 : EvalCtx) (s1 : Schema) (c2 : EvalCtx) (s2 : Schema)
    (v : Value) : Prop :=
  (∀ o1, EvaluatesTo reg c1 s1 v o1 → ∃ o2, EvaluatesTo reg c2 s2 v o2 ∧ OutcomeEquiv o1 o2) ∧
  (∀ o2, EvaluatesTo reg c2 s2 v o2 → ∃ o1, EvaluatesTo reg c1 s1 v o1 ∧ OutcomeEquiv o1 o2)

theorem outcomesAgree_refl (reg : Registry) (c : EvalCtx) (s : Schema) (v : Value) :
    OutcomesAgree reg c s c s v :=
  ⟨fun o ho => ⟨o, ho, outcomeEquiv_refl o⟩, fun o ho => ⟨o, ho, outcomeEquiv_refl o⟩⟩

theorem outcomesAgree_symm {reg : Registry} {c1 c2 : EvalCtx} {s1 s2 : Schema} {v : Value}
    (h : OutcomesAgree reg c1 s1 c2 s2 v) : OutcomesAgree reg c2 s2 c1 s1 v :=
  ⟨fun o2 ho2 => let ⟨o1, ho1, heq⟩ := h.2 o2 ho2; ⟨o1, ho1, outcomeEquiv_symm heq⟩,
   fun o1 ho1 => let ⟨o2, ho2, heq⟩ := h.1 o1 ho1; ⟨o2, ho2, outcomeEquiv_symm heq⟩⟩

theorem outcomesAgree_trans {reg : Registry} {c1 c2 c3 : EvalCtx} {s1 s2 s3 : Schema} {v : Value}
    (h12 : OutcomesAgree reg c1 s1 c2 s2 v) (h23 : OutcomesAgree reg c2 s2 c3 s3 v) :
    OutcomesAgree reg c1 s1 c3 s3 v :=
  ⟨fun o1 ho1 =>
     let ⟨o2, ho2, he12⟩ := h12.1 o1 ho1
     let ⟨o3, ho3, he23⟩ := h23.1 o2 ho2
     ⟨o3, ho3, outcomeEquiv_trans he12 he23⟩,
   fun o3 ho3 =>
     let ⟨o2, ho2, he23⟩ := h23.2 o3 ho3
     let ⟨o1, ho1, he12⟩ := h12.2 o2 ho2
     ⟨o1, ho1, outcomeEquiv_trans he12 he23⟩⟩

theorem outcomesAgree_sameSemCtx (reg : Registry) {c1 c2 : EvalCtx} (hs : SameSemCtx c1 c2)
    (s : Schema) (v : Value) : OutcomesAgree reg c1 s c2 s v := by
  constructor
  · intro o1 ⟨n, hn⟩
    obtain ⟨o2, ho2, hv, han⟩ := evalFuel_sameSemCtx reg n c1 c2 s v o1 hs hn
    exact ⟨o2, ⟨n, ho2⟩, hv, han⟩
  · intro o2 ⟨n, hn⟩
    obtain ⟨o1, ho1, hv, han⟩ := evalFuel_sameSemCtx reg n c2 c1 s v o2 (sameSemCtx_symm hs) hn
    exact ⟨o1, ⟨n, ho1⟩, hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩

theorem OutcomesAgree.validates_iff {reg : Registry} {c1 c2 : EvalCtx} {s1 s2 : Schema} {v : Value}
    (h : OutcomesAgree reg c1 s1 c2 s2 v) :
    Validates reg c1 s1 v ↔ Validates reg c2 s2 v :=
  ⟨fun ⟨o1, ho1, hv1⟩ => let ⟨o2, ho2, heq⟩ := h.1 o1 ho1; ⟨o2, ho2, heq.1.symm.trans hv1⟩,
   fun ⟨o2, ho2, hv2⟩ => let ⟨o1, ho1, heq⟩ := h.2 o2 ho2; ⟨o1, ho1, heq.1.trans hv2⟩⟩

/-- Construct a canonical `EvalCtx` at instance location `instLoc` and empty schema pointer. -/
def mkScopeCtx (instLoc : JsonPointer) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) : EvalCtx :=
  { instanceLocation := instLoc
    baseUri := baseUri
    schemaPointer := JsonPointer.empty
    spec := spec
    dynamicScope := scope }

/-- Annotation-aware equivalence of `s1` and `s2` within a fixed registry `reg` and semantic scope
`(baseUri, spec, scope)`: for every instance location `instLoc` and every JSON value `v`,
entering `s1` and entering `s2` from that scope produce `OutcomesAgree`. -/
def SchemaAnnotEquivIn (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s1 s2 : Schema) : Prop :=
  ∀ (instLoc : JsonPointer) (v : Value),
    let c := mkScopeCtx instLoc baseUri spec scope
    OutcomesAgree reg (c.enterSubschema reg [] s1) s1 (c.enterSubschema reg [] s2) s2 v

/-- Global annotation-aware equivalence at a fixed `Specification` (across all registries,
base URIs, and dynamic scopes). -/
def SchemaAnnotEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope),
    SchemaAnnotEquivIn reg baseUri spec scope s1 s2

/-- Universal annotation-aware equivalence across *every* registry, base URI, specification,
and dynamic scope. Preserved by *arbitrary* `SchemaCtx` (even contexts containing `$id`/`$schema`). -/
def SchemaAnnotEquivAll (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry) (baseUri : String) (spec : Specification) (scope : DynamicScope),
    SchemaAnnotEquivIn reg baseUri spec scope s1 s2

namespace SchemaAnnotEquivIn

theorem refl (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s : Schema) :
    SchemaAnnotEquivIn reg baseUri spec scope s s :=
  fun _ _ => outcomesAgree_refl _ _ _ _

theorem symm {reg : Registry} {baseUri : String} {spec : Specification}
    {scope : DynamicScope} {s1 s2 : Schema}
    (h : SchemaAnnotEquivIn reg baseUri spec scope s1 s2) :
    SchemaAnnotEquivIn reg baseUri spec scope s2 s1 :=
  fun loc v => outcomesAgree_symm (h loc v)

theorem trans {reg : Registry} {baseUri : String} {spec : Specification}
    {scope : DynamicScope} {s1 s2 s3 : Schema}
    (h12 : SchemaAnnotEquivIn reg baseUri spec scope s1 s2)
    (h23 : SchemaAnnotEquivIn reg baseUri spec scope s2 s3) :
    SchemaAnnotEquivIn reg baseUri spec scope s1 s3 :=
  fun loc v => outcomesAgree_trans (h12 loc v) (h23 loc v)

/-- Transfer `SchemaAnnotEquivIn` to any `EvalCtx` matching `(baseUri, spec, scope)`,
with arbitrary `schemaPointer`, keyword path `kws`, and overridden instance location `loc`. -/
theorem outcomesAgree_enter {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema}
    (h : SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope s1 s2)
    (kws : List String) (loc : JsonPointer) (v : Value) :
    OutcomesAgree reg
      ((ctx.enterSubschema reg kws s1).withInstanceLoc loc) s1
      ((ctx.enterSubschema reg kws s2).withInstanceLoc loc) s2 v := by
  have h0 := h loc v
  have hs1 : SameSemCtx ((ctx.enterSubschema reg kws s1).withInstanceLoc loc)
      ((mkScopeCtx loc ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) := by
    have hsem : SameSemCtx (ctx.withInstanceLoc loc)
        (mkScopeCtx loc ctx.baseUri ctx.spec ctx.dynamicScope) := ⟨rfl, rfl, rfl, rfl⟩
    have he := sameSemCtx_enterSubschema_kws reg hsem kws [] s1
    have hcomm : SameSemCtx ((ctx.enterSubschema reg kws s1).withInstanceLoc loc)
        ((ctx.withInstanceLoc loc).enterSubschema reg kws s1) := by
      cases s1 with
      | bool _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | obj o =>
        unfold EvalCtx.enterSubschema EvalCtx.withInstanceLoc
        dsimp only
        cases o.id with
        | none => exact ⟨rfl, rfl, rfl, rfl⟩
        | some idStr =>
          dsimp only
          by_cases hne : (!(Url.RFC3986.stripFragment idStr).isEmpty) = true
          · simp only [hne, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [hne]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact sameSemCtx_trans hcomm he
  have hs2 : SameSemCtx ((mkScopeCtx loc ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2)
      ((ctx.enterSubschema reg kws s2).withInstanceLoc loc) := by
    have hsem : SameSemCtx (mkScopeCtx loc ctx.baseUri ctx.spec ctx.dynamicScope)
        (ctx.withInstanceLoc loc) := ⟨rfl, rfl, rfl, rfl⟩
    have he := sameSemCtx_enterSubschema_kws reg hsem [] kws s2
    have hcomm : SameSemCtx ((ctx.withInstanceLoc loc).enterSubschema reg kws s2)
        ((ctx.enterSubschema reg kws s2).withInstanceLoc loc) := by
      cases s2 with
      | bool _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | obj o =>
        unfold EvalCtx.enterSubschema EvalCtx.withInstanceLoc
        dsimp only
        cases o.id with
        | none => exact ⟨rfl, rfl, rfl, rfl⟩
        | some idStr =>
          dsimp only
          by_cases hne : (!(Url.RFC3986.stripFragment idStr).isEmpty) = true
          · simp only [hne, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [hne]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact sameSemCtx_trans he hcomm
  exact outcomesAgree_trans (outcomesAgree_sameSemCtx reg hs1 s1 v)
    (outcomesAgree_trans h0 (outcomesAgree_sameSemCtx reg hs2 s2 v))

theorem outcomesAgree_enter_sameLoc {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema}
    (h : SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope s1 s2)
    (kws : List String) (v : Value) :
    OutcomesAgree reg
      (ctx.enterSubschema reg kws s1) s1
      (ctx.enterSubschema reg kws s2) s2 v := by
  have h1 := outcomesAgree_enter h kws ctx.instanceLocation v
  have hw : ∀ (c : EvalCtx) (s : Schema),
      ((c.enterSubschema reg kws s).withInstanceLoc c.instanceLocation) =
      c.enterSubschema reg kws s := by
    intro c s
    cases c with
    | mk iloc buri sptr sp dsc =>
      cases s with
      | bool _ => rfl
      | obj o =>
        unfold EvalCtx.enterSubschema EvalCtx.withInstanceLoc
        dsimp only
        cases o.id with
        | none => rfl
        | some idStr =>
          dsimp only
          by_cases hne : (!(Url.RFC3986.stripFragment idStr).isEmpty) = true
          · simp only [hne, ↓reduceIte]
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [hw ctx s1, hw ctx s2] at h1
  exact h1

/-- Annotation equivalence implies plain validation equivalence whenever `enterSubschema` preserves
`SameSemCtx` for `s1` and `s2` (in particular whenever `s1.noRootId = true` and `s2.noRootId = true`). -/
theorem to_validates_iff {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema}
    (h : SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope s1 s2)
    (hs1 : SameSemCtx (ctx.enterSubschema reg [] s1) ctx)
    (hs2 : SameSemCtx (ctx.enterSubschema reg [] s2) ctx) (v : Value) :
    Validates reg ctx s1 v ↔ Validates reg ctx s2 v := by
  have hag : OutcomesAgree reg ctx s1 ctx s2 v :=
    outcomesAgree_trans (outcomesAgree_sameSemCtx reg (sameSemCtx_symm hs1) s1 v)
      (outcomesAgree_trans (outcomesAgree_enter_sameLoc h [] v)
        (outcomesAgree_sameSemCtx reg hs2 s2 v))
  constructor
  · rintro ⟨o1, ho1, hv1⟩
    obtain ⟨o2, ho2, hveq, _⟩ := hag.1 o1 ho1
    exact ⟨o2, ho2, hveq ▸ hv1⟩
  · rintro ⟨o2, ho2, hv2⟩
    obtain ⟨o1, ho1, hveq, _⟩ := hag.2 o2 ho2
    exact ⟨o1, ho1, hveq.symm ▸ hv2⟩

end SchemaAnnotEquivIn

theorem SchemaAnnotEquiv.refl (spec : Specification) (s : Schema) :
    SchemaAnnotEquiv spec s s := fun _ _ _ => SchemaAnnotEquivIn.refl _ _ _ _ _

theorem SchemaAnnotEquiv.symm {spec : Specification} {s1 s2 : Schema}
    (h : SchemaAnnotEquiv spec s1 s2) : SchemaAnnotEquiv spec s2 s1 :=
  fun r b sc => (h r b sc).symm

theorem SchemaAnnotEquiv.trans {spec : Specification} {s1 s2 s3 : Schema}
    (h12 : SchemaAnnotEquiv spec s1 s2) (h23 : SchemaAnnotEquiv spec s2 s3) :
    SchemaAnnotEquiv spec s1 s3 :=
  fun r b sc => (h12 r b sc).trans (h23 r b sc)

theorem SchemaAnnotEquivAll.toSpec {s1 s2 : Schema} (h : SchemaAnnotEquivAll s1 s2)
    (spec : Specification) : SchemaAnnotEquiv spec s1 s2 :=
  fun reg baseUri scope => h reg baseUri spec scope

theorem SchemaAnnotEquivAll.refl (s : Schema) : SchemaAnnotEquivAll s s :=
  fun _ _ _ _ => SchemaAnnotEquivIn.refl _ _ _ _ _

theorem SchemaAnnotEquivAll.symm {s1 s2 : Schema} (h : SchemaAnnotEquivAll s1 s2) :
    SchemaAnnotEquivAll s2 s1 := fun r b sp sc => (h r b sp sc).symm

theorem SchemaAnnotEquivAll.trans {s1 s2 s3 : Schema}
    (h12 : SchemaAnnotEquivAll s1 s2) (h23 : SchemaAnnotEquivAll s2 s3) :
    SchemaAnnotEquivAll s1 s3 := fun r b sp sc => (h12 r b sp sc).trans (h23 r b sp sc)

/-! ### 2. Fuel-Monotonic Existential-Lift Infrastructure -/

private def StepMono {α : Type} (f : Nat → StepResult α) : Prop :=
  ∀ {m n a}, m ≤ n → f m = .ok a → f n = .ok a

private theorem stepMono_const {α : Type} (r : StepResult α) : StepMono (fun _ => r) :=
  fun _ h => h

private theorem stepMono_map {α β : Type} {f : Nat → StepResult α} (g : α → β)
    (hf : StepMono f) : StepMono (fun n => (f n).map g) := by
  intro m n b hle hok
  cases hfm : f m with
  | ok a =>
    simp only [hfm, StepResult.map, StepResult.ok.injEq] at hok
    have hfn := hf hle hfm
    simp only [hfn, StepResult.map, hok]
  | err _ => simp [hfm, StepResult.map] at hok
  | outOfFuel => simp [hfm, StepResult.map] at hok

private theorem stepMono_bind {α β : Type} {f : Nat → StepResult α} {g : Nat → α → StepResult β}
    (hf : StepMono f) (hg : ∀ a, StepMono (fun n => g n a)) :
    StepMono (fun n => (f n).bind (g n)) := by
  intro m n b hle hok
  cases hfm : f m with
  | ok a =>
    simp only [hfm, StepResult.bind] at hok
    have hfn := hf hle hfm
    simp only [hfn, StepResult.bind]
    exact hg a hle hok
  | err _ => simp [hfm, StepResult.bind] at hok
  | outOfFuel => simp [hfm, StepResult.bind] at hok

private theorem stepMono_foldStep {α β : Type} {f : Nat → β → α → StepResult β}
    (hf : ∀ acc x, StepMono (fun n => f n acc x)) (xs : List α) (acc : β) :
    StepMono (fun n => foldStep (f n) acc xs) := by
  induction xs generalizing acc with
  | nil => exact stepMono_const (.ok acc)
  | cons x rest ih =>
    exact stepMono_bind (hf acc x) (fun acc' => ih acc')

private theorem stepMono_foldStepIdx {α β : Type} {f : Nat → β → Nat → α → StepResult β}
    (hf : ∀ acc i x, StepMono (fun n => f n acc i x)) (xs : List α) (idx : Nat) (acc : β) :
    StepMono (fun n => foldStepIdx (f n) idx acc xs) := by
  induction xs generalizing idx acc with
  | nil => exact stepMono_const (.ok acc)
  | cons x rest ih =>
    exact stepMono_bind (hf acc idx x) (fun acc' => ih (idx + 1) acc')

private theorem bind_lift {α β : Type}
    {r1 : StepResult α} {r2 : Nat → StepResult α}
    {f1 : α → StepResult β} {f2 : Nat → α → StepResult β}
    {Ra : α → α → Prop} {Rb : β → β → Prop}
    (hr2m : StepMono r2) (hf2m : ∀ a, StepMono (fun n => f2 n a))
    (hr : ∀ a1, r1 = .ok a1 → ∃ n a2, r2 n = .ok a2 ∧ Ra a1 a2)
    (hf : ∀ a1 a2 b1, Ra a1 a2 → f1 a1 = .ok b1 → ∃ n b2, f2 n a2 = .ok b2 ∧ Rb b1 b2)
    {b1 : β} (hok : r1.bind f1 = .ok b1) :
    ∃ n b2, (r2 n).bind (f2 n) = .ok b2 ∧ Rb b1 b2 := by
  cases h1 : r1 with
  | ok a1 =>
    simp only [h1, StepResult.bind] at hok
    obtain ⟨n1, a2, hr2, hra⟩ := hr a1 h1
    obtain ⟨n2, b2, hf2, hrb⟩ := hf a1 a2 b1 hra hok
    refine ⟨max n1 n2, b2, ?_, hrb⟩
    rw [hr2m (Nat.le_max_left n1 n2) hr2]
    exact hf2m a2 (Nat.le_max_right n1 n2) hf2
  | err _ => simp [h1, StepResult.bind] at hok
  | outOfFuel => simp [h1, StepResult.bind] at hok

private theorem map_lift {α β : Type}
    {r1 : StepResult α} {r2 : Nat → StepResult α}
    {g1 g2 : α → β} {Ra : α → α → Prop} {Rb : β → β → Prop}
    (hr : ∀ a1, r1 = .ok a1 → ∃ n a2, r2 n = .ok a2 ∧ Ra a1 a2)
    (hg : ∀ a1 a2, Ra a1 a2 → Rb (g1 a1) (g2 a2))
    {b1 : β} (hok : r1.map g1 = .ok b1) :
    ∃ n b2, (r2 n).map g2 = .ok b2 ∧ Rb b1 b2 := by
  cases h1 : r1 with
  | ok a1 =>
    simp only [h1, StepResult.map, StepResult.ok.injEq] at hok
    subst hok
    obtain ⟨n, a2, hr2, hra⟩ := hr a1 h1
    exact ⟨n, g2 a2, by rw [hr2]; rfl, hg a1 a2 hra⟩
  | err _ => simp [h1, StepResult.map] at hok
  | outOfFuel => simp [h1, StepResult.map] at hok

/-- Pointwise relation lifted to `List α`. -/
inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | nil : ListRel R [] []
  | cons {x y : α} {xs ys : List α} : R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

theorem listRel_refl {α : Type} {R : α → α → Prop} (hr : ∀ x, R x x) :
    ∀ xs : List α, ListRel R xs xs
  | [] => .nil
  | x :: xs => .cons (hr x) (listRel_refl hr xs)

theorem listRel_symm {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) :
    ∀ {xs ys : List α}, ListRel R xs ys → ListRel R ys xs
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons (hs h) (listRel_symm hs hr)

theorem listRel_length {α : Type} {R : α → α → Prop} {xs ys : List α} (h : ListRel R xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem foldStep_lift {α β : Type} {R : α → α → Prop} {Rel : β → β → Prop}
    {f1 : β → α → StepResult β} {f2 : Nat → β → α → StepResult β}
    (hf2m : ∀ s x, StepMono (fun n => f2 n s x))
    (hstep : ∀ s1 s2 x1 x2 s1', Rel s1 s2 → R x1 x2 → f1 s1 x1 = .ok s1' →
      ∃ n s2', f2 n s2 x2 = .ok s2' ∧ Rel s1' s2')
    {xs1 xs2 : List α} (hxs : ListRel R xs1 xs2) :
    ∀ {s1 s2 s1'}, Rel s1 s2 → foldStep f1 s1 xs1 = .ok s1' →
      ∃ n s2', foldStep (f2 n) s2 xs2 = .ok s2' ∧ Rel s1' s2' := by
  induction hxs with
  | nil =>
    intro s1 s2 s1' hrel hok
    simp only [foldStep, StepResult.ok.injEq] at hok; subst hok
    exact ⟨0, s2, rfl, hrel⟩
  | cons hx hrest ih =>
    intro s1 s2 s1' hrel hok
    simp only [foldStep] at hok ⊢
    exact bind_lift (hf2m s2 _) (fun sm => stepMono_foldStep hf2m _ sm)
      (fun sm1 h1 => hstep s1 s2 _ _ sm1 hrel hx h1)
      (fun sm1 sm2 r1 hrel' h2 => ih hrel' h2)
      hok

private theorem foldStep_sameList_lift {α β : Type} {Rel : β → β → Prop}
    {f1 : β → α → StepResult β} {f2 : Nat → β → α → StepResult β}
    (hf2m : ∀ s x, StepMono (fun n => f2 n s x))
    (hstep : ∀ s1 s2 x s1', Rel s1 s2 → f1 s1 x = .ok s1' →
      ∃ n s2', f2 n s2 x = .ok s2' ∧ Rel s1' s2')
    (xs : List α) :
    ∀ {s1 s2 s1'}, Rel s1 s2 → foldStep f1 s1 xs = .ok s1' →
      ∃ n s2', foldStep (f2 n) s2 xs = .ok s2' ∧ Rel s1' s2' :=
  foldStep_lift (R := Eq) hf2m (fun s1 s2 x _ s1' hrel hEq h1 => hEq ▸ hstep s1 s2 x s1' hrel h1)
    (listRel_refl (fun _ => rfl) xs)

private theorem foldStepIdx_lift {α β : Type} {R : α → α → Prop} {Rel : β → β → Prop}
    {f1 : β → Nat → α → StepResult β} {f2 : Nat → β → Nat → α → StepResult β}
    (hf2m : ∀ s i x, StepMono (fun n => f2 n s i x))
    (hstep : ∀ s1 s2 i x1 x2 s1', Rel s1 s2 → R x1 x2 → f1 s1 i x1 = .ok s1' →
      ∃ n s2', f2 n s2 i x2 = .ok s2' ∧ Rel s1' s2')
    {xs1 xs2 : List α} (hxs : ListRel R xs1 xs2) :
    ∀ {idx s1 s2 s1'}, Rel s1 s2 → foldStepIdx f1 idx s1 xs1 = .ok s1' →
      ∃ n s2', foldStepIdx (f2 n) idx s2 xs2 = .ok s2' ∧ Rel s1' s2' := by
  induction hxs with
  | nil =>
    intro idx s1 s2 s1' hrel hok
    simp only [foldStepIdx, StepResult.ok.injEq] at hok; subst hok
    exact ⟨0, s2, rfl, hrel⟩
  | cons hx hrest ih =>
    intro idx s1 s2 s1' hrel hok
    simp only [foldStepIdx] at hok ⊢
    exact bind_lift (hf2m s2 idx _) (fun sm => stepMono_foldStepIdx hf2m _ (idx + 1) sm)
      (fun sm1 h1 => hstep s1 s2 idx _ _ sm1 hrel hx h1)
      (fun sm1 sm2 r1 hrel' h2 => ih hrel' h2)
      hok

private theorem foldStepIdx_sameList_lift {α β : Type} {Rel : β → β → Prop}
    {f1 : β → Nat → α → StepResult β} {f2 : Nat → β → Nat → α → StepResult β}
    (hf2m : ∀ s i x, StepMono (fun n => f2 n s i x))
    (hstep : ∀ s1 s2 i x s1', Rel s1 s2 → f1 s1 i x = .ok s1' →
      ∃ n s2', f2 n s2 i x = .ok s2' ∧ Rel s1' s2')
    (xs : List α) :
    ∀ {idx s1 s2 s1'}, Rel s1 s2 → foldStepIdx f1 idx s1 xs = .ok s1' →
      ∃ n s2', foldStepIdx (f2 n) idx s2 xs = .ok s2' ∧ Rel s1' s2' :=
  foldStepIdx_lift (R := Eq) hf2m (fun s1 s2 i x _ s1' hrel hEq h1 => hEq ▸ hstep s1 s2 i x s1' hrel h1)
    (listRel_refl (fun _ => rfl) xs)

/-! ### 3. Pointwise Subschema Relation on `SchemaObj` & Stepwise Congruence -/

/-- Strip all 17 evaluated subschema-bearing fields of a `SchemaObj`, retaining all identity,
reference, validation, format, content, metadata, and unknown keywords. -/
def _root_.Jsonschema.SchemaObj.stripSubschemas (o : SchemaObj) : SchemaObj :=
  { o with
    allOf := none, anyOf := none, oneOf := none, «not» := none,
    «if» := none, «then» := none, «else» := none,
    dependentSchemas := none, prefixItems := none, items := none, contains := none,
    properties := none, patternProperties := none, additionalProperties := none,
    propertyNames := none, unevaluatedItems := none, unevaluatedProperties := none }

/-- Pointwise relation lifted to `Option α`. -/
inductive OptRel {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none : OptRel R none none
  | some {a b : α} : R a b → OptRel R (some a) (some b)

theorem optRel_refl {α : Type} {R : α → α → Prop} (hr : ∀ a, R a a) : ∀ o, OptRel R o o
  | none => .none
  | some a => .some (hr a)

theorem optRel_symm {α : Type} {R : α → α → Prop} (hs : ∀ {a b}, R a b → R b a) :
    ∀ {o1 o2}, OptRel R o1 o2 → OptRel R o2 o1
  | _, _, .none => .none
  | _, _, .some h => .some (hs h)

theorem OptRel.eq_none {α : Type} {R : α → α → Prop} {o1 o2 : Option α}
    (h : OptRel R o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  subst h1; cases h; rfl

theorem OptRel.eq_some {α : Type} {R : α → α → Prop} {o1 o2 : Option α} {a : α}
    (h : OptRel R o1 o2) (h1 : o1 = Option.some a) : ∃ b, o2 = Option.some b ∧ R a b := by
  subst h1; cases h with | some hr => exact ⟨_, rfl, hr⟩

private theorem stepResult_map_ok_annot {α β : Type} {r : StepResult α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp only [StepResult.map, StepResult.ok.injEq] at h; exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

/-- Relation on key-schema association lists: identical keys and `R`-related subschemas. -/
abbrev AssocRel (R : Schema → Schema → Prop) :
    List (String × Schema) → List (String × Schema) → Prop :=
  ListRel (fun p1 p2 => p1.1 = p2.1 ∧ R p1.2 p2.2)

/-- Two `SchemaObj`s have identical non-subschema fields (including `$id`, `$schema`, `$ref`,
`$dynamicRef`, `$defs`, all validation/metadata/content/format/unknown keywords) and pointwise
`R`-related subschemas across **all 17** subschema-bearing keyword positions. -/
structure ObjSubschemaRel (R : Schema → Schema → Prop) (o1 o2 : SchemaObj) : Prop where
  strip_eq : o1.stripSubschemas = o2.stripSubschemas
  allOf : OptRel (ListRel R) o1.allOf o2.allOf
  anyOf : OptRel (ListRel R) o1.anyOf o2.anyOf
  oneOf : OptRel (ListRel R) o1.oneOf o2.oneOf
  «not» : OptRel R o1.«not» o2.«not»
  «if» : OptRel R o1.«if» o2.«if»
  «then» : OptRel R o1.«then» o2.«then»
  «else» : OptRel R o1.«else» o2.«else»
  dependentSchemas : OptRel (AssocRel R) o1.dependentSchemas o2.dependentSchemas
  prefixItems : OptRel (ListRel R) o1.prefixItems o2.prefixItems
  items : OptRel R o1.items o2.items
  contains : OptRel R o1.contains o2.contains
  properties : OptRel (AssocRel R) o1.properties o2.properties
  patternProperties : OptRel (AssocRel R) o1.patternProperties o2.patternProperties
  additionalProperties : OptRel R o1.additionalProperties o2.additionalProperties
  propertyNames : OptRel R o1.propertyNames o2.propertyNames
  unevaluatedItems : OptRel R o1.unevaluatedItems o2.unevaluatedItems
  unevaluatedProperties : OptRel R o1.unevaluatedProperties o2.unevaluatedProperties

theorem ObjSubschemaRel.symm {R : Schema → Schema → Prop} (hs : ∀ {a b}, R a b → R b a)
    {o1 o2 : SchemaObj} (h : ObjSubschemaRel R o1 o2) : ObjSubschemaRel R o2 o1 := by
  have hlist : ∀ {xs ys}, ListRel R xs ys → ListRel R ys xs := listRel_symm hs
  have hassoc : ∀ {xs ys}, AssocRel R xs ys → AssocRel R ys xs :=
    listRel_symm (fun hab => ⟨hab.1.symm, hs hab.2⟩)
  exact {
    strip_eq := h.strip_eq.symm
    allOf := optRel_symm hlist h.allOf
    anyOf := optRel_symm hlist h.anyOf
    oneOf := optRel_symm hlist h.oneOf
    «not» := optRel_symm hs h.«not»
    «if» := optRel_symm hs h.«if»
    «then» := optRel_symm hs h.«then»
    «else» := optRel_symm hs h.«else»
    dependentSchemas := optRel_symm hassoc h.dependentSchemas
    prefixItems := optRel_symm hlist h.prefixItems
    items := optRel_symm hs h.items
    contains := optRel_symm hs h.contains
    properties := optRel_symm hassoc h.properties
    patternProperties := optRel_symm hassoc h.patternProperties
    additionalProperties := optRel_symm hs h.additionalProperties
    propertyNames := optRel_symm hs h.propertyNames
    unevaluatedItems := optRel_symm hs h.unevaluatedItems
    unevaluatedProperties := optRel_symm hs h.unevaluatedProperties
  }

private theorem strip_id {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.id = o2.id := by
  have := congrArg SchemaObj.id h; exact this
private theorem strip_schemaUri {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.schemaUri = o2.schemaUri := by
  have := congrArg SchemaObj.schemaUri h; exact this
private theorem strip_ref {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.ref = o2.ref := by
  have := congrArg SchemaObj.ref h; exact this
private theorem strip_dynamicRef {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.dynamicRef = o2.dynamicRef := by
  have := congrArg SchemaObj.dynamicRef h; exact this
private theorem strip_minContains {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.minContains = o2.minContains := by
  have := congrArg SchemaObj.minContains h; exact this
private theorem strip_maxContains {o1 o2 : SchemaObj} (h : o1.stripSubschemas = o2.stripSubschemas) :
    o1.maxContains = o2.maxContains := by
  have := congrArg SchemaObj.maxContains h; exact this

private theorem collectValidationErrors_of_strip {o1 o2 : SchemaObj}
    (h : o1.stripSubschemas = o2.stripSubschemas)
    (loc : JsonPointer) (sloc : String) (voc : Vocabularies) (v : Value) :
    collectValidationErrors loc sloc voc o1 v = collectValidationErrors loc sloc voc o2 v := by
  have h1 := congrArg SchemaObj.«type» h
  have h2 := congrArg SchemaObj.«enum» h
  have h3 := congrArg SchemaObj.«const» h
  have h4 := congrArg SchemaObj.multipleOf h
  have h5 := congrArg SchemaObj.maximum h
  have h6 := congrArg SchemaObj.exclusiveMaximum h
  have h7 := congrArg SchemaObj.minimum h
  have h8 := congrArg SchemaObj.exclusiveMinimum h
  have h9 := congrArg SchemaObj.maxLength h
  have h10 := congrArg SchemaObj.minLength h
  have h11 := congrArg SchemaObj.pattern h
  have h12 := congrArg SchemaObj.maxItems h
  have h13 := congrArg SchemaObj.minItems h
  have h14 := congrArg SchemaObj.uniqueItems h
  have h15 := congrArg SchemaObj.maxProperties h
  have h16 := congrArg SchemaObj.minProperties h
  have h17 := congrArg SchemaObj.required h
  have h18 := congrArg SchemaObj.dependentRequired h
  dsimp only [SchemaObj.stripSubschemas] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  unfold collectValidationErrors
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem collectDirectAnnotations_of_strip {o1 o2 : SchemaObj}
    (h : o1.stripSubschemas = o2.stripSubschemas) (ctx : EvalCtx) (v : Value) :
    collectDirectAnnotations ctx o1 v = collectDirectAnnotations ctx o2 v := by
  have h1 := congrArg SchemaObj.title h
  have h2 := congrArg SchemaObj.description h
  have h3 := congrArg SchemaObj.default h
  have h4 := congrArg SchemaObj.deprecated h
  have h5 := congrArg SchemaObj.readOnly h
  have h6 := congrArg SchemaObj.writeOnly h
  have h7 := congrArg SchemaObj.examples h
  have h8 := congrArg SchemaObj.format h
  have h9 := congrArg SchemaObj.contentEncoding h
  have h10 := congrArg SchemaObj.contentMediaType h
  have h11 := congrArg SchemaObj.contentSchema h
  have h12 := congrArg SchemaObj.unknown h
  dsimp only [SchemaObj.stripSubschemas] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  unfold collectDirectAnnotations
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem assocRel_any_fst {R : Schema → Schema → Prop} {p : String → Bool}
    {xs ys : List (String × Schema)} (h : AssocRel R xs ys) :
    xs.any (fun (k, _) => p k) = ys.any (fun (k, _) => p k) := by
  induction h with
  | nil => rfl
  | cons hhead _ ih =>
    rcases hhead with ⟨hk, _⟩
    simp only [List.any_cons, hk, ih]

private theorem stepMono_evalFuel (reg : Registry) (c : EvalCtx) (s : Schema) (v : Value) :
    StepMono (fun n => evalFuel reg n c s v) := by
  intro m n a hle hok
  dsimp only at hok ⊢
  have href := evalFuel_mono reg hle c s v
  rw [hok] at href
  exact href

private theorem stepMono_evalObjBody_step (reg : Registry)
    (step : Registry → EvalOracle → EvalCtx → SchemaObj → Value → ObjAcc → StepResult ObjAcc)
    (hstepMono : ∀ (r1 r2 : EvalOracle), OracleRefines r1 r2 →
      ∀ c o v a, StepRefines (step reg r1 c o v a) (step reg r2 c o v a))
    (c : EvalCtx) (o : SchemaObj) (v : Value) (a : ObjAcc) :
    StepMono (fun n => step reg (evalFuel reg n) c o v a) := by
  intro m n a' hle hok
  dsimp only at hok ⊢
  have href := hstepMono (evalFuel reg m) (evalFuel reg n)
    (fun c' s' v' => evalFuel_mono reg hle c' s' v') c o v a
  rw [hok] at href
  exact href

/-- One-direction lift of `evalObjBody` under `ObjSubschemaRel` at a fixed `ctx`:
if `evalObjBody reg (evalFuel reg n1) ctx o1 v = .ok a1`, then there exists fuel `n2`
and `a2` with `evalObjBody reg (evalFuel reg n2) ctx o2 v = .ok a2` and `ObjAccEquiv a1 a2`. -/
private theorem evalObjBody_lift (reg : Registry) (ctx : EvalCtx)
    {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel (SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope) o1 o2)
    (v : Value) {n1 : Nat} {acc1 : ObjAcc}
    (hok : evalObjBody reg (evalFuel reg n1) ctx o1 v = .ok acc1) :
    ∃ n2 acc2, evalObjBody reg (evalFuel reg n2) ctx o2 v = .ok acc2 ∧ ObjAccEquiv acc1 acc2 := by
  -- Helper: lift any single subschema evaluation from (s1, n1) to (s2, ∃ n2)
  have hsubLift : ∀ (kws : List String) (loc : JsonPointer) {s1 s2 : Schema}
      (hs : SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope s1 s2)
      (w : Value) {r1 : EvalOutcome},
      evalFuel reg n1 ((ctx.enterSubschema reg kws s1).withInstanceLoc loc) s1 w = .ok r1 →
      ∃ n2 r2, evalFuel reg n2 ((ctx.enterSubschema reg kws s2).withInstanceLoc loc) s2 w = .ok r2 ∧
        OutcomeEquiv r1 r2 := by
    intro kws loc s1 s2 hs w r1 hr1
    obtain ⟨r2, ⟨n2, hn2⟩, heq⟩ := (hs.outcomesAgree_enter kws loc w).1 r1 ⟨n1, hr1⟩
    exact ⟨n2, r2, hn2, heq⟩
  have hsubSameLift : ∀ (kws : List String) {s1 s2 : Schema}
      (hs : SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope s1 s2)
      (w : Value) {r1 : EvalOutcome},
      evalFuel reg n1 (ctx.enterSubschema reg kws s1) s1 w = .ok r1 →
      ∃ n2 r2, evalFuel reg n2 (ctx.enterSubschema reg kws s2) s2 w = .ok r2 ∧
        OutcomeEquiv r1 r2 := by
    intro kws s1 s2 hs w r1 hr1
    obtain ⟨r2, ⟨n2, hn2⟩, heq⟩ := (hs.outcomesAgree_enter_sameLoc kws w).1 r1 ⟨n1, hr1⟩
    exact ⟨n2, r2, hn2, heq⟩
  -- Monotonicity of each eval*Step on o2
  have hm_ref : ∀ a, StepMono (fun n => evalRefStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalRefStep (fun _ _ hr c o v a => evalRefStep_mono reg hr c o v a) ctx o2 v a
  have hm_dref : ∀ a, StepMono (fun n => evalDynamicRefStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalDynamicRefStep (fun _ _ hr c o v a => evalDynamicRefStep_mono reg hr c o v a) ctx o2 v a
  have hm_all : ∀ a, StepMono (fun n => evalAllOfStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalAllOfStep (fun _ _ hr c o v a => evalAllOfStep_mono reg hr c o v a) ctx o2 v a
  have hm_any : ∀ a, StepMono (fun n => evalAnyOfStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalAnyOfStep (fun _ _ hr c o v a => evalAnyOfStep_mono reg hr c o v a) ctx o2 v a
  have hm_one : ∀ a, StepMono (fun n => evalOneOfStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalOneOfStep (fun _ _ hr c o v a => evalOneOfStep_mono reg hr c o v a) ctx o2 v a
  have hm_not : ∀ a, StepMono (fun n => evalNotStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalNotStep (fun _ _ hr c o v a => evalNotStep_mono reg hr c o v a) ctx o2 v a
  have hm_ite : ∀ a, StepMono (fun n => evalIfThenElseStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalIfThenElseStep (fun _ _ hr c o v a => evalIfThenElseStep_mono reg hr c o v a) ctx o2 v a
  have hm_dep : ∀ a, StepMono (fun n => evalDependentSchemasStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalDependentSchemasStep (fun _ _ hr c o v a => evalDependentSchemasStep_mono reg hr c o v a) ctx o2 v a
  have hm_pre : ∀ a, StepMono (fun n => evalPrefixItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalPrefixItemsStep (fun _ _ hr c o v a => evalPrefixItemsStep_mono reg hr c o v a) ctx o2 v a
  have hm_it : ∀ a, StepMono (fun n => evalItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalItemsStep (fun _ _ hr c o v a => evalItemsStep_mono reg hr c o v a) ctx o2 v a
  have hm_cont : ∀ a, StepMono (fun n => evalContainsStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalContainsStep (fun _ _ hr c o v a => evalContainsStep_mono reg hr c o v a) ctx o2 v a
  have hm_prop : ∀ a, StepMono (fun n => evalPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalPropertiesStep (fun _ _ hr c o v a => evalPropertiesStep_mono reg hr c o v a) ctx o2 v a
  have hm_pat : ∀ a, StepMono (fun n => evalPatternPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalPatternPropertiesStep (fun _ _ hr c o v a => evalPatternPropertiesStep_mono reg hr c o v a) ctx o2 v a
  have hm_add : ∀ a, StepMono (fun n => evalAdditionalPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalAdditionalPropertiesStep (fun _ _ hr c o v a => evalAdditionalPropertiesStep_mono reg hr c o v a) ctx o2 v a
  have hm_pn : ∀ a, StepMono (fun n => evalPropertyNamesStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalPropertyNamesStep (fun _ _ hr c o v a => evalPropertyNamesStep_mono reg hr c o v a) ctx o2 v a
  have hm_ui : ∀ a, StepMono (fun n => evalUnevaluatedItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalUnevaluatedItemsStep (fun _ _ hr c o v a => evalUnevaluatedItemsStep_mono reg hr c o v a) ctx o2 v a
  have hm_up : ∀ a, StepMono (fun n => evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    fun a => stepMono_evalObjBody_step reg evalUnevaluatedPropertiesStep (fun _ _ hr c o v a => evalUnevaluatedPropertiesStep_mono reg hr c o v a) ctx o2 v a
  -- Step-by-step lift lemmas preserving ObjAccEquiv
  -- 1. $ref
  have h1 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalRefStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalRefStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalRefStep at hstep ⊢; rw [← strip_ref hrel.strip_eq]
    by_cases hc : (!ctx.spec.vocabularies.core) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases hr : o1.ref with
      | none => rw [hr] at hstep; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some refStr =>
        rw [hr] at hstep; dsimp only at hstep ⊢
        cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
        | none => rw [hres] at hstep; cases hstep
        | some target =>
          rw [hres] at hstep; dsimp only at hstep ⊢
          exact map_lift (Ra := fun r1 r2 => r1 = r2)
            (fun r1 hr1 => ⟨n1, r1, hr1, rfl⟩)
            (fun r1 r2 heq => by subst heq; exact objAccEquiv_mergeOutcome ha rfl (Annotation.AnnotsEvalEquiv.refl _))
            hstep
  -- 2. $dynamicRef
  have h2 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalDynamicRefStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalDynamicRefStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalDynamicRefStep at hstep ⊢; rw [← strip_dynamicRef hrel.strip_eq]
    by_cases hc : (!ctx.spec.vocabularies.core) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases hr : o1.dynamicRef with
      | none => rw [hr] at hstep; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some refStr =>
        rw [hr] at hstep; dsimp only at hstep ⊢
        cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect refStr with
        | none => rw [hres] at hstep; cases hstep
        | some target =>
          rw [hres] at hstep; dsimp only at hstep ⊢
          exact map_lift (Ra := fun r1 r2 => r1 = r2)
            (fun r1 hr1 => ⟨n1, r1, hr1, rfl⟩)
            (fun r1 r2 heq => by subst heq; exact objAccEquiv_mergeOutcome ha rfl (Annotation.AnnotsEvalEquiv.refl _))
            hstep
  -- 3. allOf
  have h3 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalAllOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalAllOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalAllOfStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.allOf with
      | none => rw [ho1] at hstep; rw [hrel.allOf.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some xs1 =>
        obtain ⟨xs2, ho2, hxs⟩ := hrel.allOf.eq_some ho1
        rw [ho1] at hstep; rw [ho2]; dsimp only at hstep ⊢
        refine map_lift (Ra := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1) ?_ ?_ hstep
        · intro st1 hfold
          refine foldStepIdx_lift
            (Rel := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
            ?_ ?_ hxs ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
          · intro s i sub; rcases s with ⟨ok, an, er⟩; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
          · intro s1 s2 i sub1 sub2 s1' hst hsub h1
            rcases s1 with ⟨ok1, an1, er1⟩; rcases s2 with ⟨ok2, an2, er2⟩
            refine map_lift (Ra := OutcomeEquiv)
              (Rb := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
              (fun r1 hr1 => hsubSameLift ["allOf", toString i] hsub v hr1) ?_ h1
            intro r1 r2 hr
            dsimp only at hst ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, hst.2⟩
            · exact ⟨hst.1, Annotation.AnnotsEvalEquiv.append hst.2 hr.2⟩
        · intro p1 p2 hp
          rcases p1 with ⟨ok1, an1, er1⟩; rcases p2 with ⟨ok2, an2, er2⟩
          dsimp only at hp ⊢; rw [hp.1]
          cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact objAccEquiv_addError ha _ _
          · exact objAccEquiv_addAnnots ha hp.2
  -- 4. anyOf
  have h4 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalAnyOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalAnyOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalAnyOfStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.anyOf with
      | none => rw [ho1] at hstep; rw [hrel.anyOf.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some xs1 =>
        obtain ⟨xs2, ho2, hxs⟩ := hrel.anyOf.eq_some ho1
        rw [ho1] at hstep; rw [ho2]; dsimp only at hstep ⊢
        refine map_lift (Ra := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1) ?_ ?_ hstep
        · intro st1 hfold
          refine foldStepIdx_lift
            (Rel := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
            ?_ ?_ hxs ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
          · intro s i sub; rcases s with ⟨ok, an, er⟩; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
          · intro s1 s2 i sub1 sub2 s1' hst hsub h1
            rcases s1 with ⟨ok1, an1, er1⟩; rcases s2 with ⟨ok2, an2, er2⟩
            refine map_lift (Ra := OutcomeEquiv)
              (Rb := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
              (fun r1 hr1 => hsubSameLift ["anyOf", toString i] hsub v hr1) ?_ h1
            intro r1 r2 hr
            dsimp only at hst ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hst.1, hst.2⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.append hst.2 hr.2⟩
        · intro p1 p2 hp
          rcases p1 with ⟨ok1, an1, er1⟩; rcases p2 with ⟨ok2, an2, er2⟩
          dsimp only at hp ⊢; rw [hp.1]
          cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact objAccEquiv_addError ha _ _
          · exact objAccEquiv_addAnnots ha hp.2
  -- 5. oneOf
  have h5 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalOneOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalOneOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalOneOfStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.oneOf with
      | none => rw [ho1] at hstep; rw [hrel.oneOf.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some xs1 =>
        obtain ⟨xs2, ho2, hxs⟩ := hrel.oneOf.eq_some ho1
        rw [ho1] at hstep; rw [ho2]; dsimp only at hstep ⊢
        refine map_lift (Ra := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1) ?_ ?_ hstep
        · intro st1 hfold
          refine foldStepIdx_lift
            (Rel := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
            ?_ ?_ hxs ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
          · intro s i sub; rcases s with ⟨cnt, an, er⟩; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
          · intro s1 s2 i sub1 sub2 s1' hst hsub h1
            rcases s1 with ⟨cnt1, an1, er1⟩; rcases s2 with ⟨cnt2, an2, er2⟩
            refine map_lift (Ra := OutcomeEquiv)
              (Rb := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
              (fun r1 hr1 => hsubSameLift ["oneOf", toString i] hsub v hr1) ?_ h1
            intro r1 r2 hr
            dsimp only at hst ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hst.1, hst.2⟩
            · exact ⟨by rw [hst.1], Annotation.AnnotsEvalEquiv.append hst.2 hr.2⟩
        · intro p1 p2 hp
          rcases p1 with ⟨cnt1, an1, er1⟩; rcases p2 with ⟨cnt2, an2, er2⟩
          dsimp only at hp ⊢; rw [hp.1]
          by_cases h1c : (cnt2 == 1) = true
          · simp only [h1c, ↓reduceIte]; exact objAccEquiv_addAnnots ha hp.2
          · simp only [h1c]; exact objAccEquiv_addError ha _ _
  -- 6. not
  have h6 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalNotStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalNotStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalNotStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.«not» with
      | none => rw [ho1] at hstep; rw [hrel.«not».eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some ns1 =>
        obtain ⟨ns2, ho2, hns⟩ := hrel.«not».eq_some ho1
        rw [ho1] at hstep; rw [ho2]; dsimp only at hstep ⊢
        refine map_lift (Ra := OutcomeEquiv)
          (fun r1 hr1 => hsubSameLift ["not"] hns v hr1) ?_ hstep
        intro r1 r2 hr
        rw [hr.1]; cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact ha
        · exact objAccEquiv_addError ha _ _
  -- 7. if / then / else
  have h7 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalIfThenElseStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalIfThenElseStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalIfThenElseStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.«if» with
      | none => rw [ho1] at hstep; rw [hrel.«if».eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some if1 =>
        obtain ⟨if2, ho2, hif⟩ := hrel.«if».eq_some ho1
        rw [ho1] at hstep; rw [ho2]; dsimp only at hstep ⊢
        refine bind_lift (Ra := OutcomeEquiv)
          (stepMono_evalFuel reg _ _ _)
          (fun ifRes => by
            cases ifRes.valid with
            | true =>
              cases o2.«then» with
              | none => exact stepMono_const _
              | some thenS => exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            | false =>
              cases o2.«else» with
              | none => exact stepMono_const _
              | some elseS => exact stepMono_map _ (stepMono_evalFuel reg _ _ _))
          (fun r1 hr1 => hsubSameLift ["if"] hif v hr1)
          (fun r1 r2 b1' hr hbr => by
            cases hr2v : r2.valid with
            | true =>
              have hr1v : r1.valid = true := hr.1.trans hr2v
              simp only [hr1v, ↓reduceIte] at hbr
              simp only [↓reduceIte]
              have ha' := objAccEquiv_addAnnots ha hr.2
              cases hth1 : o1.«then» with
              | none => rw [hth1] at hbr; rw [hrel.«then».eq_none hth1]; dsimp only at hbr ⊢; cases hbr; exact ⟨0, _, rfl, ha'⟩
              | some th1 =>
                obtain ⟨th2, hth2, hth⟩ := hrel.«then».eq_some hth1
                rw [hth1] at hbr; rw [hth2]; dsimp only at hbr ⊢
                exact map_lift (Ra := OutcomeEquiv) (Rb := ObjAccEquiv)
                  (fun t1 ht1 => hsubSameLift ["then"] hth v ht1)
                  (fun t1 t2 ht => objAccEquiv_mergeOutcome ha' ht.1 ht.2)
                  hbr
            | false =>
              have hr1v : r1.valid = false := hr.1.trans hr2v
              simp only [hr1v, Bool.false_eq_true, ↓reduceIte] at hbr
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hel1 : o1.«else» with
              | none => rw [hel1] at hbr; rw [hrel.«else».eq_none hel1]; dsimp only at hbr ⊢; cases hbr; exact ⟨0, _, rfl, ha⟩
              | some el1 =>
                obtain ⟨el2, hel2, hel⟩ := hrel.«else».eq_some hel1
                rw [hel1] at hbr; rw [hel2]; dsimp only at hbr ⊢
                exact map_lift (Ra := OutcomeEquiv) (Rb := ObjAccEquiv)
                  (fun e1 he1 => hsubSameLift ["else"] hel v he1)
                  (fun e1 e2 he => objAccEquiv_mergeOutcome ha he.1 he.2)
                  hbr)
          hstep
  -- 8. dependentSchemas
  have h8 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalDependentSchemasStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalDependentSchemasStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalDependentSchemasStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.dependentSchemas with
      | none => rw [ho1] at hstep; rw [hrel.dependentSchemas.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some ds1 =>
        obtain ⟨ds2, ho2, hds⟩ := hrel.dependentSchemas.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift (Ra := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1) ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
              ?_ ?_ hds ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s p; rcases s with ⟨ok, an, er⟩; rcases p with ⟨prop, sub⟩
              by_cases hlu : (Value.lookupField fs prop).isSome = true
              · simp only [hlu, ↓reduceIte]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
              · simp only [hlu]; exact stepMono_const _
            · intro s1 s2 p1 p2 s1' hst hp h1
              rcases s1 with ⟨ok1, an1, er1⟩; rcases s2 with ⟨ok2, an2, er2⟩
              rcases p1 with ⟨k1, sub1⟩; rcases p2 with ⟨k2, sub2⟩
              rcases hp with ⟨hk, hsub⟩; dsimp only at hk hsub h1 ⊢; subst hk
              by_cases hlu : (Value.lookupField fs k1).isSome = true
              · simp only [hlu, ↓reduceIte] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
                  (fun r1 hr1 => hsubSameLift ["dependentSchemas", k1] hsub (.obj fs) hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, hst.2⟩
                · exact ⟨hst.1, Annotation.AnnotsEvalEquiv.append hst.2 hr.2⟩
              · simp only [hlu] at h1 ⊢
                cases h1; exact ⟨0, _, rfl, hst⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, an1, er1⟩; rcases p2 with ⟨ok2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact objAccEquiv_addAnnots ha hp.2
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 9. prefixItems
  have h9 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalPrefixItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalPrefixItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalPrefixItemsStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.prefixItems with
      | none => rw [ho1] at hstep; rw [hrel.prefixItems.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some ps1 =>
        obtain ⟨ps2, ho2, hps⟩ := hrel.prefixItems.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | arr xs =>
          dsimp only at hstep ⊢
          have hlen := listRel_length hps
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStepIdx_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ hps ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s i sub; rcases s with ⟨ok, mi, an, er⟩
              cases xs[i]? with
              | none => exact stepMono_const _
              | some item => exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 i sub1 sub2 s1' hst hsub h1
              rcases s1 with ⟨ok1, mi1, an1, er1⟩; rcases s2 with ⟨ok2, mi2, an2, er2⟩
              cases hxi : xs[i]? with
              | none =>
                simp only [hxi, StepResult.ok.injEq] at h1 ⊢; rw [← h1]; exact ⟨0, _, rfl, hst⟩
              | some item =>
                simp only [hxi] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["prefixItems", toString i] (ctx.instanceLocation.pushIndex i) hsub item hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, trivial, hst.2.2⟩
                · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, mi1, an1, er1⟩; rcases p2 with ⟨ok2, mi2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1, hlen]
            cases ok2 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
            | true =>
              simp only [↓reduceIte]
              have ha1 := objAccEquiv_addAnnots ha hp.2.2
              cases mi2 with
              | none => exact ha1
              | some maxIdx => exact objAccEquiv_addAnnots ha1 (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 10. items
  have h10 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalItemsStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.items with
      | none => rw [ho1] at hstep; rw [hrel.items.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some it1 =>
        obtain ⟨it2, ho2, hit⟩ := hrel.items.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | arr xs =>
          dsimp only at hstep ⊢
          cases hp1 : o1.prefixItems with
          | none =>
            have hp2 := hrel.prefixItems.eq_none hp1
            rw [hp1] at hstep; rw [hp2]; dsimp only at hstep ⊢
            refine map_lift
              (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ hstep
            · intro st1 hfold
              refine foldStepIdx_sameList_lift
                (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                ?_ ?_ xs ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
              · intro s i item; rcases s with ⟨ok, app, an, er⟩
                simp only [Nat.not_lt_zero, ↓reduceIte]
                exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
              · intro s1 s2 i item s1' hst h1
                rcases s1 with ⟨ok1, app1, an1, er1⟩; rcases s2 with ⟨ok2, app2, an2, er2⟩
                simp only [Nat.not_lt_zero, ↓reduceIte] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["items"] (ctx.instanceLocation.pushIndex i) hit item hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, trivial, hst.2.2⟩
                · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
            · intro p1 p2 hp
              rcases p1 with ⟨ok1, app1, an1, er1⟩; rcases p2 with ⟨ok2, app2, an2, er2⟩
              dsimp only at hp ⊢; rw [hp.1, hp.2.1]
              cases ok2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
              | true =>
                simp only [↓reduceIte]
                have ha1 := objAccEquiv_addAnnots ha hp.2.2
                cases app2 <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ha1
                · exact objAccEquiv_addAnnots ha1 (Annotation.AnnotsEvalEquiv.refl _)
          | some ps1 =>
            obtain ⟨ps2, hp2, hps⟩ := hrel.prefixItems.eq_some hp1
            have hlen : ps1.length = ps2.length := listRel_length hps
            rw [hp1] at hstep; rw [hp2]; dsimp only at hstep ⊢
            refine map_lift
              (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ hstep
            · intro st1 hfold
              refine foldStepIdx_sameList_lift
                (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                ?_ ?_ xs ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
              · intro s i item; rcases s with ⟨ok, app, an, er⟩
                by_cases hlt : i < ps2.length
                · simp only [hlt, ↓reduceIte]; exact stepMono_const _
                · simp only [hlt, ↓reduceIte]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
              · intro s1 s2 i item s1' hst h1
                rcases s1 with ⟨ok1, app1, an1, er1⟩; rcases s2 with ⟨ok2, app2, an2, er2⟩
                by_cases hlt : i < ps2.length
                · have hlt1 : i < ps1.length := hlen ▸ hlt
                  simp only [hlt1, ↓reduceIte, StepResult.ok.injEq] at h1
                  simp only [hlt, ↓reduceIte]; rw [← h1]; exact ⟨0, _, rfl, hst⟩
                · have hlt1 : ¬ i < ps1.length := hlen ▸ hlt
                  simp only [hlt1, ↓reduceIte] at h1
                  simp only [hlt, ↓reduceIte]
                  refine map_lift (Ra := OutcomeEquiv)
                    (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                    (fun r1 hr1 => hsubLift ["items"] (ctx.instanceLocation.pushIndex i) hit item hr1) ?_ h1
                  intro r1 r2 hr
                  dsimp only at hst ⊢; rw [hr.1]
                  cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · exact ⟨trivial, trivial, hst.2.2⟩
                  · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
            · intro p1 p2 hp
              rcases p1 with ⟨ok1, app1, an1, er1⟩; rcases p2 with ⟨ok2, app2, an2, er2⟩
              dsimp only at hp ⊢; rw [hp.1, hp.2.1]
              cases ok2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
              | true =>
                simp only [↓reduceIte]
                have ha1 := objAccEquiv_addAnnots ha hp.2.2
                cases app2 <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ha1
                · exact objAccEquiv_addAnnots ha1 (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 11. contains
  have h11 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalContainsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalContainsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalContainsStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.contains with
      | none => rw [ho1] at hstep; rw [hrel.contains.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some ct1 =>
        obtain ⟨ct2, ho2, hct⟩ := hrel.contains.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | arr xs =>
          dsimp only at hstep ⊢
          rw [strip_minContains hrel.strip_eq, strip_maxContains hrel.strip_eq] at hstep
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2 p2.2) ?_ ?_ hstep
          · intro st1 hfold
            refine foldStepIdx_sameList_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2 p2.2)
              ?_ ?_ xs ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s i item; rcases s with ⟨ids, an⟩; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 i item s1' hst h1
              rcases s1 with ⟨id1, an1⟩; rcases s2 with ⟨id2, an2⟩
              refine map_lift (Ra := OutcomeEquiv)
                (Rb := fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2 p2.2)
                (fun r1 hr1 => hsubLift ["contains"] (ctx.instanceLocation.pushIndex i) hct item hr1) ?_ h1
              intro r1 r2 hr
              dsimp only at hst ⊢; rw [hr.1]
              cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hst
              · exact ⟨by rw [hst.1], Annotation.AnnotsEvalEquiv.append hst.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨id1, an1⟩; rcases p2 with ⟨id2, an2⟩
            dsimp only at hp ⊢; rw [hp.1]
            cases ctx.spec.vocabularies.validation with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hcond : (decide (id2.length ≥ 1) && true) = true
              · simp only [hcond, ↓reduceIte]
                exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2) (Annotation.AnnotsEvalEquiv.refl _)
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact objAccEquiv_addError ha _ _
            | true =>
              simp only [↓reduceIte]
              cases o2.maxContains with
              | none =>
                by_cases hcond : (decide (id2.length ≥ o2.minContains.getD 1) && true) = true
                · simp only [hcond, ↓reduceIte]
                  exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2) (Annotation.AnnotsEvalEquiv.refl _)
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  exact objAccEquiv_addError ha _ _
              | some maxC =>
                by_cases hcond : (decide (id2.length ≥ o2.minContains.getD 1) && decide (id2.length ≤ maxC)) = true
                · simp only [hcond, ↓reduceIte]
                  exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2) (Annotation.AnnotsEvalEquiv.refl _)
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  exact objAccEquiv_addError ha _ _
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 12. properties
  have h12 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalPropertiesStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.properties with
      | none => rw [ho1] at hstep; rw [hrel.properties.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some pr1 =>
        obtain ⟨pr2, ho2, hpr⟩ := hrel.properties.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ hpr ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s p; rcases s with ⟨ok, ks, an, er⟩; rcases p with ⟨k, sub⟩
              cases Value.lookupField fs k with
              | none => exact stepMono_const _
              | some val => exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 p1 p2 s1' hst hp h1
              rcases s1 with ⟨ok1, ks1, an1, er1⟩; rcases s2 with ⟨ok2, ks2, an2, er2⟩
              rcases p1 with ⟨k1, sub1⟩; rcases p2 with ⟨k2, sub2⟩
              rcases hp with ⟨hk, hsub⟩; dsimp only at hk hsub h1 ⊢; subst hk
              cases hlu : Value.lookupField fs k1 with
              | none => simp only [hlu, StepResult.ok.injEq] at h1 ⊢; rw [← h1]; exact ⟨0, _, rfl, hst⟩
              | some val =>
                simp only [hlu] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["properties", k1] (ctx.instanceLocation.push k1) hsub val hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, by rw [hst.2.1], hst.2.2⟩
                · exact ⟨hst.1, by rw [hst.2.1], Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, ks1, an1, er1⟩; rcases p2 with ⟨ok2, ks2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2.2) (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 13. patternProperties
  have h13 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalPatternPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalPatternPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalPatternPropertiesStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.patternProperties with
      | none => rw [ho1] at hstep; rw [hrel.patternProperties.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some pp1 =>
        obtain ⟨pp2, ho2, hpp⟩ := hrel.patternProperties.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ hpp ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro state p; rcases p with ⟨pat, sub⟩
              refine stepMono_foldStep
                (f := fun n s kv =>
                  if Regex.test pat kv.1 then
                    (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
                      (ctx.instanceLocation.push kv.1)) sub kv.2).map fun res =>
                      if res.valid then
                        (s.1, if s.2.1.contains kv.1 then s.2.1 else s.2.1 ++ [kv.1],
                         s.2.2.1 ++ res.annotations, s.2.2.2)
                      else
                        (false, if s.2.1.contains kv.1 then s.2.1 else s.2.1 ++ [kv.1],
                         s.2.2.1, s.2.2.2 ++ res.errors)
                  else .ok (s.1, s.2.1, s.2.2.1, s.2.2.2)) ?_ fs state
              intro st kv; rcases st with ⟨ok, ks, an, er⟩; rcases kv with ⟨k, val⟩
              by_cases hm : Regex.test pat k = true
              · simp only [hm, ↓reduceIte]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
              · simp only [hm]; exact stepMono_const _
            · intro st1 st2 p1 p2 st1' hst hp hinner
              rcases p1 with ⟨pat1, sub1⟩; rcases p2 with ⟨pat2, sub2⟩
              rcases hp with ⟨hpat, hsub⟩; dsimp only at hpat hsub hinner ⊢; subst hpat
              refine foldStep_sameList_lift
                (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                ?_ ?_ fs hst hinner
              · intro s kv; rcases s with ⟨ok, ks, an, er⟩; rcases kv with ⟨k, val⟩
                by_cases hm : Regex.test pat1 k = true
                · simp only [hm, ↓reduceIte]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
                · simp only [hm]; exact stepMono_const _
              · intro s1 s2 kv s1' hst' h1
                rcases s1 with ⟨ok1, ks1, an1, er1⟩; rcases s2 with ⟨ok2, ks2, an2, er2⟩
                rcases kv with ⟨k, val⟩
                by_cases hm : Regex.test pat1 k = true
                · simp only [hm, ↓reduceIte] at h1 ⊢
                  refine map_lift (Ra := OutcomeEquiv)
                    (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                    (fun r1 hr1 => hsubLift ["patternProperties", pat1] (ctx.instanceLocation.push k) hsub val hr1) ?_ h1
                  intro r1 r2 hr
                  dsimp only at hst' ⊢; rw [hr.1, hst'.2.1]
                  cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · exact ⟨trivial, trivial, hst'.2.2⟩
                  · exact ⟨hst'.1, trivial, Annotation.AnnotsEvalEquiv.append hst'.2.2 hr.2⟩
                · simp only [hm] at h1 ⊢
                  cases h1; exact ⟨0, _, rfl, hst'⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, ks1, an1, er1⟩; rcases p2 with ⟨ok2, ks2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2.2) (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 14. additionalProperties
  have h14 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalAdditionalPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalAdditionalPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalAdditionalPropertiesStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      have hcov : ∀ k : String,
          ((o1.properties.getD []).any (fun (pk, _) => pk == k) ||
           (o1.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) =
          ((o2.properties.getD []).any (fun (pk, _) => pk == k) ||
           (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) := by
        intro k
        have hp : (o1.properties.getD []).any (fun (pk, _) => pk == k) =
                  (o2.properties.getD []).any (fun (pk, _) => pk == k) := by
          cases hp1 : o1.properties with
          | none => rw [hrel.properties.eq_none hp1]
          | some pr1 =>
            obtain ⟨pr2, hp2, h⟩ := hrel.properties.eq_some hp1
            rw [hp2]; exact assocRel_any_fst (p := fun pk => pk == k) h
        have hpp : (o1.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) =
                   (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) := by
          cases hp1 : o1.patternProperties with
          | none => rw [hrel.patternProperties.eq_none hp1]
          | some pp1 =>
            obtain ⟨pp2, hp2, h⟩ := hrel.patternProperties.eq_some hp1
            rw [hp2]; exact assocRel_any_fst (p := fun pat => Regex.test pat k) h
        rw [hp, hpp]
      cases ho1 : o1.additionalProperties with
      | none => rw [ho1] at hstep; rw [hrel.additionalProperties.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some add1 =>
        obtain ⟨add2, ho2, hadd⟩ := hrel.additionalProperties.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_sameList_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ fs ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s kv; rcases s with ⟨ok, ks, an, er⟩; rcases kv with ⟨k, val⟩
              by_cases hcv : ((o2.properties.getD []).any (fun (pk, _) => pk == k) ||
                  (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) = true
              · simp only [hcv, ↓reduceIte]; exact stepMono_const _
              · simp only [hcv]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 kv s1' hst h1
              rcases s1 with ⟨ok1, ks1, an1, er1⟩; rcases s2 with ⟨ok2, ks2, an2, er2⟩
              rcases kv with ⟨k, val⟩
              rw [hcov k] at h1
              by_cases hcv : ((o2.properties.getD []).any (fun (pk, _) => pk == k) ||
                  (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) = true
              · simp only [hcv, ↓reduceIte, StepResult.ok.injEq] at h1 ⊢; rw [← h1]; exact ⟨0, _, rfl, hst⟩
              · simp only [hcv] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["additionalProperties"] (ctx.instanceLocation.push k) hadd val hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1, hst.2.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, trivial, hst.2.2⟩
                · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, ks1, an1, er1⟩; rcases p2 with ⟨ok2, ks2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2.2) (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 15. propertyNames
  have h15 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalPropertyNamesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalPropertyNamesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalPropertyNamesStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.propertyNames with
      | none => rw [ho1] at hstep; rw [hrel.propertyNames.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some pn1 =>
        obtain ⟨pn2, ho2, hpn⟩ := hrel.propertyNames.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift (Ra := fun p1 p2 => p1.1 = p2.1) ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_sameList_lift (Rel := fun p1 p2 => p1.1 = p2.1)
              ?_ ?_ fs rfl hfold
            · intro s kv; rcases s with ⟨ok, er⟩; rcases kv with ⟨k, val⟩; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 kv s1' hst h1
              rcases s1 with ⟨ok1, er1⟩; rcases s2 with ⟨ok2, er2⟩
              rcases kv with ⟨k, _⟩
              refine map_lift (Ra := OutcomeEquiv)
                (Rb := fun p1 p2 => p1.1 = p2.1)
                (fun r1 hr1 => hsubSameLift ["propertyNames"] hpn (.str k) hr1) ?_ h1
              intro r1 r2 hr
              dsimp only at hst ⊢; rw [hr.1]
              cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
              exact hst
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, er1⟩; rcases p2 with ⟨ok2, er2⟩
            dsimp only at hp ⊢; rw [hp]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact ha
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 16. unevaluatedItems (uses ObjAccEquiv prior annotations!)
  have h16 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalUnevaluatedItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalUnevaluatedItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalUnevaluatedItemsStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.unevaluated) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.unevaluatedItems with
      | none => rw [ho1] at hstep; rw [hrel.unevaluatedItems.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some ui1 =>
        obtain ⟨ui2, ho2, hui⟩ := hrel.unevaluatedItems.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | arr xs =>
          dsimp only at hstep ⊢
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStepIdx_sameList_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ xs ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s i item; rcases s with ⟨ok, app, an, er⟩
              by_cases hev : Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation i = true
              · simp only [hev, ↓reduceIte]; exact stepMono_const _
              · simp only [hev]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 i item s1' hst h1
              rcases s1 with ⟨ok1, app1, an1, er1⟩; rcases s2 with ⟨ok2, app2, an2, er2⟩
              rw [ha.2.1 ctx.instanceLocation i] at h1
              by_cases hev : Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation i = true
              · simp only [hev, ↓reduceIte, StepResult.ok.injEq] at h1 ⊢; rw [← h1]; exact ⟨0, _, rfl, hst⟩
              · simp only [hev] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["unevaluatedItems"] (ctx.instanceLocation.pushIndex i) hui item hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, trivial, hst.2.2⟩
                · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, app1, an1, er1⟩; rcases p2 with ⟨ok2, app2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1]
            cases ok2 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
            | true =>
              simp only [↓reduceIte]
              have ha1 := objAccEquiv_addAnnots ha hp.2.2
              cases app2 <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact ha1
              · exact objAccEquiv_addAnnots ha1 (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- 17. unevaluatedProperties (uses ObjAccEquiv prior annotations!)
  have h17 : ∀ a1 a2 b1, ObjAccEquiv a1 a2 →
      evalUnevaluatedPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 →
      ∃ n2 b2, evalUnevaluatedPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ ObjAccEquiv b1 b2 := by
    intro a1 a2 b1 ha hstep
    unfold evalUnevaluatedPropertiesStep at hstep ⊢
    by_cases hc : (!ctx.spec.vocabularies.unevaluated) = true
    · simp only [hc, ↓reduceIte, StepResult.ok.injEq] at hstep ⊢; subst hstep; exact ⟨0, a2, rfl, ha⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases ho1 : o1.unevaluatedProperties with
      | none => rw [ho1] at hstep; rw [hrel.unevaluatedProperties.eq_none ho1]; dsimp only at hstep ⊢; simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
      | some up1 =>
        obtain ⟨up2, ho2, hup⟩ := hrel.unevaluatedProperties.eq_some ho1
        rw [ho1] at hstep; rw [ho2]
        cases v with
        | obj fs =>
          dsimp only at hstep ⊢
          refine map_lift
            (Ra := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
            ?_ ?_ hstep
          · intro st1 hfold
            refine foldStep_sameList_lift
              (Rel := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
              ?_ ?_ fs ⟨rfl, rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hfold
            · intro s kv; rcases s with ⟨ok, ks, an, er⟩; rcases kv with ⟨k, val⟩
              by_cases hev : Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation k = true
              · simp only [hev, ↓reduceIte]; exact stepMono_const _
              · simp only [hev]; exact stepMono_map _ (stepMono_evalFuel reg _ _ _)
            · intro s1 s2 kv s1' hst h1
              rcases s1 with ⟨ok1, ks1, an1, er1⟩; rcases s2 with ⟨ok2, ks2, an2, er2⟩
              rcases kv with ⟨k, val⟩
              rw [ha.2.2 ctx.instanceLocation k] at h1
              by_cases hev : Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation k = true
              · simp only [hev, ↓reduceIte, StepResult.ok.injEq] at h1 ⊢; rw [← h1]; exact ⟨0, _, rfl, hst⟩
              · simp only [hev] at h1 ⊢
                refine map_lift (Ra := OutcomeEquiv)
                  (Rb := fun p1 p2 => p1.1 = p2.1 ∧ p1.2.1 = p2.2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.2.1 p2.2.2.1)
                  (fun r1 hr1 => hsubLift ["unevaluatedProperties"] (ctx.instanceLocation.push k) hup val hr1) ?_ h1
                intro r1 r2 hr
                dsimp only at hst ⊢; rw [hr.1, hst.2.1]
                cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨trivial, trivial, hst.2.2⟩
                · exact ⟨hst.1, trivial, Annotation.AnnotsEvalEquiv.append hst.2.2 hr.2⟩
          · intro p1 p2 hp
            rcases p1 with ⟨ok1, ks1, an1, er1⟩; rcases p2 with ⟨ok2, ks2, an2, er2⟩
            dsimp only at hp ⊢; rw [hp.1, hp.2.1]
            cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, ha.2⟩
            · exact objAccEquiv_addAnnots (objAccEquiv_addAnnots ha hp.2.2) (Annotation.AnnotsEvalEquiv.refl _)
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [StepResult.ok.injEq] at hstep; subst hstep; exact ⟨0, a2, rfl, ha⟩
  -- Chain all 17 steps via bind_lift!
  unfold evalObjBody at hok ⊢
  rw [collectValidationErrors_of_strip hrel.strip_eq] at hok
  have hinit : ObjAccEquiv
      { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v).isEmpty,
        annots := [],
        errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v }
      { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v).isEmpty,
        annots := [],
        errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v } :=
    objAccEquiv_refl _
  refine bind_lift (hm_ref _) (fun a => stepMono_bind (hm_dref a) fun a => stepMono_bind (hm_all a) fun a =>
    stepMono_bind (hm_any a) fun a => stepMono_bind (hm_one a) fun a => stepMono_bind (hm_not a) fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h1 _ _ · hinit) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_dref a2) (fun a => stepMono_bind (hm_all a) fun a =>
    stepMono_bind (hm_any a) fun a => stepMono_bind (hm_one a) fun a => stepMono_bind (hm_not a) fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h2 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_all a2) (fun a =>
    stepMono_bind (hm_any a) fun a => stepMono_bind (hm_one a) fun a => stepMono_bind (hm_not a) fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h3 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_any a2) (fun a => stepMono_bind (hm_one a) fun a => stepMono_bind (hm_not a) fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h4 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_one a2) (fun a => stepMono_bind (hm_not a) fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h5 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_not a2) (fun a =>
    stepMono_bind (hm_ite a) fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h6 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_ite a2) (fun a => stepMono_bind (hm_dep a) fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h7 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_dep a2) (fun a => stepMono_bind (hm_pre a) fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h8 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_pre a2) (fun a =>
    stepMono_bind (hm_it a) fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h9 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_it a2) (fun a => stepMono_bind (hm_cont a) fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h10 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_cont a2) (fun a => stepMono_bind (hm_prop a) fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h11 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_prop a2) (fun a =>
    stepMono_bind (hm_pat a) fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h12 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_pat a2) (fun a => stepMono_bind (hm_add a) fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h13 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_add a2) (fun a => stepMono_bind (hm_pn a) fun a =>
    stepMono_bind (hm_ui a) hm_up) (h14 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  refine bind_lift (hm_pn a2) (fun a => stepMono_bind (hm_ui a) hm_up) (h15 a1 a2 · ha) (fun a1 a2 b1 ha hok => ?_) hok
  exact bind_lift (hm_ui a2) hm_up (h16 a1 a2 · ha) h17 hok

/-- Helper: outcomes of `.obj o1` and `.obj o2` agree at `ctx` when `ObjSubschemaRel` holds at `ctx`'s scope. -/
theorem outcomesAgree_obj (reg : Registry) (ctx : EvalCtx) {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel (SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope) o1 o2)
    (v : Value) : OutcomesAgree reg ctx (.obj o1) ctx (.obj o2) v := by
  have hone : ∀ {a b : SchemaObj},
      ObjSubschemaRel (SchemaAnnotEquivIn reg ctx.baseUri ctx.spec ctx.dynamicScope) a b →
      ∀ out1, EvaluatesTo reg ctx (.obj a) v out1 →
        ∃ out2, EvaluatesTo reg ctx (.obj b) v out2 ∧ OutcomeEquiv out1 out2 := by
    intro a b hab out1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      simp only [evalFuel, evalNode] at hn
      cases hb : evalObjBody reg (evalFuel reg k) ctx a v with
      | ok acc1 =>
        simp only [hb, StepResult.map, StepResult.ok.injEq] at hn
        subst hn
        obtain ⟨k2, acc2, hb2, hae⟩ := evalObjBody_lift reg ctx hab v hb
        refine ⟨if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx b v)
                else EvalOutcome.fail acc2.errors, ⟨k2 + 1, ?_⟩, ?_⟩
        · simp only [evalFuel, evalNode, hb2, StepResult.map]
        · rw [hae.1, collectDirectAnnotations_of_strip hab.strip_eq]
          cases acc2.valid with
          | true =>
            simp only [↓reduceIte]
            exact ⟨rfl, Annotation.AnnotsEvalEquiv.append hae.2 (Annotation.AnnotsEvalEquiv.refl _)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩
      | err _ => simp [hb, StepResult.map] at hn
      | outOfFuel => simp [hb, StepResult.map] at hn
  exact ⟨hone hrel, fun o2 ho2 =>
    let ⟨o1, ho1, heq⟩ := hone (hrel.symm fun h => h.symm) o2 ho2
    ⟨o1, ho1, outcomeEquiv_symm heq⟩⟩

private theorem enterSubschema_of_noRootId (reg : Registry) (c : EvalCtx) (o : SchemaObj)
    (hnoId : (Schema.obj o).noRootId = true) :
    c.enterSubschema reg [] (.obj o) = c := by
  dsimp only [Schema.noRootId] at hnoId
  unfold EvalCtx.enterSubschema
  dsimp only
  cases hid : o.id with
  | none => cases c; rfl
  | some idStr =>
    rw [hid] at hnoId
    simp only [hnoId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases c; rfl

private theorem enterSubschema_spec_of_noDialectSwitch (reg : Registry) (c : EvalCtx) (o : SchemaObj)
    (hnd : (Schema.obj o).noRootId = true ∨ o.schemaUri = none) :
    (c.enterSubschema reg [] (.obj o)).spec = c.spec := by
  rcases hnd with hnoId | hscNone
  · rw [enterSubschema_of_noRootId reg c o hnoId]
  · unfold EvalCtx.enterSubschema; dsimp only
    cases o.id with
    | none => rfl
    | some idStr =>
      dsimp only
      by_cases hemp : (Url.RFC3986.stripFragment idStr).isEmpty = true
      · simp [hemp]
      · simp [hemp, hscNone, Registry.resolveSpecification]

private theorem objSubschemaRel_weaken {R1 R2 : Schema → Schema → Prop}
    (hw : ∀ {a b}, R1 a b → R2 a b) {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel R1 o1 o2) : ObjSubschemaRel R2 o1 o2 := by
  have hopt : ∀ {a b}, OptRel R1 a b → OptRel R2 a b := by
    intro a b h; cases h with | none => exact .none | some x => exact .some (hw x)
  have hlist : ∀ {a b}, ListRel R1 a b → ListRel R2 a b := by
    intro a b h; induction h with | nil => exact .nil | cons hx _ ih => exact .cons (hw hx) ih
  have hoptList : ∀ {a b}, OptRel (ListRel R1) a b → OptRel (ListRel R2) a b := by
    intro a b h; cases h with | none => exact .none | some x => exact .some (hlist x)
  have hassoc : ∀ {a b}, AssocRel R1 a b → AssocRel R2 a b := by
    intro a b h; induction h with | nil => exact .nil | cons hx _ ih => exact .cons ⟨hx.1, hw hx.2⟩ ih
  have hoptAssoc : ∀ {a b}, OptRel (AssocRel R1) a b → OptRel (AssocRel R2) a b := by
    intro a b h; cases h with | none => exact .none | some x => exact .some (hassoc x)
  exact {
    strip_eq := hrel.strip_eq
    allOf := hoptList hrel.allOf
    anyOf := hoptList hrel.anyOf
    oneOf := hoptList hrel.oneOf
    «not» := hopt hrel.«not»
    «if» := hopt hrel.«if»
    «then» := hopt hrel.«then»
    «else» := hopt hrel.«else»
    dependentSchemas := hoptAssoc hrel.dependentSchemas
    prefixItems := hoptList hrel.prefixItems
    items := hopt hrel.items
    contains := hopt hrel.contains
    properties := hoptAssoc hrel.properties
    patternProperties := hoptAssoc hrel.patternProperties
    additionalProperties := hopt hrel.additionalProperties
    propertyNames := hopt hrel.propertyNames
    unevaluatedItems := hopt hrel.unevaluatedItems
    unevaluatedProperties := hopt hrel.unevaluatedProperties
  }

/-- **Master Simultaneous Congruence Theorem (`SchemaAnnotEquivIn.congr_obj`)**:
Replacing arbitrarily many subschemas across *all 17* subschema-bearing keywords of a `SchemaObj`
(including `unevaluatedProperties` and `unevaluatedItems`) with annotation-equivalent schemas
yields an annotation-equivalent object schema!
Note: When `(Schema.obj o1).noRootId = true` (including `o1.id = none` and empty-fragment `$id: "#"`),
entering `.obj o1` and `.obj o2` leaves `(baseUri, spec, scope)` unchanged. -/
theorem SchemaAnnotEquivIn.congr_obj {reg : Registry} {baseUri : String} {spec : Specification}
    {scope : DynamicScope} {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel (SchemaAnnotEquivIn reg baseUri spec scope) o1 o2)
    (hnoId : (Schema.obj o1).noRootId = true) :
    SchemaAnnotEquivIn reg baseUri spec scope (.obj o1) (.obj o2) := by
  intro instLoc v
  have hnoId2 : (Schema.obj o2).noRootId = true := by
    dsimp only [Schema.noRootId] at hnoId ⊢
    rw [← strip_id hrel.strip_eq]
    exact hnoId
  have he1 := enterSubschema_of_noRootId reg (mkScopeCtx instLoc baseUri spec scope) o1 hnoId
  have he2 := enterSubschema_of_noRootId reg (mkScopeCtx instLoc baseUri spec scope) o2 hnoId2
  dsimp only; rw [he1, he2]
  exact outcomesAgree_obj reg (mkScopeCtx instLoc baseUri spec scope) hrel v

/-- **Dialect-Scoped Simultaneous Congruence Theorem (`SchemaAnnotEquiv.congr_obj`)**:
Replacing arbitrarily many subschemas across *all 17* subschema-bearing keywords preserves
`SchemaAnnotEquiv spec` as long as the wrapper object does not perform a root dialect switch
(i.e. `(Schema.obj o1).noRootId = true ∨ o1.schemaUri = none` — embedded `$id` WITHOUT `$schema`
is fully supported!). -/
theorem SchemaAnnotEquiv.congr_obj {spec : Specification} {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel (SchemaAnnotEquiv spec) o1 o2)
    (hnd : (Schema.obj o1).noRootId = true ∨ o1.schemaUri = none) :
    SchemaAnnotEquiv spec (.obj o1) (.obj o2) := by
  intro reg baseUri scope instLoc v
  have heqCtx : (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o1) =
                (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o2) := by
    unfold EvalCtx.enterSubschema; dsimp only
    rw [strip_id hrel.strip_eq, strip_schemaUri hrel.strip_eq]
  dsimp only; rw [heqCtx]
  let c' := (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o2)
  have hspec : c'.spec = spec := by
    change ((mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o2)).spec = spec
    rw [← heqCtx]
    exact enterSubschema_spec_of_noDialectSwitch reg (mkScopeCtx instLoc baseUri spec scope) o1 hnd
  have hrel' : ObjSubschemaRel (SchemaAnnotEquivIn reg c'.baseUri c'.spec c'.dynamicScope) o1 o2 :=
    objSubschemaRel_weaken (fun h => hspec ▸ h reg c'.baseUri c'.dynamicScope) hrel
  exact outcomesAgree_obj reg c' hrel' v

/-- **Universal Simultaneous Congruence Theorem (`SchemaAnnotEquivAll.congr_obj`)**:
Works **unconditionally** — even when `o1` and `o2` contain embedded `$id` and `$schema` switches! -/
theorem SchemaAnnotEquivAll.congr_obj {o1 o2 : SchemaObj}
    (hrel : ObjSubschemaRel SchemaAnnotEquivAll o1 o2) :
    SchemaAnnotEquivAll (.obj o1) (.obj o2) := by
  intro reg baseUri spec scope instLoc v
  have heqCtx : (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o1) =
                (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o2) := by
    unfold EvalCtx.enterSubschema; dsimp only
    rw [strip_id hrel.strip_eq, strip_schemaUri hrel.strip_eq]
  dsimp only; rw [heqCtx]
  let c' := (mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] (.obj o2)
  have hrel' : ObjSubschemaRel (SchemaAnnotEquivIn reg c'.baseUri c'.spec c'.dynamicScope) o1 o2 :=
    objSubschemaRel_weaken (fun h => h reg c'.baseUri c'.spec c'.dynamicScope) hrel
  exact outcomesAgree_obj reg c' hrel' v

/-! ### 4. 17-Constructor One-Hole `SchemaCtx` & Multi-Layer Congruence -/

/-- A single-layer one-hole context inside a `SchemaObj`, allowing **arbitrary sibling keywords**
in `base` and plugging the hole into any of the **17** subschema-bearing keyword positions
(all 15 applicators + `unevaluatedItems` + `unevaluatedProperties`). -/
inductive ObjFrame where
  | allOf (base : SchemaObj) (before after : List Schema)
  | anyOf (base : SchemaObj) (before after : List Schema)
  | oneOf (base : SchemaObj) (before after : List Schema)
  | «not» (base : SchemaObj)
  | «if» (base : SchemaObj)
  | «then» (base : SchemaObj)
  | «else» (base : SchemaObj)
  | dependentSchemas (base : SchemaObj) (before : List (String × Schema)) (key : String)
      (after : List (String × Schema))
  | prefixItems (base : SchemaObj) (before after : List Schema)
  | items (base : SchemaObj)
  | contains (base : SchemaObj)
  | properties (base : SchemaObj) (before : List (String × Schema)) (key : String)
      (after : List (String × Schema))
  | patternProperties (base : SchemaObj) (before : List (String × Schema)) (pat : String)
      (after : List (String × Schema))
  | additionalProperties (base : SchemaObj)
  | propertyNames (base : SchemaObj)
  | unevaluatedItems (base : SchemaObj)
  | unevaluatedProperties (base : SchemaObj)

namespace ObjFrame

/-- Underlying `SchemaObj` carrying all sibling keywords of the frame. -/
def baseObj : ObjFrame → SchemaObj
  | .allOf b _ _ | .anyOf b _ _ | .oneOf b _ _ | .«not» b | .«if» b | .«then» b | .«else» b
  | .dependentSchemas b _ _ _ | .prefixItems b _ _ | .items b | .contains b
  | .properties b _ _ _ | .patternProperties b _ _ _ | .additionalProperties b
  | .propertyNames b | .unevaluatedItems b | .unevaluatedProperties b => b

/-- Plug a schema `s` into the frame's hole, preserving all sibling keywords of `base`. -/
def plug (f : ObjFrame) (s : Schema) : SchemaObj :=
  match f with
  | .allOf b pre post => { b with allOf := some (pre ++ s :: post) }
  | .anyOf b pre post => { b with anyOf := some (pre ++ s :: post) }
  | .oneOf b pre post => { b with oneOf := some (pre ++ s :: post) }
  | .«not» b => { b with «not» := some s }
  | .«if» b => { b with «if» := some s }
  | .«then» b => { b with «then» := some s }
  | .«else» b => { b with «else» := some s }
  | .dependentSchemas b pre k post => { b with dependentSchemas := some (pre ++ (k, s) :: post) }
  | .prefixItems b pre post => { b with prefixItems := some (pre ++ s :: post) }
  | .items b => { b with items := some s }
  | .contains b => { b with contains := some s }
  | .properties b pre k post => { b with properties := some (pre ++ (k, s) :: post) }
  | .patternProperties b pre p post => { b with patternProperties := some (pre ++ (p, s) :: post) }
  | .additionalProperties b => { b with additionalProperties := some s }
  | .propertyNames b => { b with propertyNames := some s }
  | .unevaluatedItems b => { b with unevaluatedItems := some s }
  | .unevaluatedProperties b => { b with unevaluatedProperties := some s }

/-- True iff the frame itself introduces no non-empty `$id` resource boundary
(allows both `id = none` and empty-fragment `$id: "#"`). -/
def noId (f : ObjFrame) : Bool := (Schema.obj f.baseObj).noRootId

/-- True iff the frame performs no embedded `$id`+`$schema` dialect switch
(allows embedded `$id` resources as long as `schemaUri = none`). -/
def noDialectSwitch (f : ObjFrame) : Bool :=
  (Schema.obj f.baseObj).noRootId || f.baseObj.schemaUri.isNone

theorem plug_id (f : ObjFrame) (s : Schema) : (f.plug s).id = f.baseObj.id := by
  cases f <;> rfl

theorem plug_schemaUri (f : ObjFrame) (s : Schema) : (f.plug s).schemaUri = f.baseObj.schemaUri := by
  cases f <;> rfl

theorem plug_noRootId (f : ObjFrame) (s : Schema) :
    (Schema.obj (f.plug s)).noRootId = (Schema.obj f.baseObj).noRootId := by
  dsimp only [Schema.noRootId]; rw [plug_id]

theorem objSubschemaRel_plug {R : Schema → Schema → Prop} (hrefl : ∀ s, R s s)
    (f : ObjFrame) {s1 s2 : Schema} (hs : R s1 s2) :
    ObjSubschemaRel R (f.plug s1) (f.plug s2) := by
  have hlistRefl : ∀ xs : List Schema, ListRel R xs xs := by
    intro xs; induction xs with | nil => exact .nil | cons x _ ih => exact .cons (hrefl x) ih
  have hassocRefl : ∀ xs : List (String × Schema), AssocRel R xs xs := by
    intro xs; induction xs with | nil => exact .nil | cons p _ ih => exact .cons ⟨rfl, hrefl p.2⟩ ih
  have hlistHole : ∀ pre post : List Schema, ListRel R (pre ++ s1 :: post) (pre ++ s2 :: post) := by
    intro pre post
    induction pre with
    | nil => exact .cons hs (hlistRefl post)
    | cons x _ ih => exact .cons (hrefl x) ih
  have hassocHole : ∀ pre k post, AssocRel R (pre ++ (k, s1) :: post) (pre ++ (k, s2) :: post) := by
    intro pre k post
    induction pre with
    | nil => exact .cons ⟨rfl, hs⟩ (hassocRefl post)
    | cons p _ ih => exact .cons ⟨rfl, hrefl p.2⟩ ih
  have hoptRefl : ∀ o, OptRel R o o := optRel_refl hrefl
  have hoptListRefl : ∀ o, OptRel (ListRel R) o o := optRel_refl hlistRefl
  have hoptAssocRefl : ∀ o, OptRel (AssocRel R) o o := optRel_refl hassocRefl
  cases f <;> exact {
    strip_eq := rfl
    allOf := by first | exact .some (hlistHole _ _) | exact hoptListRefl _
    anyOf := by first | exact .some (hlistHole _ _) | exact hoptListRefl _
    oneOf := by first | exact .some (hlistHole _ _) | exact hoptListRefl _
    «not» := by first | exact .some hs | exact hoptRefl _
    «if» := by first | exact .some hs | exact hoptRefl _
    «then» := by first | exact .some hs | exact hoptRefl _
    «else» := by first | exact .some hs | exact hoptRefl _
    dependentSchemas := by first | exact .some (hassocHole _ _ _) | exact hoptAssocRefl _
    prefixItems := by first | exact .some (hlistHole _ _) | exact hoptListRefl _
    items := by first | exact .some hs | exact hoptRefl _
    contains := by first | exact .some hs | exact hoptRefl _
    properties := by first | exact .some (hassocHole _ _ _) | exact hoptAssocRefl _
    patternProperties := by first | exact .some (hassocHole _ _ _) | exact hoptAssocRefl _
    additionalProperties := by first | exact .some hs | exact hoptRefl _
    propertyNames := by first | exact .some hs | exact hoptRefl _
    unevaluatedItems := by first | exact .some hs | exact hoptRefl _
    unevaluatedProperties := by first | exact .some hs | exact hoptRefl _
  }

end ObjFrame

/-- Multi-layer one-hole JSON Schema context covering **all 17** subschema-bearing keywords at
arbitrary nesting depth and with arbitrary sibling keywords (including `unevaluatedProperties`
and `unevaluatedItems`). -/
inductive SchemaCtx where
  | hole
  | frame (f : ObjFrame) (inner : SchemaCtx)

namespace SchemaCtx

/-- Plug schema `s` into context `C`. -/
def plug : SchemaCtx → Schema → Schema
  | .hole, s => s
  | .frame f inner, s => .obj (f.plug (inner.plug s))

/-- True iff no frame in `C` introduces a non-empty embedded `$id` resource boundary. -/
def noId : SchemaCtx → Bool
  | .hole => true
  | .frame f inner => f.noId && inner.noId

/-- True iff no frame in `C` performs an embedded `$id`+`$schema` dialect switch
(allows embedded `$id` frames with `schemaUri = none`!). -/
def noDialectSwitch : SchemaCtx → Bool
  | .hole => true
  | .frame f inner => f.noDialectSwitch && inner.noDialectSwitch

theorem noDialectSwitch_of_noId (C : SchemaCtx) (h : C.noId = true) : C.noDialectSwitch = true := by
  induction C with
  | hole => rfl
  | frame f inner ih =>
    simp only [noId, Bool.and_eq_true] at h
    simp only [noDialectSwitch, ObjFrame.noDialectSwitch, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨Or.inl h.1, ih h.2⟩

end SchemaCtx

/-- **Master Multi-Layer Context Congruence (`SchemaAnnotEquivIn.congr_ctx`)**:
For *any* registry `reg`, semantic scope `(baseUri, spec, scope)`, and arbitrarily nested
`$id`-free 17-keyword context `C`, plugging annotation-equivalent schemas `s1` and `s2` into `C`
produces annotation-equivalent schemas. -/
theorem SchemaAnnotEquivIn.congr_ctx {reg : Registry} {baseUri : String} {spec : Specification}
    {scope : DynamicScope} (C : SchemaCtx) (hnoId : C.noId = true) {s1 s2 : Schema}
    (h : SchemaAnnotEquivIn reg baseUri spec scope s1 s2) :
    SchemaAnnotEquivIn reg baseUri spec scope (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noId, Bool.and_eq_true] at hnoId
    have hid : (Schema.obj (f.plug (inner.plug s1))).noRootId = true := by
      rw [ObjFrame.plug_noRootId]; exact hnoId.1
    exact SchemaAnnotEquivIn.congr_obj
      (ObjFrame.objSubschemaRel_plug (SchemaAnnotEquivIn.refl reg baseUri spec scope) f (ih hnoId.2))
      hid

/-- **Dialect-Scoped Multi-Layer Context Congruence (`SchemaAnnotEquiv.congr_ctx`)**:
Works for *any* dialect-preserving context `C` (`C.noDialectSwitch = true`) — including contexts
with embedded `$id` resource boundaries (provided they do not switch `$schema`)! -/
theorem SchemaAnnotEquiv.congr_ctx {spec : Specification} (C : SchemaCtx)
    (hnd : C.noDialectSwitch = true) {s1 s2 : Schema} (h : SchemaAnnotEquiv spec s1 s2) :
    SchemaAnnotEquiv spec (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noDialectSwitch, ObjFrame.noDialectSwitch, Bool.and_eq_true,
      Bool.or_eq_true, Option.isNone_iff_eq_none] at hnd
    have hnd' : (Schema.obj (f.plug (inner.plug s1))).noRootId = true ∨
        (f.plug (inner.plug s1)).schemaUri = none := by
      rw [ObjFrame.plug_noRootId, ObjFrame.plug_schemaUri]
      exact hnd.1
    exact SchemaAnnotEquiv.congr_obj
      (ObjFrame.objSubschemaRel_plug (SchemaAnnotEquiv.refl spec) f (ih hnd.2))
      hnd'

/-- **Unconditional Universal Context Congruence (`SchemaAnnotEquivAll.congr_ctx`)**:
No `noId`, no `Terminates`, no `mayNeedAnnotations`, no `$ref`-freedom — works for *every*
`SchemaCtx` (even contexts with embedded `$id`/`$schema` switches and `unevaluatedProperties`)! -/
theorem SchemaAnnotEquivAll.congr_ctx (C : SchemaCtx) {s1 s2 : Schema}
    (h : SchemaAnnotEquivAll s1 s2) :
    SchemaAnnotEquivAll (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    exact SchemaAnnotEquivAll.congr_obj (ObjFrame.objSubschemaRel_plug SchemaAnnotEquivAll.refl f ih)

/-! ### 5. Positive Annotation-Preserving Rewrite Laws -/

private theorem collectValidationErrors_empty (loc : JsonPointer) (sloc : String)
    (voc : Vocabularies) (v : Value) :
    collectValidationErrors loc sloc voc {} v = [] := by
  unfold collectValidationErrors; cases voc.validation <;> rfl

private theorem collectDirectAnnotations_empty (ctx : EvalCtx) (v : Value) :
    collectDirectAnnotations ctx {} v = [] := by
  unfold collectDirectAnnotations
  dsimp only
  have h1 : (if !ctx.spec.vocabularies.metaData then ([] : List Annotation) else [] ++ [] ++ [] ++ [] ++ [] ++ [] ++ []) = [] := by
    cases ctx.spec.vocabularies.metaData <;> rfl
  have h2 : (if !(ctx.spec.vocabularies.formatAnnotation || ctx.spec.vocabularies.formatAssertion)
      then ([] : List Annotation) else []) = [] := by
    cases ctx.spec.vocabularies.formatAnnotation <;> cases ctx.spec.vocabularies.formatAssertion <;> rfl
  rw [h1, h2]
  cases ctx.spec.vocabularies.content <;> cases v <;> rfl

/-- Helper: unfold `evalFuel` on a pure `allOf` wrapper object schema. -/
private theorem evalFuel_obj_allOf (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (subs : List Schema) (v : Value) :
    evalFuel reg (n + 1) ctx (.obj { allOf := some subs }) v =
      (if !ctx.spec.vocabularies.applicator then .ok (EvalOutcome.pass [])
       else (foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg n (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)) 0 (true, [], []) subs).map fun (okAll, aAll, eAll) =>
          if okAll then EvalOutcome.pass aAll
          else EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "allOf", "instance failed allOf", eAll⟩]) := by
  have hval : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies
      { allOf := some subs } v = [] :=
    (collectValidationErrors_of_strip (o1 := { allOf := some subs }) (o2 := {}) rfl _ _ _ _).trans
      (collectValidationErrors_empty _ _ _ _)
  have hdir : collectDirectAnnotations ctx { allOf := some subs } v = [] :=
    (collectDirectAnnotations_of_strip (o1 := { allOf := some subs }) (o2 := {}) rfl _ _).trans
      (collectDirectAnnotations_empty _ _)
  have h1 : ∀ a, evalRefStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
  have h6 : ∀ a, evalNotStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx { allOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
  simp only [evalFuel, evalNode, evalObjBody, hval, hdir, h1, h2, StepResult.bind, List.isEmpty_nil, List.append_nil]
  unfold evalAllOfStep
  by_cases ha : (!ctx.spec.vocabularies.applicator) = true
  · simp only [ha, ↓reduceIte, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      StepResult.map, EvalOutcome.pass]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg n (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
          if res.valid then (ok, an ++ res.annotations, er)
          else (false, an, er ++ res.errors)) 0 (true, [], []) subs with
    | err _ => rfl
    | outOfFuel => rfl
    | ok st =>
      simp only [StepResult.map, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
      rcases st with ⟨okAll, aAll, eAll⟩
      cases okAll <;> rfl

private theorem evalFuel_obj_anyOf (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (subs : List Schema) (v : Value) :
    evalFuel reg (n + 1) ctx (.obj { anyOf := some subs }) v =
      (if !ctx.spec.vocabularies.applicator then .ok (EvalOutcome.pass [])
       else (foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg n (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
            if res.valid then (true, an ++ res.annotations, er)
            else (ok, an, er ++ res.errors)) 0 (false, [], []) subs).map fun (anyOk, aAny, eAny) =>
          if anyOk then EvalOutcome.pass aAny
          else EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "anyOf", "instance did not match any branch in anyOf", eAny⟩]) := by
  have hval : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies
      { anyOf := some subs } v = [] :=
    (collectValidationErrors_of_strip (o1 := { anyOf := some subs }) (o2 := {}) rfl _ _ _ _).trans
      (collectValidationErrors_empty _ _ _ _)
  have hdir : collectDirectAnnotations ctx { anyOf := some subs } v = [] :=
    (collectDirectAnnotations_of_strip (o1 := { anyOf := some subs }) (o2 := {}) rfl _ _).trans
      (collectDirectAnnotations_empty _ _)
  have h1 : ∀ a, evalRefStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
  have h6 : ∀ a, evalNotStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx { anyOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
  simp only [evalFuel, evalNode, evalObjBody, hval, hdir, h1, h2, h3, StepResult.bind, List.isEmpty_nil, List.append_nil]
  unfold evalAnyOfStep
  by_cases ha : (!ctx.spec.vocabularies.applicator) = true
  · simp only [ha, ↓reduceIte, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      StepResult.map, EvalOutcome.pass]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg n (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
          if res.valid then (true, an ++ res.annotations, er)
          else (ok, an, er ++ res.errors)) 0 (false, [], []) subs with
    | err _ => rfl
    | outOfFuel => rfl
    | ok st =>
      simp only [StepResult.map, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
      rcases st with ⟨anyOk, aAny, eAny⟩
      cases anyOk <;> rfl

private theorem evalFuel_obj_oneOf (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (subs : List Schema) (v : Value) :
    evalFuel reg (n + 1) ctx (.obj { oneOf := some subs }) v =
      (if !ctx.spec.vocabularies.applicator then .ok (EvalOutcome.pass [])
       else (foldStepIdx (fun (cnt, an, er) i sub =>
          (evalFuel reg n (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
            if res.valid then (cnt + 1, an ++ res.annotations, er)
            else (cnt, an, er ++ res.errors)) 0 (0, [], []) subs).map fun (cnt, aOne, eOne) =>
          if cnt == 1 then EvalOutcome.pass aOne
          else EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "oneOf",
            s!"expected exactly 1 matching branch in oneOf, got {cnt}", eOne⟩]) := by
  have hval : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies
      { oneOf := some subs } v = [] :=
    (collectValidationErrors_of_strip (o1 := { oneOf := some subs }) (o2 := {}) rfl _ _ _ _).trans
      (collectValidationErrors_empty _ _ _ _)
  have hdir : collectDirectAnnotations ctx { oneOf := some subs } v = [] :=
    (collectDirectAnnotations_of_strip (o1 := { oneOf := some subs }) (o2 := {}) rfl _ _).trans
      (collectDirectAnnotations_empty _ _)
  have h1 : ∀ a, evalRefStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
  have h6 : ∀ a, evalNotStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx { oneOf := some subs } v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
  simp only [evalFuel, evalNode, evalObjBody, hval, hdir, h1, h2, h3, h4, StepResult.bind, List.isEmpty_nil, List.append_nil]
  unfold evalOneOfStep
  by_cases ha : (!ctx.spec.vocabularies.applicator) = true
  · simp only [ha, ↓reduceIte, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      StepResult.map, EvalOutcome.pass]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases foldStepIdx (fun (cnt, an, er) i sub =>
        (evalFuel reg n (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
          if res.valid then (cnt + 1, an ++ res.annotations, er)
          else (cnt, an, er ++ res.errors)) 0 (0, [], []) subs with
    | err _ => rfl
    | outOfFuel => rfl
    | ok st =>
      simp only [StepResult.map, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
      rcases st with ⟨cnt, aOne, eOne⟩
      split <;> rfl

private theorem evalFuel_obj_not (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (sub : Schema) (v : Value) :
    evalFuel reg (n + 1) ctx (.obj { «not» := some sub }) v =
      (if !ctx.spec.vocabularies.applicator then .ok (EvalOutcome.pass [])
       else (evalFuel reg n (ctx.enterSubschema reg ["not"] sub) sub v).map fun res =>
          if res.valid then
            EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "not",
              "instance unexpectedly matched 'not' subschema", []⟩]
          else EvalOutcome.pass []) := by
  have hval : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies
      { «not» := some sub } v = [] :=
    (collectValidationErrors_of_strip (o1 := { «not» := some sub }) (o2 := {}) rfl _ _ _ _).trans
      (collectValidationErrors_empty _ _ _ _)
  have hdir : collectDirectAnnotations ctx { «not» := some sub } v = [] :=
    (collectDirectAnnotations_of_strip (o1 := { «not» := some sub }) (o2 := {}) rfl _ _).trans
      (collectDirectAnnotations_empty _ _)
  have h1 : ∀ a, evalRefStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
  have h2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
  have h3 : ∀ a, evalAllOfStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
  have h4 : ∀ a, evalAnyOfStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
  have h5 : ∀ a, evalOneOfStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
  have h7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
  have h8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
  have h9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
  have h10 : ∀ a, evalItemsStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
  have h11 : ∀ a, evalContainsStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
  have h12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
  have h13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
  have h14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
  have h15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
  have h16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
  have h17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx { «not» := some sub } v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
  simp only [evalFuel, evalNode, evalObjBody, hval, hdir, h1, h2, h3, h4, h5, StepResult.bind, List.isEmpty_nil, List.append_nil]
  unfold evalNotStep
  by_cases ha : (!ctx.spec.vocabularies.applicator) = true
  · simp only [ha, ↓reduceIte, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      StepResult.map, EvalOutcome.pass]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases evalFuel reg n (ctx.enterSubschema reg ["not"] sub) sub v with
    | err _ => rfl
    | outOfFuel => rfl
    | ok res =>
      simp only [StepResult.map, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
      cases res.valid <;> rfl

/-- Generic permutation lemma for `foldStepIdx` when the per-element step is schema-pointer-irrelevant
and its state transition is associative/commutative up to a state equivalence `StEq`. -/
private theorem foldStepIdx_perm_annot {σ : Type} (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (kw : String) (v : Value)
    (StEq : σ → σ → Prop)
    (hRefl : ∀ s, StEq s s)
    (hTrans : ∀ {a b c}, StEq a b → StEq b c → StEq a c)
    (upd : σ → EvalOutcome → σ)
    (hUpdCongr : ∀ {s1 s2 r1 r2}, StEq s1 s2 → OutcomeEquiv r1 r2 → StEq (upd s1 r1) (upd s2 r2))
    (hUpdComm : ∀ s r1 r2, StEq (upd (upd s r1) r2) (upd (upd s r2) r1))
    {ss1 ss2 : List Schema} (hperm : List.Perm ss1 ss2) :
    ∀ {idx1 idx2 : Nat} {st1 st2 st1' : σ}, StEq st1 st2 →
      foldStepIdx (fun st i sub =>
        (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
        idx1 st1 ss1 = .ok st1' →
      ∃ st2', foldStepIdx (fun st i sub =>
        (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
        idx2 st2 ss2 = .ok st2' ∧ StEq st1' st2' := by
  induction hperm with
  | nil =>
    intro _ _ st1 st2 st1' hst hok
    simp only [foldStepIdx, StepResult.ok.injEq] at hok; subst hok
    exact ⟨st2, rfl, hst⟩
  | cons x _ ih =>
    intro idx1 idx2 st1 st2 st1' hst hok
    simp only [foldStepIdx] at hok ⊢
    cases hx1 : evalFuel reg n (ctx.enterSubschema reg [kw, toString idx1] x) x v with
    | err _ => rw [hx1] at hok; cases hok
    | outOfFuel => rw [hx1] at hok; cases hok
    | ok rx1 =>
      rw [hx1] at hok; simp only [StepResult.map, StepResult.bind] at hok
      have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
        [kw, toString idx1] [kw, toString idx2] x
      obtain ⟨rx2, hx2, hvx, hanx⟩ := evalFuel_sameSemCtx reg n _ _ x v rx1 hsem hx1
      rw [hx2]; simp only [StepResult.map, StepResult.bind]
      exact ih (hUpdCongr hst ⟨hvx, hanx⟩) hok
  | swap y x rest =>
    intro idx1 idx2 st1 st2 st1' hst hok
    simp only [foldStepIdx] at hok ⊢
    cases hx1 : evalFuel reg n (ctx.enterSubschema reg [kw, toString idx1] x) x v with
    | err _ => rw [hx1] at hok; cases hok
    | outOfFuel => rw [hx1] at hok; cases hok
    | ok rx1 =>
      rw [hx1] at hok; simp only [StepResult.map, StepResult.bind] at hok
      cases hy1 : evalFuel reg n (ctx.enterSubschema reg [kw, toString (idx1 + 1)] y) y v with
      | err _ => rw [hy1] at hok; cases hok
      | outOfFuel => rw [hy1] at hok; cases hok
      | ok ry1 =>
        rw [hy1] at hok; dsimp only at hok
        have hsemY := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
          [kw, toString (idx1 + 1)] [kw, toString idx2] y
        obtain ⟨ry2, hy2, hvy, hany⟩ := evalFuel_sameSemCtx reg n _ _ y v ry1 hsemY hy1
        have hsemX := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
          [kw, toString idx1] [kw, toString (idx2 + 1)] x
        obtain ⟨rx2, hx2, hvx, hanx⟩ := evalFuel_sameSemCtx reg n _ _ x v rx1 hsemX hx1
        rw [hy2]; simp only [StepResult.map, StepResult.bind]
        rw [hx2]; dsimp only
        have hst' : StEq (upd (upd st1 rx1) ry1) (upd (upd st2 ry2) rx2) :=
          hTrans (hUpdCongr (hUpdCongr hst ⟨hvx, hanx⟩) ⟨hvy, hany⟩) (hUpdComm st2 rx2 ry2)
        have hshift : ∀ (zs : List Schema) (i1 i2 : Nat) (a1 a2 a1' : σ), StEq a1 a2 →
            foldStepIdx (fun st i sub =>
              (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
              i1 a1 zs = .ok a1' →
            ∃ a2', foldStepIdx (fun st i sub =>
              (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
              i2 a2 zs = .ok a2' ∧ StEq a1' a2' := by
          intro zs
          induction zs with
          | nil =>
            intro _ _ a1 a2 a1' ha h
            simp only [foldStepIdx, StepResult.ok.injEq] at h; subst h; exact ⟨a2, rfl, ha⟩
          | cons w ws ihw =>
            intro i1 i2 a1 a2 a1' ha h
            simp only [foldStepIdx] at h ⊢
            cases hw1 : evalFuel reg n (ctx.enterSubschema reg [kw, toString i1] w) w v with
            | err _ => rw [hw1] at h; cases h
            | outOfFuel => rw [hw1] at h; cases h
            | ok rw1 =>
              rw [hw1] at h; simp only [StepResult.map, StepResult.bind] at h
              have hsW := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl ctx)
                [kw, toString i1] [kw, toString i2] w
              obtain ⟨rw2, hw2, hvw, hanw⟩ := evalFuel_sameSemCtx reg n _ _ w v rw1 hsW hw1
              rw [hw2]; simp only [StepResult.map, StepResult.bind]
              exact ihw (i1 + 1) (i2 + 1) _ _ _ (hUpdCongr ha ⟨hvw, hanw⟩) h
        exact hshift rest (idx1 + 2) (idx2 + 2) _ _ _ hst' hok
  | trans _ _ ih1 ih2 =>
    intro idx1 idx2 st1 st2 st1' hst hok
    obtain ⟨sm, hm, hst1⟩ := ih1 (idx2 := idx1) (hRefl st1) hok
    obtain ⟨st2', h2, hst2⟩ := ih2 hst hm
    exact ⟨st2', h2, hTrans hst1 hst2⟩

/-- Permuting `allOf` branches preserves full **annotation-aware** equivalence unconditionally! -/
theorem SchemaAnnotEquivAll.allOf_perm {ss1 ss2 : List Schema} (hperm : List.Perm ss1 ss2) :
    SchemaAnnotEquivAll (.obj { allOf := some ss1 }) (.obj { allOf := some ss2 }) := by
  have hone : ∀ {a b : List Schema}, List.Perm a b →
      ∀ (reg : Registry) (c : EvalCtx) (v : Value) (o1 : EvalOutcome),
        EvaluatesTo reg c (.obj { allOf := some a }) v o1 →
        ∃ o2, EvaluatesTo reg c (.obj { allOf := some b }) v o2 ∧ OutcomeEquiv o1 o2 := by
    intro a b hp reg c v o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_obj_allOf] at hn
      by_cases ha : (!c.spec.vocabularies.applicator) = true
      · simp only [ha, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
        exact ⟨EvalOutcome.pass [], ⟨1, by rw [evalFuel_obj_allOf]; simp [ha]⟩, outcomeEquiv_refl _⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hn
        obtain ⟨st1, hf, hst1⟩ := stepResult_map_ok_annot hn
        subst hst1
        obtain ⟨st2, hf2, hst⟩ := foldStepIdx_perm_annot (σ := Bool × List Annotation × List ValidationError) reg k c "allOf" v
          (fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
          (fun p => ⟨rfl, Annotation.AnnotsEvalEquiv.refl _⟩)
          (fun h1 h2 => ⟨h1.1.trans h2.1, Annotation.AnnotsEvalEquiv.trans h1.2 h2.2⟩)
          (fun st res => if res.valid then (st.1, st.2.1 ++ res.annotations, st.2.2) else (false, st.2.1, st.2.2 ++ res.errors))
          (fun {s1 s2 r1 r2} hs hr => by
            rcases s1 with ⟨o1, a1, e1⟩; rcases s2 with ⟨o2, a2, e2⟩
            dsimp only at hs ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, hs.2⟩
            · exact ⟨hs.1, Annotation.AnnotsEvalEquiv.append hs.2 hr.2⟩)
          (fun s r1 r2 => by
            rcases s with ⟨ok, an, er⟩
            cases r1.valid <;> cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, by
                rw [List.append_assoc, List.append_assoc]
                exact Annotation.AnnotsEvalEquiv.append (Annotation.AnnotsEvalEquiv.refl _)
                  (Annotation.AnnotsEvalEquiv.append_comm _ _)⟩)
          hp (idx2 := 0) ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hf
        refine ⟨if st2.1 then EvalOutcome.pass st2.2.1
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "allOf", "instance failed allOf", st2.2.2⟩],
          ⟨k + 1, ?_⟩, ?_⟩
        · rw [evalFuel_obj_allOf]; simp only [ha, Bool.false_eq_true, ↓reduceIte]; rw [hf2]; rfl
        · rcases st1 with ⟨ok1, a1, e1⟩; rcases st2 with ⟨ok2, a2, e2⟩
          dsimp only at hst ⊢; rw [hst.1]
          cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true, EvalOutcome.pass, EvalOutcome.fail]
          · exact ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩
          · exact ⟨rfl, hst.2⟩
  intro reg baseUri spec scope instLoc v
  exact ⟨hone hperm reg _ v, fun o2 ho2 =>
    let ⟨o1, ho1, heq⟩ := hone hperm.symm reg _ v o2 ho2
    ⟨o1, ho1, outcomeEquiv_symm heq⟩⟩

/-- Permuting `anyOf` branches preserves full **annotation-aware** equivalence unconditionally! -/
theorem SchemaAnnotEquivAll.anyOf_perm {ss1 ss2 : List Schema} (hperm : List.Perm ss1 ss2) :
    SchemaAnnotEquivAll (.obj { anyOf := some ss1 }) (.obj { anyOf := some ss2 }) := by
  have hone : ∀ {a b : List Schema}, List.Perm a b →
      ∀ (reg : Registry) (c : EvalCtx) (v : Value) (o1 : EvalOutcome),
        EvaluatesTo reg c (.obj { anyOf := some a }) v o1 →
        ∃ o2, EvaluatesTo reg c (.obj { anyOf := some b }) v o2 ∧ OutcomeEquiv o1 o2 := by
    intro a b hp reg c v o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_obj_anyOf] at hn
      by_cases ha : (!c.spec.vocabularies.applicator) = true
      · simp only [ha, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
        exact ⟨EvalOutcome.pass [], ⟨1, by rw [evalFuel_obj_anyOf]; simp [ha]⟩, outcomeEquiv_refl _⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hn
        obtain ⟨st1, hf, hst1⟩ := stepResult_map_ok_annot hn
        subst hst1
        obtain ⟨st2, hf2, hst⟩ := foldStepIdx_perm_annot (σ := Bool × List Annotation × List ValidationError) reg k c "anyOf" v
          (fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
          (fun p => ⟨rfl, Annotation.AnnotsEvalEquiv.refl _⟩)
          (fun h1 h2 => ⟨h1.1.trans h2.1, Annotation.AnnotsEvalEquiv.trans h1.2 h2.2⟩)
          (fun st res => if res.valid then (true, st.2.1 ++ res.annotations, st.2.2) else (st.1, st.2.1, st.2.2 ++ res.errors))
          (fun {s1 s2 r1 r2} hs hr => by
            rcases s1 with ⟨o1, a1, e1⟩; rcases s2 with ⟨o2, a2, e2⟩
            dsimp only at hs ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hs.1, hs.2⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.append hs.2 hr.2⟩)
          (fun s r1 r2 => by
            rcases s with ⟨ok, an, er⟩
            cases r1.valid <;> cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, by
                rw [List.append_assoc, List.append_assoc]
                exact Annotation.AnnotsEvalEquiv.append (Annotation.AnnotsEvalEquiv.refl _)
                  (Annotation.AnnotsEvalEquiv.append_comm _ _)⟩)
          hp (idx2 := 0) ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hf
        refine ⟨if st2.1 then EvalOutcome.pass st2.2.1
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "anyOf", "instance did not match any branch in anyOf", st2.2.2⟩],
          ⟨k + 1, ?_⟩, ?_⟩
        · rw [evalFuel_obj_anyOf]; simp only [ha, Bool.false_eq_true, ↓reduceIte]; rw [hf2]; rfl
        · rcases st1 with ⟨ok1, a1, e1⟩; rcases st2 with ⟨ok2, a2, e2⟩
          dsimp only at hst ⊢; rw [hst.1]
          cases ok2 <;> simp only [↓reduceIte, Bool.false_eq_true, EvalOutcome.pass, EvalOutcome.fail]
          · exact ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩
          · exact ⟨rfl, hst.2⟩
  intro reg baseUri spec scope instLoc v
  exact ⟨hone hperm reg _ v, fun o2 ho2 =>
    let ⟨o1, ho1, heq⟩ := hone hperm.symm reg _ v o2 ho2
    ⟨o1, ho1, outcomeEquiv_symm heq⟩⟩

/-- Permuting `oneOf` branches preserves full **annotation-aware** equivalence unconditionally! -/
theorem SchemaAnnotEquivAll.oneOf_perm {ss1 ss2 : List Schema} (hperm : List.Perm ss1 ss2) :
    SchemaAnnotEquivAll (.obj { oneOf := some ss1 }) (.obj { oneOf := some ss2 }) := by
  have hone : ∀ {a b : List Schema}, List.Perm a b →
      ∀ (reg : Registry) (c : EvalCtx) (v : Value) (o1 : EvalOutcome),
        EvaluatesTo reg c (.obj { oneOf := some a }) v o1 →
        ∃ o2, EvaluatesTo reg c (.obj { oneOf := some b }) v o2 ∧ OutcomeEquiv o1 o2 := by
    intro a b hp reg c v o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_obj_oneOf] at hn
      by_cases ha : (!c.spec.vocabularies.applicator) = true
      · simp only [ha, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
        exact ⟨EvalOutcome.pass [], ⟨1, by rw [evalFuel_obj_oneOf]; simp [ha]⟩, outcomeEquiv_refl _⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hn
        obtain ⟨st1, hf, hst1⟩ := stepResult_map_ok_annot hn
        subst hst1
        obtain ⟨st2, hf2, hst⟩ := foldStepIdx_perm_annot (σ := Nat × List Annotation × List ValidationError) reg k c "oneOf" v
          (fun p1 p2 => p1.1 = p2.1 ∧ Annotation.AnnotsEvalEquiv p1.2.1 p2.2.1)
          (fun p => ⟨rfl, Annotation.AnnotsEvalEquiv.refl _⟩)
          (fun h1 h2 => ⟨h1.1.trans h2.1, Annotation.AnnotsEvalEquiv.trans h1.2 h2.2⟩)
          (fun st res => if res.valid then (st.1 + 1, st.2.1 ++ res.annotations, st.2.2) else (st.1, st.2.1, st.2.2 ++ res.errors))
          (fun {s1 s2 r1 r2} hs hr => by
            rcases s1 with ⟨c1, a1, e1⟩; rcases s2 with ⟨c2, a2, e2⟩
            dsimp only at hs ⊢; rw [hr.1]
            cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hs.1, hs.2⟩
            · exact ⟨by rw [hs.1], Annotation.AnnotsEvalEquiv.append hs.2 hr.2⟩)
          (fun s r1 r2 => by
            rcases s with ⟨cnt, an, er⟩
            cases r1.valid <;> cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, Annotation.AnnotsEvalEquiv.refl _⟩
            · exact ⟨trivial, by
                rw [List.append_assoc, List.append_assoc]
                exact Annotation.AnnotsEvalEquiv.append (Annotation.AnnotsEvalEquiv.refl _)
                  (Annotation.AnnotsEvalEquiv.append_comm _ _)⟩)
          hp (idx2 := 0) ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩ hf
        refine ⟨if st2.1 == 1 then EvalOutcome.pass st2.2.1
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "oneOf",
              s!"expected exactly 1 matching branch in oneOf, got {st2.1}", st2.2.2⟩],
          ⟨k + 1, ?_⟩, ?_⟩
        · rw [evalFuel_obj_oneOf]; simp only [ha, Bool.false_eq_true, ↓reduceIte]; rw [hf2]; rfl
        · rcases st1 with ⟨c1, a1, e1⟩; rcases st2 with ⟨c2, a2, e2⟩
          dsimp only at hst ⊢; rw [hst.1]
          by_cases h1 : (c2 == 1) = true
          · simp only [h1, ↓reduceIte, EvalOutcome.pass]; exact ⟨rfl, hst.2⟩
          · simp only [h1, EvalOutcome.fail]; exact ⟨rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  intro reg baseUri spec scope instLoc v
  exact ⟨hone hperm reg _ v, fun o2 ho2 =>
    let ⟨o1, ho1, heq⟩ := hone hperm.symm reg _ v o2 ho2
    ⟨o1, ho1, outcomeEquiv_symm heq⟩⟩

private theorem evalFuel_bool_true_eq (reg : Registry) (m : Nat) (ctx : EvalCtx) (v : Value) :
    evalFuel reg (m + 1) ctx (.bool true) v = .ok (EvalOutcome.pass []) := rfl

private theorem evalFuel_bool_false_eq (reg : Registry) (m : Nat) (ctx : EvalCtx) (v : Value) :
    evalFuel reg (m + 1) ctx (.bool false) v =
      .ok (EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "$schema",
        "false schema rejects all instances", []⟩]) := rfl

/-- `allOf: [true, s]` is annotation-equivalent to `s` (for any spec with applicator vocabulary). -/
theorem SchemaAnnotEquiv.allOf_true {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaAnnotEquiv spec (.obj { allOf := some [.bool true, s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { allOf := some [.bool true, s] }) (c.enterSubschema reg [] s) s v
  have hc_app : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem : SameSemCtx (c.enterSubschema reg ["allOf", toString (1 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["allOf", toString (1 : Nat)] [] s
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      cases k with
      | zero =>
        rw [evalFuel_obj_allOf] at hn
        simp [hc_app, foldStepIdx, evalFuel, StepResult.map, StepResult.bind] at hn
      | succ m =>
        rw [evalFuel_obj_allOf] at hn
        simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, evalFuel_bool_true_eq,
          StepResult.map, StepResult.bind, EvalOutcome.pass, List.nil_append] at hn
        cases hs : evalFuel reg (m + 1) (c.enterSubschema reg ["allOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs] at hn; cases hn
        | outOfFuel => rw [hs] at hn; cases hn
        | ok res =>
          rw [hs] at hn; dsimp only at hn
          obtain ⟨res2, hr2, hv2, han2⟩ := evalFuel_sameSemCtx reg (m + 1) _ _ s v res hsem hs
          cases hrv : res.valid with
          | true =>
            simp only [hrv, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            exact ⟨res2, ⟨m + 1, hr2⟩, hrv.symm.trans hv2, han2⟩
          | false =>
            simp only [hrv, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            have han_res2 : res2.annotations = [] := evaluatesTo_invalid_no_annots ⟨m + 1, hr2⟩ (hv2.symm.trans hrv)
            exact ⟨res2, ⟨m + 1, hr2⟩, hrv.symm.trans hv2, by rw [han_res2]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨o1, ho1, hv1, han1⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    have h1 : evalFuel reg (n + 1) (c.enterSubschema reg ["allOf", toString (1 : Nat)] s) s v = .ok o1 :=
      stepMono_evalFuel reg _ s v (Nat.le_succ n) ho1
    refine ⟨if o1.valid then EvalOutcome.pass o1.annotations
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "allOf", "instance failed allOf", o1.errors⟩],
            ⟨n + 2, ?_⟩, ?_⟩
    · rw [evalFuel_obj_allOf]
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, evalFuel_bool_true_eq,
        StepResult.map, StepResult.bind, EvalOutcome.pass, List.nil_append, h1]
      cases o1.valid <;> rfl
    · cases hrv : o1.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        exact ⟨(hv1.trans hrv).symm, Annotation.AnnotsEvalEquiv.symm han1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        have han2 : o2.annotations = [] := evaluatesTo_invalid_no_annots ⟨n, hn⟩ (hv1.trans hrv)
        exact ⟨(hv1.trans hrv).symm, by rw [han2]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- `anyOf: [false, s]` is annotation-equivalent to `s` (for any spec with applicator vocabulary). -/
theorem SchemaAnnotEquiv.anyOf_false {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaAnnotEquiv spec (.obj { anyOf := some [.bool false, s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { anyOf := some [.bool false, s] }) (c.enterSubschema reg [] s) s v
  have hc_app : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem : SameSemCtx (c.enterSubschema reg ["anyOf", toString (1 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["anyOf", toString (1 : Nat)] [] s
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      cases k with
      | zero =>
        rw [evalFuel_obj_anyOf] at hn
        simp [hc_app, foldStepIdx, evalFuel, StepResult.map, StepResult.bind] at hn
      | succ m =>
        rw [evalFuel_obj_anyOf] at hn
        simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, evalFuel_bool_false_eq,
          StepResult.map, StepResult.bind, EvalOutcome.fail, List.nil_append] at hn
        cases hs : evalFuel reg (m + 1) (c.enterSubschema reg ["anyOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs] at hn; cases hn
        | outOfFuel => rw [hs] at hn; cases hn
        | ok res =>
          rw [hs] at hn; dsimp only at hn
          obtain ⟨res2, hr2, hv2, han2⟩ := evalFuel_sameSemCtx reg (m + 1) _ _ s v res hsem hs
          cases hrv : res.valid with
          | true =>
            simp only [hrv, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            exact ⟨res2, ⟨m + 1, hr2⟩, hrv.symm.trans hv2, han2⟩
          | false =>
            simp only [hrv, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            have han_res2 : res2.annotations = [] := evaluatesTo_invalid_no_annots ⟨m + 1, hr2⟩ (hv2.symm.trans hrv)
            exact ⟨res2, ⟨m + 1, hr2⟩, hrv.symm.trans hv2, by rw [han_res2]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨o1, ho1, hv1, han1⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    have h1 : evalFuel reg (n + 1) (c.enterSubschema reg ["anyOf", toString (1 : Nat)] s) s v = .ok o1 :=
      stepMono_evalFuel reg _ s v (Nat.le_succ n) ho1
    refine ⟨if o1.valid then EvalOutcome.pass o1.annotations
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "anyOf", "instance did not match any branch in anyOf",
              ⟨(c.enterSubschema reg ["anyOf", toString (0 : Nat)] (.bool false)).instanceLocation,
               (c.enterSubschema reg ["anyOf", toString (0 : Nat)] (.bool false)).schemaLocation,
               "$schema", "false schema rejects all instances", []⟩ :: o1.errors⟩],
            ⟨n + 2, ?_⟩, ?_⟩
    · rw [evalFuel_obj_anyOf]
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, evalFuel_bool_false_eq,
        StepResult.map, StepResult.bind, EvalOutcome.fail, List.nil_append, h1]
      cases o1.valid <;> rfl
    · cases hrv : o1.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        exact ⟨(hv1.trans hrv).symm, Annotation.AnnotsEvalEquiv.symm han1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        have han2 : o2.annotations = [] := evaluatesTo_invalid_no_annots ⟨n, hn⟩ (hv1.trans hrv)
        exact ⟨(hv1.trans hrv).symm, by rw [han2]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- `allOf: [s, s]` is annotation-equivalent to `s` (idempotence preserves `AnnotsEvalEquiv`!). -/
theorem SchemaAnnotEquiv.allOf_idem {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaAnnotEquiv spec (.obj { allOf := some [s, s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { allOf := some [s, s] }) (c.enterSubschema reg [] s) s v
  have hc_app : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem0 : SameSemCtx (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["allOf", toString (0 : Nat)] [] s
  have hsem1 : SameSemCtx (c.enterSubschema reg ["allOf", toString (1 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["allOf", toString (1 : Nat)] [] s
  have hannIdem : ∀ a : List Annotation, Annotation.AnnotsEvalEquiv (a ++ a) a := fun a =>
    ⟨fun l i => by simp [Annotation.isItemEvaluatedAt_append],
     fun l p => by simp [Annotation.isPropEvaluatedAt_append]⟩
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_obj_allOf] at hn
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map,
        StepResult.bind] at hn
      cases hs0 : evalFuel reg k (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs0] at hn; cases hn
      | outOfFuel => rw [hs0] at hn; cases hn
      | ok r0 =>
        rw [hs0] at hn; dsimp only at hn
        cases hs1 : evalFuel reg k (c.enterSubschema reg ["allOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs1] at hn; cases hn
        | outOfFuel => rw [hs1] at hn; cases hn
        | ok r1 =>
          rw [hs1] at hn; dsimp only at hn
          obtain ⟨rc, hrc, hv0, han0⟩ := evalFuel_sameSemCtx reg k _ _ s v r0 hsem0 hs0
          obtain ⟨rc', hrc', hv1, han1⟩ := evalFuel_sameSemCtx reg k _ _ s v r1 hsem1 hs1
          have hrcEq : rc = rc' := by rw [hrc] at hrc'; injection hrc'
          subst hrcEq
          have hv01 : r0.valid = r1.valid := hv0.trans hv1.symm
          cases hrv : r0.valid with
          | true =>
            have hrv1 : r1.valid = true := hv01.symm.trans hrv
            simp only [hrv, hrv1, ↓reduceIte, List.nil_append, StepResult.ok.injEq] at hn; subst hn
            exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv0,
              Annotation.AnnotsEvalEquiv.trans (Annotation.AnnotsEvalEquiv.append han0 han1) (hannIdem _)⟩
          | false =>
            have hrv1 : r1.valid = false := hv01.symm.trans hrv
            simp only [hrv, hrv1, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            have hanc : rc.annotations = [] := evaluatesTo_invalid_no_annots ⟨k, hrc⟩ (hv0.symm.trans hrv)
            exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv0, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r0, hr0, hv0, han0⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem0) hn
    obtain ⟨r1, hr1, hv1, han1⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem1) hn
    refine ⟨if o2.valid then EvalOutcome.pass (r0.annotations ++ r1.annotations)
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "allOf", "instance failed allOf", r0.errors ++ r1.errors⟩],
            ⟨n + 1, ?_⟩, ?_⟩
    · rw [evalFuel_obj_allOf]
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map,
        StepResult.bind, hr0, hr1]
      cases hrv : o2.valid with
      | true =>
        have h0 : r0.valid = true := hv0.symm.trans hrv
        have h1 : r1.valid = true := hv1.symm.trans hrv
        simp only [h0, h1, ↓reduceIte, List.nil_append]
      | false =>
        have h0 : r0.valid = false := hv0.symm.trans hrv
        have h1 : r1.valid = false := hv1.symm.trans hrv
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    · cases hrv : o2.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        exact ⟨hrv.symm, Annotation.AnnotsEvalEquiv.trans
          (Annotation.AnnotsEvalEquiv.append (Annotation.AnnotsEvalEquiv.symm han0)
            (Annotation.AnnotsEvalEquiv.symm han1)) (hannIdem _)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        have han2 : o2.annotations = [] := evaluatesTo_invalid_no_annots ⟨n, hn⟩ hrv
        exact ⟨hrv.symm, by rw [han2]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- `anyOf: [s, s]` is annotation-equivalent to `s` (idempotence preserves `AnnotsEvalEquiv`!). -/
theorem SchemaAnnotEquiv.anyOf_idem {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (s : Schema) :
    SchemaAnnotEquiv spec (.obj { anyOf := some [s, s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { anyOf := some [s, s] }) (c.enterSubschema reg [] s) s v
  have hc_app : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem0 : SameSemCtx (c.enterSubschema reg ["anyOf", toString (0 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["anyOf", toString (0 : Nat)] [] s
  have hsem1 : SameSemCtx (c.enterSubschema reg ["anyOf", toString (1 : Nat)] s) (c.enterSubschema reg [] s) :=
    sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["anyOf", toString (1 : Nat)] [] s
  have hannIdem : ∀ a : List Annotation, Annotation.AnnotsEvalEquiv (a ++ a) a := fun a =>
    ⟨fun l i => by simp [Annotation.isItemEvaluatedAt_append],
     fun l p => by simp [Annotation.isPropEvaluatedAt_append]⟩
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [evalFuel_obj_anyOf] at hn
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map,
        StepResult.bind] at hn
      cases hs0 : evalFuel reg k (c.enterSubschema reg ["anyOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs0] at hn; cases hn
      | outOfFuel => rw [hs0] at hn; cases hn
      | ok r0 =>
        rw [hs0] at hn; dsimp only at hn
        cases hs1 : evalFuel reg k (c.enterSubschema reg ["anyOf", toString (1 : Nat)] s) s v with
        | err _ => rw [hs1] at hn; cases hn
        | outOfFuel => rw [hs1] at hn; cases hn
        | ok r1 =>
          rw [hs1] at hn; dsimp only at hn
          obtain ⟨rc, hrc, hv0, han0⟩ := evalFuel_sameSemCtx reg k _ _ s v r0 hsem0 hs0
          obtain ⟨rc', hrc', hv1, han1⟩ := evalFuel_sameSemCtx reg k _ _ s v r1 hsem1 hs1
          have hrcEq : rc = rc' := by rw [hrc] at hrc'; injection hrc'
          subst hrcEq
          have hv01 : r0.valid = r1.valid := hv0.trans hv1.symm
          cases hrv : r0.valid with
          | true =>
            have hrv1 : r1.valid = true := hv01.symm.trans hrv
            simp only [hrv, hrv1, ↓reduceIte, List.nil_append, StepResult.ok.injEq] at hn; subst hn
            exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv0,
              Annotation.AnnotsEvalEquiv.trans (Annotation.AnnotsEvalEquiv.append han0 han1) (hannIdem _)⟩
          | false =>
            have hrv1 : r1.valid = false := hv01.symm.trans hrv
            simp only [hrv, hrv1, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
            have hanc : rc.annotations = [] := evaluatesTo_invalid_no_annots ⟨k, hrc⟩ (hv0.symm.trans hrv)
            exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv0, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r0, hr0, hv0, han0⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem0) hn
    obtain ⟨r1, hr1, hv1, han1⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem1) hn
    refine ⟨if o2.valid then EvalOutcome.pass (r0.annotations ++ r1.annotations)
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "anyOf", "instance did not match any branch in anyOf", r0.errors ++ r1.errors⟩],
            ⟨n + 1, ?_⟩, ?_⟩
    · rw [evalFuel_obj_anyOf]
      simp only [hc_app, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map,
        StepResult.bind, hr0, hr1]
      cases hrv : o2.valid with
      | true =>
        have h0 : r0.valid = true := hv0.symm.trans hrv
        have h1 : r1.valid = true := hv1.symm.trans hrv
        simp only [h0, h1, ↓reduceIte, List.nil_append]
      | false =>
        have h0 : r0.valid = false := hv0.symm.trans hrv
        have h1 : r1.valid = false := hv1.symm.trans hrv
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    · cases hrv : o2.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        exact ⟨hrv.symm, Annotation.AnnotsEvalEquiv.trans
          (Annotation.AnnotsEvalEquiv.append (Annotation.AnnotsEvalEquiv.symm han0)
            (Annotation.AnnotsEvalEquiv.symm han1)) (hannIdem _)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        have han2 : o2.annotations = [] := evaluatesTo_invalid_no_annots ⟨n, hn⟩ hrv
        exact ⟨hrv.symm, by rw [han2]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- Semantic predicate: `s` never emits any evaluation annotations (its surviving annotations are
always evaluation-equivalent to `[]`, so `unevaluatedProperties`/`unevaluatedItems` cannot distinguish
`s` from `not (not s)`). -/
def EmitsNoEvalAnnots (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s : Schema) : Prop :=
  ∀ (instLoc : JsonPointer) (v : Value) (out : EvalOutcome),
    EvaluatesTo reg ((mkScopeCtx instLoc baseUri spec scope).enterSubschema reg [] s) s v out →
    Annotation.AnnotsEvalEquiv out.annotations []

/-- **Double Negation Annotation-Aware Equivalence (`not_not_of_noEvalAnnots`)**:
Whenever `s` emits no evaluation annotations (`EmitsNoEvalAnnots`), `not (not s)` is **fully
annotation-equivalent** to `s` — and therefore, by `SchemaAnnotEquivIn.congr_ctx`, can be safely
simplified even inside `unevaluatedProperties` / `unevaluatedItems` contexts! -/
theorem SchemaAnnotEquivIn.not_not_of_noEvalAnnots {reg : Registry} {baseUri : String}
    {spec : Specification} {scope : DynamicScope} (happ : spec.vocabularies.applicator = true)
    {s : Schema} (hno : EmitsNoEvalAnnots reg baseUri spec scope s) :
    SchemaAnnotEquivIn reg baseUri spec scope
      (.obj { «not» := some (.obj { «not» := some s }) }) s := by
  intro instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { «not» := some (.obj { «not» := some s }) })
    (c.enterSubschema reg [] s) s v
  have hc_app : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem : SameSemCtx
      ((c.enterSubschema reg ["not"] (.obj { «not» := some s })).enterSubschema reg ["not"] s)
      (c.enterSubschema reg [] s) := by
    have h1 : SameSemCtx (c.enterSubschema reg ["not"] (.obj { «not» := some s })) c :=
      sameSemCtx_withPtr c _
    exact sameSemCtx_enterSubschema_kws reg h1 ["not"] [] s
  have hc1_app : (!((c.enterSubschema reg ["not"] (.obj { «not» := some s })).spec.vocabularies.applicator)) = false := by
    simp [EvalCtx.enterSubschema, c, mkScopeCtx, happ]
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      cases k with
      | zero =>
        rw [evalFuel_obj_not] at hn
        simp [hc_app, evalFuel, StepResult.map] at hn
      | succ m =>
        rw [evalFuel_obj_not] at hn
        simp only [hc_app, Bool.false_eq_true, ↓reduceIte] at hn
        rw [evalFuel_obj_not] at hn
        simp only [hc1_app, Bool.false_eq_true, ↓reduceIte, StepResult.map] at hn
        cases hs : evalFuel reg m
            ((c.enterSubschema reg ["not"] (.obj { «not» := some s })).enterSubschema reg ["not"] s) s v with
        | err _ => simp [hs] at hn
        | outOfFuel => simp [hs] at hn
        | ok r1 =>
          simp only [hs] at hn
          obtain ⟨r2, hr2, hv2, _⟩ := evalFuel_sameSemCtx reg m _ _ s v r1 hsem hs
          have hno2 := hno instLoc v r2 ⟨m, hr2⟩
          cases hrv : r1.valid with
          | true =>
            simp only [hrv, ↓reduceIte, EvalOutcome.fail, EvalOutcome.pass,
              Bool.false_eq_true, StepResult.ok.injEq] at hn; subst hn
            exact ⟨r2, ⟨m, hr2⟩, hrv.symm.trans hv2, Annotation.AnnotsEvalEquiv.symm hno2⟩
          | false =>
            simp only [hrv, Bool.false_eq_true, ↓reduceIte, EvalOutcome.pass, EvalOutcome.fail,
              StepResult.ok.injEq] at hn; subst hn
            exact ⟨r2, ⟨m, hr2⟩, hrv.symm.trans hv2, Annotation.AnnotsEvalEquiv.symm hno2⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r1, hr1, hv1, _⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    have hno2 := hno instLoc v o2 ⟨n, hn⟩
    refine ⟨if (if r1.valid then false else true) then
              EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "not",
                "instance unexpectedly matched 'not' subschema", []⟩]
            else EvalOutcome.pass [], ⟨n + 2, ?_⟩, ?_⟩
    · rw [evalFuel_obj_not]; simp only [hc_app, Bool.false_eq_true, ↓reduceIte]
      rw [evalFuel_obj_not]; simp only [hc1_app, Bool.false_eq_true, ↓reduceIte, hr1, StepResult.map]
      cases r1.valid <;> rfl
    · cases hrv : o2.valid with
      | true =>
        have h1 : r1.valid = true := hv1.symm.trans hrv
        simp only [h1, ↓reduceIte, EvalOutcome.pass, Bool.false_eq_true]
        exact ⟨hrv.symm, Annotation.AnnotsEvalEquiv.symm hno2⟩
      | false =>
        have h1 : r1.valid = false := hv1.symm.trans hrv
        simp only [h1, Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        exact ⟨hrv.symm, Annotation.AnnotsEvalEquiv.symm hno2⟩

/-! ### Decidable Syntactic Checker for Evaluation-Annotation-Free Schemas -/

mutual
/-- Decidable syntactic check: returns `true` iff `s` is guaranteed never to emit any property or
item evaluation annotations (all pure validation schemas, `not`, `propertyNames`, metadata, and
boolean/logical combinations thereof). -/
def emitsNoEvalAnnots : Schema → Bool
  | .bool _ => true
  | .obj o => objEmitsNoEvalAnnots o

/-- Structural check that a `SchemaObj` emits no evaluation annotations. -/
def objEmitsNoEvalAnnots : SchemaObj → Bool
  | { ref, dynamicRef, allOf, anyOf, oneOf, «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      unevaluatedItems, unevaluatedProperties, unknown, .. } =>
    ref.isNone && dynamicRef.isNone &&
    prefixItems.isNone && items.isNone && contains.isNone &&
    properties.isNone && patternProperties.isNone && additionalProperties.isNone &&
    unevaluatedItems.isNone && unevaluatedProperties.isNone &&
    unknown.all (fun (k, _) =>
      k != "prefixItems" && k != "items" && k != "contains" && k != "unevaluatedItems" &&
      k != "properties" && k != "patternProperties" && k != "additionalProperties" &&
      k != "unevaluatedProperties") &&
    optListNEA allOf && optListNEA anyOf && optListNEA oneOf &&
    (if «if».isSome then optNEA «if» && optNEA «then» && optNEA «else» else true) &&
    optAssocNEA dependentSchemas

/-- Lift `emitsNoEvalAnnots` to `Option Schema`. -/
def optNEA : Option Schema → Bool
  | none => true
  | some s => emitsNoEvalAnnots s

/-- Lift `emitsNoEvalAnnots` to `List Schema`. -/
def listNEA : List Schema → Bool
  | [] => true
  | s :: rest => emitsNoEvalAnnots s && listNEA rest

/-- Lift `emitsNoEvalAnnots` to `Option (List Schema)`. -/
def optListNEA : Option (List Schema) → Bool
  | none => true
  | some ss => listNEA ss

/-- Lift `emitsNoEvalAnnots` to `List (String × Schema)`. -/
def assocNEA : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => emitsNoEvalAnnots s && assocNEA rest

/-- Lift `emitsNoEvalAnnots` to `Option (List (String × Schema))`. -/
def optAssocNEA : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => assocNEA ps
end

private theorem annot_noEval_of_kw (loc : JsonPointer) (sloc kw : String) (val : Value)
    (h1 : kw ≠ "prefixItems") (h2 : kw ≠ "items") (h3 : kw ≠ "contains") (h4 : kw ≠ "unevaluatedItems")
    (h5 : kw ≠ "properties") (h6 : kw ≠ "patternProperties") (h7 : kw ≠ "additionalProperties")
    (h8 : kw ≠ "unevaluatedProperties") :
    Annotation.AnnotsEvalEquiv [⟨loc, sloc, kw, val⟩] [] := by
  constructor
  · intro l i; simp only [Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false]
    unfold Annotation.evaluatesItemAt; split
    · rfl
    · cases val <;> split <;> simp_all
  · intro l p; simp only [Annotation.isPropEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false]
    unfold Annotation.evaluatesPropAt; split
    · rfl
    · cases val <;> split <;> simp_all

private theorem collectDirectAnnotations_noEval (ctx : EvalCtx) (o : SchemaObj) (v : Value)
    (hunk : o.unknown.all (fun (k, _) =>
      k != "prefixItems" && k != "items" && k != "contains" && k != "unevaluatedItems" &&
      k != "properties" && k != "patternProperties" && k != "additionalProperties" &&
      k != "unevaluatedProperties") = true) :
    Annotation.AnnotsEvalEquiv (collectDirectAnnotations ctx o v) [] := by
  have hnil : ∀ {a b : List Annotation}, Annotation.AnnotsEvalEquiv a [] →
      Annotation.AnnotsEvalEquiv b [] → Annotation.AnnotsEvalEquiv (a ++ b) [] :=
    fun ha hb => Annotation.AnnotsEvalEquiv.append ha hb
  have hkw : ∀ (kw : String) (val : Value),
      kw ≠ "prefixItems" → kw ≠ "items" → kw ≠ "contains" → kw ≠ "unevaluatedItems" →
      kw ≠ "properties" → kw ≠ "patternProperties" → kw ≠ "additionalProperties" →
      kw ≠ "unevaluatedProperties" →
      Annotation.AnnotsEvalEquiv [⟨ctx.instanceLocation, ctx.schemaLocation, kw, val⟩] [] :=
    fun kw val h1 h2 h3 h4 h5 h6 h7 h8 => annot_noEval_of_kw _ _ kw val h1 h2 h3 h4 h5 h6 h7 h8
  unfold collectDirectAnnotations
  apply hnil; apply hnil; apply hnil
  · split
    · exact Annotation.AnnotsEvalEquiv.refl []
    · apply hnil; apply hnil; apply hnil; apply hnil; apply hnil; apply hnil
      · cases o.title with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.description with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.default with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.deprecated with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.readOnly with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.writeOnly with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · cases o.examples with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · split
    · exact Annotation.AnnotsEvalEquiv.refl []
    · cases o.format with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · split
    · exact Annotation.AnnotsEvalEquiv.refl []
    · cases v with
      | str _ =>
        apply hnil; apply hnil
        · cases o.contentEncoding with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases o.contentMediaType with | none => exact Annotation.AnnotsEvalEquiv.refl [] | some _ => exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases o.contentMediaType <;> cases o.contentSchema
          · exact Annotation.AnnotsEvalEquiv.refl []
          · exact Annotation.AnnotsEvalEquiv.refl []
          · exact Annotation.AnnotsEvalEquiv.refl []
          · exact hkw _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | _ => exact Annotation.AnnotsEvalEquiv.refl []
  · have hlist : ∀ (us : List (String × Value)),
        us.all (fun (k, _) =>
          k != "prefixItems" && k != "items" && k != "contains" && k != "unevaluatedItems" &&
          k != "properties" && k != "patternProperties" && k != "additionalProperties" &&
          k != "unevaluatedProperties") = true →
        Annotation.AnnotsEvalEquiv
          (us.map fun (k, val) => ⟨ctx.instanceLocation, ctx.schemaLocation, k, val⟩) [] := by
      intro us
      induction us with
      | nil => intro _; exact Annotation.AnnotsEvalEquiv.refl []
      | cons kv rest ih =>
        intro hu
        rcases kv with ⟨k, val⟩
        simp only [List.all_cons, List.map_cons, Bool.and_eq_true, bne_iff_ne] at hu ⊢
        rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hrest⟩
        exact hnil (hkw k val h1 h2 h3 h4 h5 h6 h7 h8) (ih hrest)
    exact hlist o.unknown hunk

private theorem objEmitsNoEvalAnnots_unfold (o : SchemaObj) :
    objEmitsNoEvalAnnots o =
      (o.ref.isNone && o.dynamicRef.isNone &&
       o.prefixItems.isNone && o.items.isNone && o.contains.isNone &&
       o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
       o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone &&
       o.unknown.all (fun (k, _) =>
         k != "prefixItems" && k != "items" && k != "contains" && k != "unevaluatedItems" &&
         k != "properties" && k != "patternProperties" && k != "additionalProperties" &&
         k != "unevaluatedProperties") &&
       optListNEA o.allOf && optListNEA o.anyOf && optListNEA o.oneOf &&
       (if o.«if».isSome then optNEA o.«if» && optNEA o.«then» && optNEA o.«else» else true) &&
       optAssocNEA o.dependentSchemas) := by
  cases o; rfl

/-- Soundness of `emitsNoEvalAnnots`: any schema passing `emitsNoEvalAnnots s = true` never emits
property or item evaluation annotations in *any* registry, context, or instance. -/
theorem evalFuel_emitsNoEvalAnnots (reg : Registry) :
    ∀ (n : Nat) (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome),
      emitsNoEvalAnnots s = true →
      evalFuel reg n ctx s v = .ok out →
      Annotation.AnnotsEvalEquiv out.annotations [] := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro ctx s v out hnea hok
    cases s with
    | bool b =>
      cases b <;> simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok <;> subst hok <;>
        exact Annotation.AnnotsEvalEquiv.refl []
    | obj o =>
      rw [emitsNoEvalAnnots, objEmitsNoEvalAnnots_unfold] at hnea
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hnea
      rcases hnea with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨href, hdref⟩, hpre⟩, hit⟩, hcont⟩, hprop⟩, hpat⟩, hadd⟩, hui⟩, hup⟩, hunk⟩,
        hall⟩, hany⟩, hone⟩, hite⟩, hdep⟩
      simp only [evalFuel, evalNode] at hok
      cases hb : evalObjBody reg (evalFuel reg k) ctx o v with
      | err _ => simp [hb, StepResult.map] at hok
      | outOfFuel => simp [hb, StepResult.map] at hok
      | ok acc =>
        simp only [hb, StepResult.map, StepResult.ok.injEq] at hok; subst hok
        have hnil : ∀ {a b : List Annotation}, Annotation.AnnotsEvalEquiv a [] →
            Annotation.AnnotsEvalEquiv b [] → Annotation.AnnotsEvalEquiv (a ++ b) [] :=
          fun ha hb => Annotation.AnnotsEvalEquiv.append ha hb
        -- Helper: foldStepIdx / foldStep with invariant `AnnotsEvalEquiv an []`
        have hacc : Annotation.AnnotsEvalEquiv acc.annots [] := by
          unfold evalObjBody at hb
          have hnone_step : ∀ {α : Type} {f : α → StepResult ObjAcc} {r : StepResult α} {a : ObjAcc},
              r.bind f = .ok a → ∃ x, r = .ok x ∧ f x = .ok a := by
            intro _ _ r _ h; cases r with | ok x => exact ⟨x, rfl, h⟩ | _ => cases h
          -- Unpack steps sequentially; ref, dref, pre, items, contains, props, patProps, addProps, ui, up are all `none`!
          have hs_ref : ∀ a, evalRefStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalRefStep; rw [href]; split <;> rfl
          have hs_dref : ∀ a, evalDynamicRefStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalDynamicRefStep; rw [hdref]; split <;> rfl
          have hs_pre : ∀ a, evalPrefixItemsStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalPrefixItemsStep; rw [hpre]; split <;> rfl
          have hs_it : ∀ a, evalItemsStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalItemsStep; rw [hit]; split <;> rfl
          have hs_cont : ∀ a, evalContainsStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalContainsStep; rw [hcont]; split <;> rfl
          have hs_prop : ∀ a, evalPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalPropertiesStep; rw [hprop]; split <;> rfl
          have hs_pat : ∀ a, evalPatternPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalPatternPropertiesStep; rw [hpat]; split <;> rfl
          have hs_add : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalAdditionalPropertiesStep; rw [hadd]; split <;> rfl
          have hs_ui : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalUnevaluatedItemsStep; rw [hui]; split <;> rfl
          have hs_up : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx o v a = .ok a := by
            intro a; unfold evalUnevaluatedPropertiesStep; rw [hup]; split <;> rfl
          simp only [hs_ref, hs_dref, StepResult.bind] at hb
          obtain ⟨a3, h3, hb⟩ := hnone_step hb
          obtain ⟨a4, h4, hb⟩ := hnone_step hb
          obtain ⟨a5, h5, hb⟩ := hnone_step hb
          obtain ⟨a6, h6, hb⟩ := hnone_step hb
          obtain ⟨a7, h7, hb⟩ := hnone_step hb
          obtain ⟨a8, h8, hb⟩ := hnone_step hb
          simp only [hs_pre, hs_it, hs_cont, hs_prop, hs_pat, hs_add] at hb
          obtain ⟨a15, h15, hb⟩ := hnone_step hb
          simp only [hs_ui, hs_up, StepResult.ok.injEq] at hb
          subst hb
          -- Prove each remaining step preserves `AnnotsEvalEquiv a.annots []`
          have hp_list : ∀ (kw : String) (ss : List Schema) (hss : listNEA ss = true)
              (a a' : ObjAcc) (ha : Annotation.AnnotsEvalEquiv a.annots [])
              {σ : Type} (init : σ) (getAn : σ → List Annotation) (hinit : Annotation.AnnotsEvalEquiv (getAn init) [])
              (upd : σ → EvalOutcome → σ)
              (hupd : ∀ st r, Annotation.AnnotsEvalEquiv (getAn st) [] →
                Annotation.AnnotsEvalEquiv r.annotations [] → Annotation.AnnotsEvalEquiv (getAn (upd st r)) [])
              (fin : σ → ObjAcc)
              (hfin : ∀ st, Annotation.AnnotsEvalEquiv (getAn st) [] → Annotation.AnnotsEvalEquiv (fin st).annots []),
              (foldStepIdx (fun st i sub =>
                (evalFuel reg k (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
                0 init ss).map fin = .ok a' →
              Annotation.AnnotsEvalEquiv a'.annots [] := by
            intro kw ss hss a a' _ σ init getAn hinit upd hupd fin hfin hmap
            obtain ⟨stf, hfl, hstfEq⟩ := stepResult_map_ok_annot hmap
            rw [← hstfEq]
            apply hfin stf
            have hloop : ∀ (xs : List Schema) (idx : Nat) (st st' : σ),
                listNEA xs = true → Annotation.AnnotsEvalEquiv (getAn st) [] →
                foldStepIdx (fun s i sub =>
                  (evalFuel reg k (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd s))
                  idx st xs = .ok st' →
                Annotation.AnnotsEvalEquiv (getAn st') [] := by
              intro xs
              induction xs with
              | nil => intro _ st st' _ hs h; simp [foldStepIdx] at h; subst h; exact hs
              | cons x rest ihr =>
                intro idx st st' hx hs h
                simp only [listNEA, Bool.and_eq_true] at hx
                simp only [foldStepIdx] at h
                cases he : evalFuel reg k (ctx.enterSubschema reg [kw, toString idx] x) x v with
                | err _ => rw [he] at h; cases h
                | outOfFuel => rw [he] at h; cases h
                | ok rx =>
                  rw [he] at h; simp only [StepResult.map, StepResult.bind] at h
                  exact ihr (idx + 1) _ st' hx.2 (hupd st rx hs (ih _ x v rx hx.1 he)) h
            exact hloop ss 0 init stf hss hinit hfl
          let valErrs := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
          let initAcc : ObjAcc := { valid := valErrs.isEmpty, annots := [], errors := valErrs }
          have ha3 : Annotation.AnnotsEvalEquiv a3.annots [] := by
            unfold evalAllOfStep at h3
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h3; subst h3; exact Annotation.AnnotsEvalEquiv.refl []
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h3
              cases ho : o.allOf with
              | none => rw [ho] at h3; simp at h3; subst h3; exact Annotation.AnnotsEvalEquiv.refl []
              | some ss =>
                rw [ho] at h3 hall; rw [optListNEA.eq_def] at hall
                exact hp_list "allOf" ss hall initAcc a3 (Annotation.AnnotsEvalEquiv.refl [])
                  (true, [], []) (fun s => s.2.1) (Annotation.AnnotsEvalEquiv.refl [])
                  (fun (ok, an, er) r => if r.valid then (ok, an ++ r.annotations, er) else (false, an, er ++ r.errors))
                  (fun ⟨_, an, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact hnil hs hr)
                  (fun (ok, an, er) => if ok then initAcc.addAnnots an else initAcc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "allOf", "instance failed allOf", er⟩)
                  (fun ⟨ok, an, _⟩ hs => by dsimp only at hs ⊢; cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]; exact Annotation.AnnotsEvalEquiv.refl []; exact hs)
                  h3
          have ha4 : Annotation.AnnotsEvalEquiv a4.annots [] := by
            unfold evalAnyOfStep at h4
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h4; subst h4; exact ha3
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h4
              cases ho : o.anyOf with
              | none => rw [ho] at h4; simp at h4; subst h4; exact ha3
              | some ss =>
                rw [ho] at h4 hany; rw [optListNEA.eq_def] at hany
                exact hp_list "anyOf" ss hany a3 a4 ha3
                  (false, [], []) (fun s => s.2.1) (Annotation.AnnotsEvalEquiv.refl [])
                  (fun (ok, an, er) r => if r.valid then (true, an ++ r.annotations, er) else (ok, an, er ++ r.errors))
                  (fun ⟨_, an, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact hnil hs hr)
                  (fun (ok, an, er) => if ok then a3.addAnnots an else a3.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "anyOf", "instance did not match any branch in anyOf", er⟩)
                  (fun ⟨ok, an, _⟩ hs => by dsimp only at hs ⊢; cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]; exact ha3; exact hnil ha3 hs)
                  h4
          have ha5 : Annotation.AnnotsEvalEquiv a5.annots [] := by
            unfold evalOneOfStep at h5
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h5; subst h5; exact ha4
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h5
              cases ho : o.oneOf with
              | none => rw [ho] at h5; simp at h5; subst h5; exact ha4
              | some ss =>
                rw [ho] at h5 hone; rw [optListNEA.eq_def] at hone
                exact hp_list "oneOf" ss hone a4 a5 ha4
                  (0, [], []) (fun s => s.2.1) (Annotation.AnnotsEvalEquiv.refl [])
                  (fun (cnt, an, er) r => if r.valid then (cnt + 1, an ++ r.annotations, er) else (cnt, an, er ++ r.errors))
                  (fun ⟨_, an, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact hnil hs hr)
                  (fun (cnt, an, er) => if cnt == 1 then a4.addAnnots an else a4.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "oneOf", s!"expected exactly 1 matching branch in oneOf, got {cnt}", er⟩)
                  (fun ⟨cnt, an, _⟩ hs => by dsimp only at hs ⊢; split; exact hnil ha4 hs; exact ha4)
                  h5
          have ha6 : Annotation.AnnotsEvalEquiv a6.annots [] := by
            unfold evalNotStep at h6
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h6; subst h6; exact ha5
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h6
              cases ho : o.«not» with
              | none => rw [ho] at h6; simp at h6; subst h6; exact ha5
              | some ns =>
                rw [ho] at h6; dsimp only at h6
                obtain ⟨r, _, hreq⟩ := stepResult_map_ok_annot h6
                rw [← hreq]; cases r.valid <;> simp [ObjAcc.addError, ha5]
          have ha7 : Annotation.AnnotsEvalEquiv a7.annots [] := by
            unfold evalIfThenElseStep at h7
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h7; subst h7; exact ha6
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h7
              cases ho : o.«if» with
              | none => rw [ho] at h7; simp at h7; subst h7; exact ha6
              | some ifS =>
                rw [ho] at h7 hite
                simp only [Option.isSome_some, ↓reduceIte, Bool.and_eq_true] at hite
                rcases hite with ⟨⟨hif, hth⟩, hel⟩
                rw [optNEA.eq_def] at hif; dsimp only at h7
                cases he : evalFuel reg k (ctx.enterSubschema reg ["if"] ifS) ifS v with
                | err _ => rw [he] at h7; cases h7
                | outOfFuel => rw [he] at h7; cases h7
                | ok rif =>
                  rw [he] at h7; dsimp only [StepResult.bind] at h7
                  have hifA := ih _ ifS v rif hif he
                  cases hrv : rif.valid with
                  | true =>
                    simp only [hrv, ↓reduceIte] at h7
                    have ha6' : Annotation.AnnotsEvalEquiv (a6.addAnnots rif.annotations).annots [] := hnil ha6 hifA
                    cases hthO : o.«then» with
                    | none => rw [hthO] at h7; simp at h7; subst h7; exact ha6'
                    | some thS =>
                      rw [hthO] at h7 hth; rw [optNEA.eq_def] at hth; dsimp only at h7
                      obtain ⟨rth, ht, htheq⟩ := stepResult_map_ok_annot h7
                      rw [← htheq]; unfold ObjAcc.mergeOutcome
                      cases rth.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                      · exact ha6'
                      · exact hnil ha6' (ih _ thS v rth hth ht)
                  | false =>
                    simp only [hrv, Bool.false_eq_true, ↓reduceIte] at h7
                    cases helO : o.«else» with
                    | none => rw [helO] at h7; simp at h7; subst h7; exact ha6
                    | some elS =>
                      rw [helO] at h7 hel; rw [optNEA.eq_def] at hel; dsimp only at h7
                      obtain ⟨rel, he2, heleq⟩ := stepResult_map_ok_annot h7
                      rw [← heleq]; unfold ObjAcc.mergeOutcome
                      cases rel.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                      · exact ha6
                      · exact hnil ha6 (ih _ elS v rel hel he2)
          have ha8 : Annotation.AnnotsEvalEquiv a8.annots [] := by
            unfold evalDependentSchemasStep at h8
            by_cases hca : (!ctx.spec.vocabularies.applicator) = true
            · simp [hca] at h8; subst h8; exact ha7
            · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h8
              cases hdo : o.dependentSchemas with
              | none => rw [hdo] at h8; simp at h8; subst h8; exact ha7
              | some deps =>
                rw [hdo] at h8 hdep; rw [optAssocNEA.eq_def] at hdep
                cases v with
                | obj fs =>
                  dsimp only at h8
                  obtain ⟨stf, hfl, hstfeq⟩ := stepResult_map_ok_annot h8
                  rw [← hstfeq]
                  have hloop : ∀ (ps : List (String × Schema)) (st st' : Bool × List Annotation × List ValidationError),
                      assocNEA ps = true → Annotation.AnnotsEvalEquiv st.2.1 [] →
                      foldStep (fun (ok, an, er) (prop, sub) =>
                        if (Value.lookupField fs prop).isSome then
                          (evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                            if res.valid then (ok, an ++ res.annotations, er)
                            else (false, an, er ++ res.errors)
                        else .ok (ok, an, er)) st ps = .ok st' →
                      Annotation.AnnotsEvalEquiv st'.2.1 [] := by
                    intro ps
                    induction ps with
                    | nil => intro st st' _ hs h; simp [foldStep] at h; subst h; exact hs
                    | cons p rest ihr =>
                      intro st st' hp hs h
                      rcases p with ⟨prop, sub⟩
                      simp only [assocNEA, Bool.and_eq_true] at hp
                      simp only [foldStep] at h
                      by_cases hlu : (Value.lookupField fs prop).isSome = true
                      · simp only [hlu, ↓reduceIte] at h
                        cases he : evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs) with
                        | err _ => rw [he] at h; cases h
                        | outOfFuel => rw [he] at h; cases h
                        | ok r =>
                          rw [he] at h; simp only [StepResult.map, StepResult.bind] at h
                          have hr := ih _ sub (.obj fs) r hp.1 he
                          rcases st with ⟨ok, an, er⟩; dsimp only at hs h
                          cases hrv : r.valid with
                          | true => simp only [hrv, ↓reduceIte] at h; exact ihr _ st' hp.2 (hnil hs hr) h
                          | false => simp only [hrv, Bool.false_eq_true, ↓reduceIte] at h; exact ihr _ st' hp.2 hs h
                      · simp only [hlu, StepResult.bind] at h
                        exact ihr st st' hp.2 hs h
                  have hstf := hloop deps (true, [], []) stf hdep (Annotation.AnnotsEvalEquiv.refl []) hfl
                  rcases stf with ⟨ok, an, er⟩; dsimp only at hstf ⊢
                  cases ok <;> simp only [↓reduceIte, Bool.false_eq_true, ObjAcc.addAnnots]
                  · exact ha7
                  · exact hnil ha7 hstf
                | null | bool _ | num _ | str _ | arr _ =>
                  simp only [StepResult.ok.injEq] at h8; subst h8; exact ha7
          -- Step 15: propertyNames never modifies annotations!
          unfold evalPropertyNamesStep at h15
          by_cases hca : (!ctx.spec.vocabularies.applicator) = true
          · simp [hca] at h15; subst h15; exact ha8
          · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h15
            cases hpo : o.propertyNames with
            | none => rw [hpo] at h15; simp at h15; subst h15; exact ha8
            | some pnS =>
              rw [hpo] at h15
              cases v with
              | obj fs =>
                dsimp only at h15
                obtain ⟨st, _, hsteq⟩ := stepResult_map_ok_annot h15
                rw [← hsteq]
                rcases st with ⟨okPn, _⟩; cases okPn <;> simp [ha8]
              | null | bool _ | num _ | str _ | arr _ =>
                dsimp only at h15; simp only [StepResult.ok.injEq] at h15; subst h15; exact ha8
        cases acc.valid with
        | true =>
          simp only [↓reduceIte]
          exact hnil hacc (collectDirectAnnotations_noEval ctx o v hunk)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Annotation.AnnotsEvalEquiv.refl []

/-- **Headline Double-Negation Congruence Corollary (`SchemaAnnotEquiv.not_not_of_emitsNoEvalAnnots`)**:
For *every* schema `s` passing the decidable check `emitsNoEvalAnnots s = true` (e.g., `{"type": "integer"}`,
numeric/string/array/object validations, `not`, `propertyNames`, metadata, and combinations thereof),
`{"not": {"not": s}}` is **fully annotation-equivalent** to `s` under any dialect with the applicator
vocabulary — and therefore safely replaceable inside **any** `SchemaCtx`, including
`unevaluatedProperties: false` and `unevaluatedItems: false`! -/
theorem SchemaAnnotEquiv.not_not_of_emitsNoEvalAnnots {spec : Specification}
    (happ : spec.vocabularies.applicator = true) {s : Schema} (hnea : emitsNoEvalAnnots s = true) :
    SchemaAnnotEquiv spec (.obj { «not» := some (.obj { «not» := some s }) }) s :=
  fun reg _baseUri _scope =>
    SchemaAnnotEquivIn.not_not_of_noEvalAnnots happ fun _ _ out ⟨n, hn⟩ =>
      evalFuel_emitsNoEvalAnnots reg n _ s _ out hnea hn

/-! ### Additional Basic Annotation-Preserving Algebraic Identities -/

/-- `{}` is unconditionally annotation-equivalent to `true` across all dialects and registries. -/
theorem SchemaAnnotEquivAll.emptyObj_equiv_true :
    SchemaAnnotEquivAll (.obj {}) (.bool true) := by
  intro reg baseUri spec scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj {}) c (.bool true) v
  have he : ∀ n, evalFuel reg (n + 1) c (.obj {}) v = .ok (EvalOutcome.pass []) := by
    intro n
    have hval := collectValidationErrors_empty c.instanceLocation c.schemaLocation c.spec.vocabularies v
    have hdir := collectDirectAnnotations_empty c v
    simp only [evalFuel, evalNode, evalObjBody, hval, hdir, evalRefStep, evalDynamicRefStep,
      evalAllOfStep, evalAnyOfStep, evalOneOfStep, evalNotStep, evalIfThenElseStep,
      evalDependentSchemasStep, evalPrefixItemsStep, evalItemsStep, evalContainsStep,
      evalPropertiesStep, evalPatternPropertiesStep, evalAdditionalPropertiesStep,
      evalPropertyNamesStep, evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep]
    cases c.spec.vocabularies.core <;> cases c.spec.vocabularies.applicator <;>
      cases c.spec.vocabularies.unevaluated <;> rfl
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      rw [he k, StepResult.ok.injEq] at hn; subst hn
      exact ⟨EvalOutcome.pass [], ⟨1, rfl⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      simp only [evalFuel, evalNode, StepResult.ok.injEq] at hn; subst hn
      exact ⟨EvalOutcome.pass [], ⟨1, he 0⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"allOf": []}` is unconditionally annotation-equivalent to `true`. -/
theorem SchemaAnnotEquivAll.allOf_nil :
    SchemaAnnotEquivAll (.obj { allOf := some [] }) (.bool true) := by
  intro reg baseUri spec scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { allOf := some [] }) c (.bool true) v
  have he : ∀ n, evalFuel reg (n + 1) c (.obj { allOf := some [] }) v = .ok (EvalOutcome.pass []) := by
    intro n; rw [evalFuel_obj_allOf]; cases c.spec.vocabularies.applicator <;> rfl
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      rw [he k, StepResult.ok.injEq] at hn; subst hn
      exact ⟨EvalOutcome.pass [], ⟨1, rfl⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      simp only [evalFuel, evalNode, StepResult.ok.injEq] at hn; subst hn
      exact ⟨EvalOutcome.pass [], ⟨1, he 0⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"anyOf": []}` is annotation-equivalent to `false` under any dialect with `applicator = true`. -/
theorem SchemaAnnotEquiv.anyOf_nil {spec : Specification} (happ : spec.vocabularies.applicator = true) :
    SchemaAnnotEquiv spec (.obj { anyOf := some [] }) (.bool false) := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { anyOf := some [] }) c (.bool false) v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have he : ∀ n, evalFuel reg (n + 1) c (.obj { anyOf := some [] }) v =
      .ok (EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "anyOf", "instance did not match any branch in anyOf", []⟩]) := by
    intro n; rw [evalFuel_obj_anyOf]; simp [hca, foldStepIdx, StepResult.map]
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      rw [he k, StepResult.ok.injEq] at hn; subst hn
      exact ⟨_, ⟨1, rfl⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      simp only [evalFuel, evalNode, StepResult.ok.injEq] at hn; subst hn
      exact ⟨_, ⟨1, he 0⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"not": true}` is annotation-equivalent to `false` under any dialect with `applicator = true`. -/
theorem SchemaAnnotEquiv.not_true {spec : Specification} (happ : spec.vocabularies.applicator = true) :
    SchemaAnnotEquiv spec (.obj { «not» := some (.bool true) }) (.bool false) := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { «not» := some (.bool true) }) c (.bool false) v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have he : ∀ n, evalFuel reg (n + 2) c (.obj { «not» := some (.bool true) }) v =
      .ok (EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "not", "instance unexpectedly matched 'not' subschema", []⟩]) := by
    intro n; rw [evalFuel_obj_not]; simp [hca, evalFuel, evalNode, StepResult.map, EvalOutcome.pass]
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      cases k with
      | zero => rw [evalFuel_obj_not] at hn; simp [hca, evalFuel, StepResult.map] at hn
      | succ m =>
        rw [he m, StepResult.ok.injEq] at hn; subst hn
        exact ⟨_, ⟨1, rfl⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      simp only [evalFuel, evalNode, StepResult.ok.injEq] at hn; subst hn
      exact ⟨_, ⟨2, he 0⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"not": false}` is annotation-equivalent to `true` under any dialect with `applicator = true`. -/
theorem SchemaAnnotEquiv.not_false {spec : Specification} (happ : spec.vocabularies.applicator = true) :
    SchemaAnnotEquiv spec (.obj { «not» := some (.bool false) }) (.bool true) := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { «not» := some (.bool false) }) c (.bool true) v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have he : ∀ n, evalFuel reg (n + 2) c (.obj { «not» := some (.bool false) }) v =
      .ok (EvalOutcome.pass []) := by
    intro n; rw [evalFuel_obj_not]; simp [hca, evalFuel, evalNode, StepResult.map, EvalOutcome.fail]
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      cases k with
      | zero => rw [evalFuel_obj_not] at hn; simp [hca, evalFuel, StepResult.map] at hn
      | succ m =>
        rw [he m, StepResult.ok.injEq] at hn; subst hn
        exact ⟨_, ⟨1, rfl⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      simp only [evalFuel, evalNode, StepResult.ok.injEq] at hn; subst hn
      exact ⟨_, ⟨2, he 0⟩, rfl, Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"allOf": [s]}` is annotation-equivalent to `s` under any dialect with `applicator = true`
(for ALL schemas `s`, even with `$id`, `$ref`, or `unevaluated*`!). -/
theorem SchemaAnnotEquiv.allOf_singleton {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (s : Schema) :
    SchemaAnnotEquiv spec (.obj { allOf := some [s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { allOf := some [s] }) (c.enterSubschema reg [] s) s v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["allOf", toString (0 : Nat)] [] s
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      rw [evalFuel_obj_allOf] at hn
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind] at hn
      cases hs : evalFuel reg k (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs] at hn; cases hn
      | outOfFuel => rw [hs] at hn; cases hn
      | ok r =>
        rw [hs] at hn; dsimp only at hn
        obtain ⟨rc, hrc, hv, han⟩ := evalFuel_sameSemCtx reg k _ _ s v r hsem hs
        cases hrv : r.valid with
        | true =>
          simp only [hrv, ↓reduceIte, List.nil_append, StepResult.ok.injEq] at hn; subst hn
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, han⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
          have hanc := evaluatesTo_invalid_no_annots ⟨k, hrc⟩ (hv.symm.trans hrv)
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r, hr, hv, han⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    refine ⟨if r.valid then EvalOutcome.pass r.annotations
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "allOf", "instance failed allOf", r.errors⟩],
            ⟨n + 1, ?_⟩, ?_⟩
    · rw [evalFuel_obj_allOf]
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind, hr]
      cases r.valid <;> simp
    · cases hrv : r.valid with
      | true => exact ⟨hrv.symm.trans hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩
      | false =>
        have hanc := evaluatesTo_invalid_no_annots ⟨n, hn⟩ (hv.trans hrv)
        exact ⟨hrv.symm.trans hv.symm, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"anyOf": [s]}` is annotation-equivalent to `s` under any dialect with `applicator = true`! -/
theorem SchemaAnnotEquiv.anyOf_singleton {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (s : Schema) :
    SchemaAnnotEquiv spec (.obj { anyOf := some [s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { anyOf := some [s] }) (c.enterSubschema reg [] s) s v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["anyOf", toString (0 : Nat)] [] s
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      rw [evalFuel_obj_anyOf] at hn
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind] at hn
      cases hs : evalFuel reg k (c.enterSubschema reg ["anyOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs] at hn; cases hn
      | outOfFuel => rw [hs] at hn; cases hn
      | ok r =>
        rw [hs] at hn; dsimp only at hn
        obtain ⟨rc, hrc, hv, han⟩ := evalFuel_sameSemCtx reg k _ _ s v r hsem hs
        cases hrv : r.valid with
        | true =>
          simp only [hrv, ↓reduceIte, List.nil_append, StepResult.ok.injEq] at hn; subst hn
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, han⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
          have hanc := evaluatesTo_invalid_no_annots ⟨k, hrc⟩ (hv.symm.trans hrv)
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r, hr, hv, han⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    refine ⟨if r.valid then EvalOutcome.pass r.annotations
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "anyOf", "instance did not match any branch in anyOf", r.errors⟩],
            ⟨n + 1, ?_⟩, ?_⟩
    · rw [evalFuel_obj_anyOf]
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind, hr]
      cases r.valid <;> simp
    · cases hrv : r.valid with
      | true => exact ⟨hrv.symm.trans hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩
      | false =>
        have hanc := evaluatesTo_invalid_no_annots ⟨n, hn⟩ (hv.trans hrv)
        exact ⟨hrv.symm.trans hv.symm, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩

/-- `{"oneOf": [s]}` is annotation-equivalent to `s` under any dialect with `applicator = true`! -/
theorem SchemaAnnotEquiv.oneOf_singleton {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (s : Schema) :
    SchemaAnnotEquiv spec (.obj { oneOf := some [s] }) s := by
  intro reg baseUri scope instLoc v
  let c := mkScopeCtx instLoc baseUri spec scope
  change OutcomesAgree reg c (.obj { oneOf := some [s] }) (c.enterSubschema reg [] s) s v
  have hca : (!c.spec.vocabularies.applicator) = false := by simp [c, mkScopeCtx, happ]
  have hsem := sameSemCtx_enterSubschema_kws reg (sameSemCtx_refl c) ["oneOf", toString (0 : Nat)] [] s
  constructor
  · rintro o1 ⟨n, hn⟩
    cases n with | zero => cases hn | succ k =>
      rw [evalFuel_obj_oneOf] at hn
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind] at hn
      cases hs : evalFuel reg k (c.enterSubschema reg ["oneOf", toString (0 : Nat)] s) s v with
      | err _ => rw [hs] at hn; cases hn
      | outOfFuel => rw [hs] at hn; cases hn
      | ok r =>
        rw [hs] at hn; dsimp only at hn
        obtain ⟨rc, hrc, hv, han⟩ := evalFuel_sameSemCtx reg k _ _ s v r hsem hs
        cases hrv : r.valid with
        | true =>
          simp only [hrv, ↓reduceIte, List.nil_append, StepResult.ok.injEq] at hn; subst hn
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, han⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte, StepResult.ok.injEq] at hn; subst hn
          have hanc := evaluatesTo_invalid_no_annots ⟨k, hrc⟩ (hv.symm.trans hrv)
          exact ⟨rc, ⟨k, hrc⟩, hrv.symm.trans hv, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩
  · rintro o2 ⟨n, hn⟩
    obtain ⟨r, hr, hv, han⟩ := evalFuel_sameSemCtx reg n _ _ s v o2 (sameSemCtx_symm hsem) hn
    refine ⟨if r.valid then EvalOutcome.pass r.annotations
            else EvalOutcome.fail [⟨c.instanceLocation, c.schemaLocation, "oneOf", s!"expected exactly 1 matching branch in oneOf, got {0}", r.errors⟩],
            ⟨n + 1, ?_⟩, ?_⟩
    · rw [evalFuel_obj_oneOf]
      simp only [hca, Bool.false_eq_true, ↓reduceIte, foldStepIdx, StepResult.map, StepResult.bind, hr]
      cases r.valid <;> simp
    · cases hrv : r.valid with
      | true => exact ⟨hrv.symm.trans hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩
      | false =>
        have hanc := evaluatesTo_invalid_no_annots ⟨n, hn⟩ (hv.trans hrv)
        exact ⟨hrv.symm.trans hv.symm, by rw [hanc]; exact Annotation.AnnotsEvalEquiv.refl []⟩

end Jsonschema.Spec
