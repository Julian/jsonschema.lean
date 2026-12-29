module

public import JsonschemaInterop.Theory.AnnotEquiv

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Full Abstraction of JSON Schema Contextual Equivalence

This module establishes the **exact full abstraction characterization** of contextual equivalence
across all 17 subschema-bearing keywords (including `unevaluatedProperties` and `unevaluatedItems`):

1. **Instance-Location Prefix & Shift-Irrelevance** (`evalFuel_annots_prefix`,
   `evalFuel_instanceLocation_shift`): every annotation emitted by `evalFuel` lies at or beneath
   `ctx.instanceLocation`, and shifting `ctx.instanceLocation` preserves exact fuel, validity,
   and shifted evaluation annotations.
2. **Standard-Schema Item-Annotation Shape** (`evalFuel_std_items_shape`): for any standard
   (non-spoofed) JSON Schema and registry, the set of evaluated indices on a well-formed array
   `xs` is always a union of a downward-closed prefix and a `Value.eqv`-closed element predicate
   (`ItemsPrefixOrEqv`).
3. **Unrestricted Full Abstraction** (`localExactObsEquiv_iff_unrestrictedCtxEquiv`):
   over all 17-keyword `SchemaCtx`s (including arbitrary `SchemaObj.unknown`), contextual
   equivalence coincides *exactly* with `LocalExactObsEquiv` (identical termination & validity,
   identical root property-evaluation on present keys, identical root item-evaluation on in-bounds
   indices — completely ignoring descendant annotations).
4. **Standard JSON Schema Full Abstraction** (`localObsEquiv_iff_stdCtxEquiv`):
   over all standard (`NoSpoofedUnknown`) 17-keyword `SchemaCtx`s and well-formed JSON values,
   contextual equivalence coincides *exactly* with `LocalObsEquiv` (replacing exact index
   evaluation by `CoversEqvSuffix` — capturing why duplicate array elements cannot be separated
   by `prefixItems` + `contains` + `unevaluatedItems`).
5. **Formal Strictness Hierarchy**:
   `SchemaAnnotEquiv ⊊ LocalExactObsEquiv = UnrestrictedCtxEquiv ⊊ LocalObsEquiv = StdCtxEquiv ⊊ ValidEquiv`,
   with concrete machine-checked separating schemas for every strict inclusion.
-/

/-! ### Part 1: Pointer Prefix & Instance-Location Shift Irrelevance -/

/-- `p` is a token-list prefix of `q` (every annotation emitted beneath `p` satisfies `ptrPrefix p`). -/
def ptrPrefix (p q : JsonPointer) : Prop :=
  ∃ suf : List String, q.tokens = p.tokens ++ suf

theorem ptrPrefix_refl (p : JsonPointer) : ptrPrefix p p :=
  ⟨[], by simp⟩

theorem ptrPrefix_trans {p q r : JsonPointer} (h1 : ptrPrefix p q) (h2 : ptrPrefix q r) :
    ptrPrefix p r := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

theorem ptrPrefix_push (p : JsonPointer) (tok : String) : ptrPrefix p (p.push tok) :=
  ⟨[tok], rfl⟩

theorem ptrPrefix_pushIndex (p : JsonPointer) (idx : Nat) : ptrPrefix p (p.pushIndex idx) :=
  ptrPrefix_push p (toString idx)

theorem ptrPrefix_push_ne {p q : JsonPointer} {tok : String} (h : ptrPrefix (p.push tok) q) :
    q ≠ p := by
  rcases h with ⟨suf, hs⟩
  intro heq
  subst heq
  have hlen := congrArg List.length hs
  simp [JsonPointer.push] at hlen

theorem isItemEvaluatedAt_false_of_ne {an : List Annotation} {loc : JsonPointer}
    (hne : ∀ a ∈ an, a.instanceLocation ≠ loc) (idx : Nat) :
    Annotation.isItemEvaluatedAt an loc idx = false := by
  induction an with
  | nil => rfl
  | cons a rest ih =>
    simp only [Annotation.isItemEvaluatedAt, List.any_cons, Bool.or_eq_false_iff]
    refine ⟨?_, ih (fun b hb => hne b (List.mem_cons_of_mem _ hb))⟩
    have ha : a.instanceLocation ≠ loc := hne a List.mem_cons_self
    unfold Annotation.evaluatesItemAt
    simp [ha]

theorem isPropEvaluatedAt_false_of_ne {an : List Annotation} {loc : JsonPointer}
    (hne : ∀ a ∈ an, a.instanceLocation ≠ loc) (prop : String) :
    Annotation.isPropEvaluatedAt an loc prop = false := by
  induction an with
  | nil => rfl
  | cons a rest ih =>
    simp only [Annotation.isPropEvaluatedAt, List.any_cons, Bool.or_eq_false_iff]
    refine ⟨?_, ih (fun b hb => hne b (List.mem_cons_of_mem _ hb))⟩
    have ha : a.instanceLocation ≠ loc := hne a List.mem_cons_self
    unfold Annotation.evaluatesPropAt
    simp [ha]

private theorem stepResult_bind_ok_fa {α β : Type} {r : StepResult α} {f : α → StepResult β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem stepResult_map_ok_fa {α β : Type} {r : StepResult α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp only [StepResult.map, StepResult.ok.injEq] at h; exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem enterSubschema_instanceLocation (ctx : EvalCtx) (reg : Registry)
    (kws : List String) (sub : Schema) :
    (ctx.enterSubschema reg kws sub).instanceLocation = ctx.instanceLocation := by
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => rfl
  | obj o =>
    dsimp only
    cases o.id with
    | none => rfl
    | some idStr =>
      dsimp only
      split <;> rfl

private theorem collectDirectAnnotations_loc (ctx : EvalCtx) (o : SchemaObj) (v : Value) :
    ∀ a ∈ collectDirectAnnotations ctx o v, a.instanceLocation = ctx.instanceLocation := by
  unfold collectDirectAnnotations
  dsimp only
  have happ : ∀ {l1 l2 : List Annotation},
      (∀ a ∈ l1, a.instanceLocation = ctx.instanceLocation) →
      (∀ a ∈ l2, a.instanceLocation = ctx.instanceLocation) →
      ∀ a ∈ l1 ++ l2, a.instanceLocation = ctx.instanceLocation := by
    intro l1 l2 h1 h2 a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact h1 a hm
    · exact h2 a hm
  have hsing : ∀ (kw : String) (val : Value) (a : Annotation),
      a ∈ [({ instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
              keyword := kw, value := val } : Annotation)] →
      a.instanceLocation = ctx.instanceLocation := by
    intro kw val a ha; simp only [List.mem_singleton] at ha; subst ha; rfl
  refine happ (happ (happ ?_ ?_) ?_) ?_
  · split
    · intro a ha; cases ha
    · refine happ (happ (happ (happ (happ (happ ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · cases o.title with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.description with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.default with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.deprecated with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.readOnly with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.writeOnly with | none => intro a ha; cases ha | some _ => exact hsing _ _
      · cases o.examples with | none => intro a ha; cases ha | some _ => exact hsing _ _
  · split
    · intro a ha; cases ha
    · cases o.format with | none => intro a ha; cases ha | some _ => exact hsing _ _
  · split
    · intro a ha; cases ha
    · cases v with
      | str _ =>
        refine happ (happ ?_ ?_) ?_
        · cases o.contentEncoding with | none => intro a ha; cases ha | some _ => exact hsing _ _
        · cases o.contentMediaType with | none => intro a ha; cases ha | some _ => exact hsing _ _
        · cases o.contentMediaType <;> cases o.contentSchema <;> intro a ha
          · cases ha
          · cases ha
          · cases ha
          · simp only [List.mem_singleton] at ha; subst ha; rfl
      | _ => intro a ha; cases ha
  · intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨⟨_, _⟩, _, rfl⟩
    rfl

private theorem foldStep_inv {α σ : Type} {f : σ → α → StepResult σ} {P : σ → Prop}
    (hf : ∀ s x s', P s → f s x = .ok s' → P s') :
    ∀ (xs : List α) (s s' : σ), P s → foldStep f s xs = .ok s' → P s' := by
  intro xs
  induction xs with
  | nil => intro s s' hs h; cases h; exact hs
  | cons x rest ih =>
    intro s s' hs h
    simp only [foldStep] at h
    rcases stepResult_bind_ok_fa h with ⟨mid, hm, hrest⟩
    exact ih mid s' (hf s x mid hs hm) hrest

private theorem foldStepIdx_inv {α σ : Type} {f : σ → Nat → α → StepResult σ} {P : σ → Prop}
    (hf : ∀ s i x s', P s → f s i x = .ok s' → P s') :
    ∀ (xs : List α) (idx : Nat) (s s' : σ), P s → foldStepIdx f idx s xs = .ok s' → P s' := by
  intro xs
  induction xs with
  | nil => intro _ s s' hs h; cases h; exact hs
  | cons x rest ih =>
    intro idx s s' hs h
    simp only [foldStepIdx] at h
    rcases stepResult_bind_ok_fa h with ⟨mid, hm, hrest⟩
    exact ih (idx + 1) mid s' (hf s idx x mid hs hm) hrest

/-- Every annotation emitted by `evalFuel` has `instanceLocation` at or beneath
`ctx.instanceLocation`. -/
theorem evalFuel_annots_prefix (reg : Registry) :
    ∀ (n : Nat) (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome),
      evalFuel reg n ctx s v = .ok out →
      ∀ a ∈ out.annotations, ptrPrefix ctx.instanceLocation a.instanceLocation := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro ctx s v out hok
    cases s with
    | bool b =>
      cases b <;> simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok <;>
        subst hok <;> intro a ha <;> cases ha
    | obj o =>
      simp only [evalFuel, evalNode] at hok
      rcases stepResult_map_ok_fa hok with ⟨acc, hbody, rfl⟩
      have hsub_same : ∀ (c' : EvalCtx) (sub : Schema) (w : Value) (r : EvalOutcome),
          c'.instanceLocation = ctx.instanceLocation →
          evalFuel reg k c' sub w = .ok r →
          ∀ a ∈ r.annotations, ptrPrefix ctx.instanceLocation a.instanceLocation := by
        intro c' sub w r hloc hr a ha
        rw [← hloc]; exact ih c' sub w r hr a ha
      have hsub_push : ∀ (c' : EvalCtx) (tok : String) (sub : Schema) (w : Value) (r : EvalOutcome),
          evalFuel reg k (c'.withInstanceLoc (ctx.instanceLocation.push tok)) sub w = .ok r →
          ∀ a ∈ r.annotations, ptrPrefix ctx.instanceLocation a.instanceLocation := by
        intro c' tok sub w r hr a ha
        exact ptrPrefix_trans (ptrPrefix_push ctx.instanceLocation tok) (ih _ sub w r hr a ha)
      have happ : ∀ {l1 l2 : List Annotation},
          (∀ a ∈ l1, ptrPrefix ctx.instanceLocation a.instanceLocation) →
          (∀ a ∈ l2, ptrPrefix ctx.instanceLocation a.instanceLocation) →
          ∀ a ∈ l1 ++ l2, ptrPrefix ctx.instanceLocation a.instanceLocation := by
        intro l1 l2 h1 h2 a ha
        rcases List.mem_append.mp ha with hm | hm
        · exact h1 a hm
        · exact h2 a hm
      have hsing : ∀ (sloc kw : String) (val : Value),
          ∀ a ∈ ([⟨ctx.instanceLocation, sloc, kw, val⟩] : List Annotation),
            ptrPrefix ctx.instanceLocation a.instanceLocation := by
        intro sloc kw val a ha
        simp only [List.mem_singleton] at ha; subst ha; exact ptrPrefix_refl _
      let PAcc (acc : ObjAcc) : Prop :=
        ∀ a ∈ acc.annots, ptrPrefix ctx.instanceLocation a.instanceLocation
      have hacc : PAcc acc := by
        unfold evalObjBody at hbody
        rcases stepResult_bind_ok_fa hbody with ⟨a1, hs1, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a2, hs2, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a3, hs3, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a4, hs4, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a5, hs5, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a6, hs6, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a7, hs7, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a8, hs8, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a9, hs9, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a10, hs10, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a11, hs11, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a12, hs12, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a13, hs13, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a14, hs14, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a15, hs15, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a16, hs16, hs17⟩
        let valErrs := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
        have h0 : PAcc { valid := valErrs.isEmpty, annots := [], errors := valErrs } := fun _ ha => by cases ha
        -- 1. ref
        have h1 : PAcc a1 := by
          unfold evalRefStep at hs1; split at hs1
          · cases hs1; exact h0
          · cases ho : o.ref with
            | none => rw [ho] at hs1; cases hs1; exact h0
            | some refStr =>
              rw [ho] at hs1; dsimp only at hs1
              cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
              | none => rw [hres] at hs1; cases hs1
              | some target =>
                rw [hres] at hs1; dsimp only at hs1
                rcases stepResult_map_ok_fa hs1 with ⟨r, hr, rfl⟩
                unfold ObjAcc.mergeOutcome; split
                · exact happ h0 (hsub_same (ctx.fromResolved target) target.schema v r rfl hr)
                · exact h0
        -- 2. dynamicRef
        have h2 : PAcc a2 := by
          unfold evalDynamicRefStep at hs2; split at hs2
          · cases hs2; exact h1
          · cases ho : o.dynamicRef with
            | none => rw [ho] at hs2; cases hs2; exact h1
            | some drefStr =>
              rw [ho] at hs2; dsimp only at hs2
              cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
              | none => rw [hres] at hs2; cases hs2
              | some target =>
                rw [hres] at hs2; dsimp only at hs2
                rcases stepResult_map_ok_fa hs2 with ⟨r, hr, rfl⟩
                unfold ObjAcc.mergeOutcome; split
                · exact happ h1 (hsub_same (ctx.fromResolved target) target.schema v r rfl hr)
                · exact h1
        -- 3. allOf
        have h3 : PAcc a3 := by
          unfold evalAllOfStep at hs3; split at hs3
          · cases hs3; exact h2
          · cases ho : o.allOf with
            | none => rw [ho] at hs3; cases hs3; exact h2
            | some subs =>
              rw [ho] at hs3; dsimp only at hs3
              rcases stepResult_map_ok_fa hs3 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
                foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                  (fun ⟨_, an0, _⟩ i sub _ hst h1' => by
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                    · exact hst)
                  subs 0 (true, [], []) (ok, an, er) (fun _ ha => by cases ha) hfl
              dsimp only; split
              · exact happ h2 han
              · exact h2
        -- 4. anyOf
        have h4 : PAcc a4 := by
          unfold evalAnyOfStep at hs4; split at hs4
          · cases hs4; exact h3
          · cases ho : o.anyOf with
            | none => rw [ho] at hs4; cases hs4; exact h3
            | some subs =>
              rw [ho] at hs4; dsimp only at hs4
              rcases stepResult_map_ok_fa hs4 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
                foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                  (fun ⟨_, an0, _⟩ i sub _ hst h1' => by
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                    · exact hst)
                  subs 0 (false, [], []) (ok, an, er) (fun _ ha => by cases ha) hfl
              dsimp only; split
              · exact happ h3 han
              · exact h3
        -- 5. oneOf
        have h5 : PAcc a5 := by
          unfold evalOneOfStep at hs5; split at hs5
          · cases hs5; exact h4
          · cases ho : o.oneOf with
            | none => rw [ho] at hs5; cases hs5; exact h4
            | some subs =>
              rw [ho] at hs5; dsimp only at hs5
              rcases stepResult_map_ok_fa hs5 with ⟨⟨cnt, an, er⟩, hfl, rfl⟩
              have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
                foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                  (fun ⟨_, an0, _⟩ i sub _ hst h1' => by
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                    · exact hst)
                  subs 0 (0, [], []) (cnt, an, er) (fun _ ha => by cases ha) hfl
              dsimp only; split
              · exact happ h4 han
              · exact h4
        -- 6. not
        have h6 : PAcc a6 := by
          unfold evalNotStep at hs6; split at hs6
          · cases hs6; exact h5
          · cases ho : o.«not» with
            | none => rw [ho] at hs6; cases hs6; exact h5
            | some notS =>
              rw [ho] at hs6; dsimp only at hs6
              rcases stepResult_map_ok_fa hs6 with ⟨r, _, rfl⟩
              split <;> exact h5
        -- 7. if/then/else
        have h7 : PAcc a7 := by
          unfold evalIfThenElseStep at hs7; split at hs7
          · cases hs7; exact h6
          · cases ho : o.«if» with
            | none => rw [ho] at hs7; cases hs7; exact h6
            | some ifS =>
              rw [ho] at hs7; dsimp only at hs7
              rcases stepResult_bind_ok_fa hs7 with ⟨ifR, hifR, hbr⟩
              split at hbr
              · have h6' : PAcc (a6.addAnnots ifR.annotations) :=
                  happ h6 (hsub_same _ _ _ ifR (enterSubschema_instanceLocation _ _ _ _) hifR)
                cases ht : o.«then» with
                | none => rw [ht] at hbr; cases hbr; exact h6'
                | some thenS =>
                  rw [ht] at hbr; dsimp only at hbr
                  rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · exact happ h6' (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                  · exact h6'
              · cases he : o.«else» with
                | none => rw [he] at hbr; cases hbr; exact h6
                | some elseS =>
                  rw [he] at hbr; dsimp only at hbr
                  rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · exact happ h6 (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                  · exact h6
        -- 8. dependentSchemas
        have h8 : PAcc a8 := by
          unfold evalDependentSchemasStep at hs8; split at hs8
          · cases hs8; exact h7
          · cases ho : o.dependentSchemas <;> cases hv : v <;> simp only [ho, hv] at hs8 <;>
              first | (cases hs8; exact h7) | skip
            rename_i ds fs
            rcases stepResult_map_ok_fa hs8 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStep_inv (P := fun st => ∀ a ∈ st.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, an0, _⟩ ⟨prop, sub⟩ _ hst h1' => by
                  split at h1'
                  · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_same _ _ _ r (enterSubschema_instanceLocation _ _ _ _) hr)
                    · exact hst
                  · cases h1'; exact hst)
                ds (true, [], []) (ok, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · exact happ h7 han
            · exact h7
        -- 9. prefixItems
        have h9 : PAcc a9 := by
          unfold evalPrefixItemsStep at hs9; split at hs9
          · cases hs9; exact h8
          · cases ho : o.prefixItems <;> cases hv : v <;> simp only [ho, hv] at hs9 <;>
              first | (cases hs9; exact h8) | skip
            rename_i ps xs
            rcases stepResult_map_ok_fa hs9 with ⟨⟨ok, mIdx, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, _, an0, _⟩ i sub _ hst h1' => by
                  cases hxi : xs[i]? with
                  | none => rw [hxi] at h1'; cases h1'; exact hst
                  | some item =>
                    rw [hxi] at h1'
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_push _ (toString i) sub item r hr)
                    · exact hst)
                ps 0 (true, none, [], []) (ok, mIdx, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · cases mIdx with
              | none => exact happ h8 han
              | some _ => exact happ (happ h8 han) (hsing _ _ _)
            · exact h8
        -- 10. items
        have h10 : PAcc a10 := by
          unfold evalItemsStep at hs10; split at hs10
          · cases hs10; exact h9
          · cases ho : o.items <;> cases hv : v <;> simp only [ho, hv] at hs10 <;>
              first | (cases hs10; exact h9) | skip
            rename_i itemsS xs
            rcases stepResult_map_ok_fa hs10 with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation := by
              cases hpi : o.prefixItems with
              | none =>
                rw [hpi] at hfl
                exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                  (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                    simp only [Nat.not_lt_zero, ↓reduceIte] at h1'
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    split
                    · exact happ hst (hsub_push _ (toString i) itemsS item r hr)
                    · exact hst)
                  xs 0 (true, false, [], []) (ok, app, an, er) (fun _ ha => by cases ha) hfl
              | some ps =>
                rw [hpi] at hfl
                exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                  (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                    by_cases hlt : i < ps.length
                    · simp only [hlt, ↓reduceIte, StepResult.ok.injEq] at h1'; subst h1'; exact hst
                    · simp only [hlt, ↓reduceIte] at h1'
                      rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                      split
                      · exact happ hst (hsub_push _ (toString i) itemsS item r hr)
                      · exact hst)
                  xs 0 (true, false, [], []) (ok, app, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · split
              · exact happ (happ h9 han) (hsing _ _ _)
              · exact happ h9 han
            · exact h9
        -- 11. contains
        have h11 : PAcc a11 := by
          unfold evalContainsStep at hs11; split at hs11
          · cases hs11; exact h10
          · cases ho : o.contains <;> cases hv : v <;> simp only [ho, hv] at hs11 <;>
              first | (cases hs11; exact h10) | skip
            rename_i contS xs
            rcases stepResult_map_ok_fa hs11 with ⟨⟨idxs, an⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStepIdx_inv (P := fun st => ∀ a ∈ st.2, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, an0⟩ i item _ hst h1' => by
                  rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                  dsimp only; split
                  · exact happ hst (hsub_push _ (toString i) contS item r hr)
                  · exact hst)
                xs 0 ([], []) (idxs, an) (fun _ ha => by cases ha) hfl
            dsimp only
            cases ctx.spec.vocabularies.validation <;> cases o.maxContains <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> split
            all_goals first
              | exact happ (happ h10 han) (hsing _ _ _)
              | exact h10
        -- 12. properties
        have h12 : PAcc a12 := by
          unfold evalPropertiesStep at hs12; split at hs12
          · cases hs12; exact h11
          · cases ho : o.properties <;> cases hv : v <;> simp only [ho, hv] at hs12 <;>
              first | (cases hs12; exact h11) | skip
            rename_i props fs
            rcases stepResult_map_ok_fa hs12 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, _, an0, _⟩ ⟨pk, sub⟩ _ hst h1' => by
                  cases hlu : Value.lookupField fs pk with
                  | none => rw [hlu] at h1'; cases h1'; exact hst
                  | some val =>
                    rw [hlu] at h1'
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_push _ pk sub val r hr)
                    · exact hst)
                props (true, [], [], []) (ok, ks, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · exact happ (happ h11 han) (hsing _ _ _)
            · exact h11
        -- 13. patternProperties
        have h13 : PAcc a13 := by
          unfold evalPatternPropertiesStep at hs13; split at hs13
          · cases hs13; exact h12
          · cases ho : o.patternProperties <;> cases hv : v <;> simp only [ho, hv] at hs13 <;>
              first | (cases hs13; exact h12) | skip
            rename_i patProps fs
            rcases stepResult_map_ok_fa hs13 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun st ⟨pat, sub⟩ st' hst hinner =>
                  foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                    (fun ⟨_, _, an0, _⟩ ⟨pk, val⟩ _ hst' h1' => by
                      split at h1'
                      · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                        dsimp only; split
                        · exact happ hst' (hsub_push _ pk sub val r hr)
                        · exact hst'
                      · cases h1'; exact hst')
                    fs st st' hst hinner)
                patProps (true, [], [], []) (ok, ks, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · exact happ (happ h12 han) (hsing _ _ _)
            · exact h12
        -- 14. additionalProperties
        have h14 : PAcc a14 := by
          unfold evalAdditionalPropertiesStep at hs14; split at hs14
          · cases hs14; exact h13
          · cases ho : o.additionalProperties <;> cases hv : v <;> simp only [ho, hv] at hs14 <;>
              first | (cases hs14; exact h13) | skip
            rename_i addS fs
            rcases stepResult_map_ok_fa hs14 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, _, an0, _⟩ ⟨pk, val⟩ _ hst h1' => by
                  split at h1'
                  · cases h1'; exact hst
                  · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_push _ pk addS val r hr)
                    · exact hst)
                fs (true, [], [], []) (ok, ks, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · exact happ (happ h13 han) (hsing _ _ _)
            · exact h13
        -- 15. propertyNames
        have h15 : PAcc a15 := by
          unfold evalPropertyNamesStep at hs15; split at hs15
          · cases hs15; exact h14
          · cases ho : o.propertyNames <;> cases hv : v <;> simp only [ho, hv] at hs15 <;>
              first | (cases hs15; exact h14) | skip
            rcases stepResult_map_ok_fa hs15 with ⟨⟨ok, er⟩, _, rfl⟩
            dsimp only; split <;> exact h14
        -- 16. unevaluatedItems
        have h16 : PAcc a16 := by
          unfold evalUnevaluatedItemsStep at hs16; split at hs16
          · cases hs16; exact h15
          · cases ho : o.unevaluatedItems <;> cases hv : v <;> simp only [ho, hv] at hs16 <;>
              first | (cases hs16; exact h15) | skip
            rename_i uiS xs
            rcases stepResult_map_ok_fa hs16 with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
            have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
              foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
                (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                  split at h1'
                  · cases h1'; exact hst
                  · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact happ hst (hsub_push _ (toString i) uiS item r hr)
                    · exact hst)
                xs 0 (true, false, [], []) (ok, app, an, er) (fun _ ha => by cases ha) hfl
            dsimp only; split
            · split
              · exact happ (happ h15 han) (hsing _ _ _)
              · exact happ h15 han
            · exact h15
        -- 17. unevaluatedProperties
        unfold evalUnevaluatedPropertiesStep at hs17; split at hs17
        · cases hs17; exact h16
        · cases ho : o.unevaluatedProperties <;> cases hv : v <;> simp only [ho, hv] at hs17 <;>
            first | (cases hs17; exact h16) | skip
          rename_i upS fs
          rcases stepResult_map_ok_fa hs17 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
          have han : ∀ a ∈ an, ptrPrefix ctx.instanceLocation a.instanceLocation :=
            foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, ptrPrefix ctx.instanceLocation a.instanceLocation)
              (fun ⟨_, _, an0, _⟩ ⟨pk, val⟩ _ hst h1' => by
                split at h1'
                · cases h1'; exact hst
                · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                  dsimp only; split
                  · exact happ hst (hsub_push _ pk upS val r hr)
                  · exact hst)
              fs (true, [], [], []) (ok, ks, an, er) (fun _ ha => by cases ha) hfl
          dsimp only; split
          · exact happ (happ h16 han) (hsing _ _ _)
          · exact h16
      split
      · exact happ hacc (fun a ha => by
          rw [collectDirectAnnotations_loc ctx o v a ha]; exact ptrPrefix_refl _)
      · intro a ha; cases ha

/-- Two annotation lists `a1` (rooted at `p1`) and `a2` (rooted at `p2`) evaluate the exact same
items and properties at every relative suffix `suf`. -/
def ShiftedAnnots (p1 p2 : JsonPointer) (a1 a2 : List Annotation) : Prop :=
  (∀ suf i, Annotation.isItemEvaluatedAt a1 ⟨p1.tokens ++ suf⟩ i =
            Annotation.isItemEvaluatedAt a2 ⟨p2.tokens ++ suf⟩ i) ∧
  (∀ suf k, Annotation.isPropEvaluatedAt a1 ⟨p1.tokens ++ suf⟩ k =
            Annotation.isPropEvaluatedAt a2 ⟨p2.tokens ++ suf⟩ k)

theorem shiftedAnnots_nil (p1 p2 : JsonPointer) : ShiftedAnnots p1 p2 [] [] :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem shiftedAnnots_append {p1 p2 : JsonPointer} {a1 a2 b1 b2 : List Annotation}
    (ha : ShiftedAnnots p1 p2 a1 a2) (hb : ShiftedAnnots p1 p2 b1 b2) :
    ShiftedAnnots p1 p2 (a1 ++ b1) (a2 ++ b2) :=
  ⟨fun suf i => by
     simp only [Annotation.isItemEvaluatedAt_append, ha.1 suf i, hb.1 suf i],
   fun suf k => by
     simp only [Annotation.isPropEvaluatedAt_append, ha.2 suf k, hb.2 suf k]⟩

theorem shiftedAnnots_singleton (p1 p2 : JsonPointer) (s1 s2 kw : String) (val : Value) :
    ShiftedAnnots p1 p2 [⟨p1, s1, kw, val⟩] [⟨p2, s2, kw, val⟩] := by
  have heq : ∀ suf : List String, (p1 != ⟨p1.tokens ++ suf⟩) = (p2 != ⟨p2.tokens ++ suf⟩) := by
    intro suf
    cases suf with
    | nil =>
      have h1 : (⟨p1.tokens ++ []⟩ : JsonPointer) = p1 := by cases p1; simp
      have h2 : (⟨p2.tokens ++ []⟩ : JsonPointer) = p2 := by cases p2; simp
      rw [h1, h2, bne_self_eq_false, bne_self_eq_false]
    | cons t ts =>
      have h1 : p1 ≠ ⟨p1.tokens ++ (t :: ts)⟩ := by
        intro h; have hl := congrArg (fun x : JsonPointer => x.tokens.length) h; simp at hl
      have h2 : p2 ≠ ⟨p2.tokens ++ (t :: ts)⟩ := by
        intro h; have hl := congrArg (fun x : JsonPointer => x.tokens.length) h; simp at hl
      simp only [bne, beq_false_of_ne h1, beq_false_of_ne h2]
  constructor
  · intro suf i
    simp only [Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
      Annotation.evaluatesItemAt]
    rw [heq suf]
  · intro suf k
    simp only [Annotation.isPropEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
      Annotation.evaluatesPropAt]
    rw [heq suf]

theorem shiftedAnnots_of_push {p1 p2 : JsonPointer} {tok : String} {a1 a2 : List Annotation}
    (hpre1 : ∀ a ∈ a1, ptrPrefix (p1.push tok) a.instanceLocation)
    (hpre2 : ∀ a ∈ a2, ptrPrefix (p2.push tok) a.instanceLocation)
    (hsh : ShiftedAnnots (p1.push tok) (p2.push tok) a1 a2) :
    ShiftedAnnots p1 p2 a1 a2 := by
  have hnot : ∀ (p : JsonPointer) (suf : List String) (a : Annotation),
      ptrPrefix (p.push tok) a.instanceLocation →
      (∀ suf', suf ≠ tok :: suf') →
      a.instanceLocation ≠ ⟨p.tokens ++ suf⟩ := by
    intro p suf a ⟨s, hs⟩ hne heq
    rw [heq] at hs
    simp only [JsonPointer.push, List.append_assoc, List.cons_append, List.nil_append] at hs
    have hts : suf = tok :: s := List.append_cancel_left hs
    exact hne s hts
  constructor
  · intro suf i
    cases suf with
    | nil =>
      rw [isItemEvaluatedAt_false_of_ne (fun a ha => hnot p1 [] a (hpre1 a ha) (fun _ h => by cases h)),
          isItemEvaluatedAt_false_of_ne (fun a ha => hnot p2 [] a (hpre2 a ha) (fun _ h => by cases h))]
    | cons t rest =>
      by_cases ht : t = tok
      · subst ht
        have h1 : (⟨p1.tokens ++ (t :: rest)⟩ : JsonPointer) = ⟨(p1.push t).tokens ++ rest⟩ := by
          simp [JsonPointer.push, List.append_assoc]
        have h2 : (⟨p2.tokens ++ (t :: rest)⟩ : JsonPointer) = ⟨(p2.push t).tokens ++ rest⟩ := by
          simp [JsonPointer.push, List.append_assoc]
        rw [h1, h2]; exact hsh.1 rest i
      · rw [isItemEvaluatedAt_false_of_ne (fun a ha => hnot p1 (t :: rest) a (hpre1 a ha) (fun _ h => ht (List.cons.inj h).1)),
            isItemEvaluatedAt_false_of_ne (fun a ha => hnot p2 (t :: rest) a (hpre2 a ha) (fun _ h => ht (List.cons.inj h).1))]
  · intro suf k
    cases suf with
    | nil =>
      rw [isPropEvaluatedAt_false_of_ne (fun a ha => hnot p1 [] a (hpre1 a ha) (fun _ h => by cases h)),
          isPropEvaluatedAt_false_of_ne (fun a ha => hnot p2 [] a (hpre2 a ha) (fun _ h => by cases h))]
    | cons t rest =>
      by_cases ht : t = tok
      · subst ht
        have h1 : (⟨p1.tokens ++ (t :: rest)⟩ : JsonPointer) = ⟨(p1.push t).tokens ++ rest⟩ := by
          simp [JsonPointer.push, List.append_assoc]
        have h2 : (⟨p2.tokens ++ (t :: rest)⟩ : JsonPointer) = ⟨(p2.push t).tokens ++ rest⟩ := by
          simp [JsonPointer.push, List.append_assoc]
        rw [h1, h2]; exact hsh.2 rest k
      · rw [isPropEvaluatedAt_false_of_ne (fun a ha => hnot p1 (t :: rest) a (hpre1 a ha) (fun _ h => ht (List.cons.inj h).1)),
            isPropEvaluatedAt_false_of_ne (fun a ha => hnot p2 (t :: rest) a (hpre2 a ha) (fun _ h => ht (List.cons.inj h).1))]

theorem shiftedAnnots_at_root {p1 p2 : JsonPointer} {a1 a2 : List Annotation}
    (h : ShiftedAnnots p1 p2 a1 a2) :
    (∀ i, Annotation.isItemEvaluatedAt a1 p1 i = Annotation.isItemEvaluatedAt a2 p2 i) ∧
    (∀ k, Annotation.isPropEvaluatedAt a1 p1 k = Annotation.isPropEvaluatedAt a2 p2 k) := by
  have hp1 : (⟨p1.tokens ++ []⟩ : JsonPointer) = p1 := by cases p1; simp
  have hp2 : (⟨p2.tokens ++ []⟩ : JsonPointer) = p2 := by cases p2; simp
  exact ⟨fun i => by simpa [hp1, hp2] using h.1 [] i,
         fun k => by simpa [hp1, hp2] using h.2 [] k⟩

private theorem collectDirectAnnotations_shifted (c1 c2 : EvalCtx)
    (hvoc : c1.spec.vocabularies = c2.spec.vocabularies) (o : SchemaObj) (v : Value) :
    ShiftedAnnots c1.instanceLocation c2.instanceLocation
      (collectDirectAnnotations c1 o v) (collectDirectAnnotations c2 o v) := by
  unfold collectDirectAnnotations
  rw [hvoc]
  dsimp only
  refine shiftedAnnots_append (shiftedAnnots_append (shiftedAnnots_append ?_ ?_) ?_) ?_
  · split
    · exact shiftedAnnots_nil _ _
    · refine shiftedAnnots_append (shiftedAnnots_append (shiftedAnnots_append
        (shiftedAnnots_append (shiftedAnnots_append (shiftedAnnots_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · cases o.title with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.description with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.default with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.deprecated with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.readOnly with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.writeOnly with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
      · cases o.examples with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
  · split
    · exact shiftedAnnots_nil _ _
    · cases o.format with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
  · split
    · exact shiftedAnnots_nil _ _
    · cases v with
      | str _ =>
        refine shiftedAnnots_append (shiftedAnnots_append ?_ ?_) ?_
        · cases o.contentEncoding with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
        · cases o.contentMediaType with | none => exact shiftedAnnots_nil _ _ | some _ => exact shiftedAnnots_singleton _ _ _ _ _ _
        · cases o.contentMediaType <;> cases o.contentSchema
          · exact shiftedAnnots_nil _ _
          · exact shiftedAnnots_nil _ _
          · exact shiftedAnnots_nil _ _
          · exact shiftedAnnots_singleton _ _ _ _ "contentSchema" _
      | _ => exact shiftedAnnots_nil _ _
  · induction o.unknown with
    | nil => exact shiftedAnnots_nil _ _
    | cons kv rest ih =>
      rcases kv with ⟨k, val⟩
      exact shiftedAnnots_append (shiftedAnnots_singleton _ _ _ _ k val) ih

private theorem enterSubschema_withInstanceLoc (ctx : EvalCtx) (reg : Registry)
    (kws : List String) (sub : Schema) (p : JsonPointer) :
    (ctx.withInstanceLoc p).enterSubschema reg kws sub =
      (ctx.enterSubschema reg kws sub).withInstanceLoc p := by
  unfold EvalCtx.enterSubschema EvalCtx.withInstanceLoc
  cases sub with
  | bool _ => rfl
  | obj o =>
    dsimp only
    cases o.id with
    | none => rfl
    | some idStr =>
      dsimp only
      by_cases h : (!(Url.RFC3986.stripFragment idStr).isEmpty) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem withInstanceLoc_withInstanceLoc (ctx : EvalCtx) (p1 p2 : JsonPointer) :
    (ctx.withInstanceLoc p1).withInstanceLoc p2 = ctx.withInstanceLoc p2 := rfl

/--
**Instance-Location Shift Irrelevance Theorem**:
Shifting `ctx.instanceLocation` from `p1` to `p2` preserves exact fuel termination, exact validity,
and shifted evaluation annotations (`ShiftedAnnots p1 p2`).
-/
theorem evalFuel_instanceLocation_shift (reg : Registry) :
    ∀ (n : Nat) (ctx : EvalCtx) (p2 : JsonPointer) (s : Schema) (v : Value) (out1 : EvalOutcome),
      evalFuel reg n ctx s v = .ok out1 →
      ∃ out2,
        evalFuel reg n (ctx.withInstanceLoc p2) s v = .ok out2 ∧
        out1.valid = out2.valid ∧
        ShiftedAnnots ctx.instanceLocation p2 out1.annotations out2.annotations := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro ctx p2 s v out1 hok
    let c2 := ctx.withInstanceLoc p2
    have hrec_same : ∀ (kws : List String) (sub : Schema) (w : Value) (r1 : EvalOutcome),
        evalFuel reg k (ctx.enterSubschema reg kws sub) sub w = .ok r1 →
        ∃ r2, evalFuel reg k (c2.enterSubschema reg kws sub) sub w = .ok r2 ∧
          r1.valid = r2.valid ∧
          ShiftedAnnots ctx.instanceLocation p2 r1.annotations r2.annotations := by
      intro kws sub w r1 hr1
      have h2 := ih (ctx.enterSubschema reg kws sub) p2 sub w r1 hr1
      rw [enterSubschema_instanceLocation] at h2
      rw [show c2.enterSubschema reg kws sub = (ctx.enterSubschema reg kws sub).withInstanceLoc p2 from
        enterSubschema_withInstanceLoc ctx reg kws sub p2]
      exact h2
    have hrec_push : ∀ (kws : List String) (tok : String) (sub : Schema) (w : Value) (r1 : EvalOutcome),
        evalFuel reg k ((ctx.enterSubschema reg kws sub).withInstanceLoc (ctx.instanceLocation.push tok)) sub w = .ok r1 →
        ∃ r2, evalFuel reg k ((c2.enterSubschema reg kws sub).withInstanceLoc (c2.instanceLocation.push tok)) sub w = .ok r2 ∧
          r1.valid = r2.valid ∧
          ShiftedAnnots ctx.instanceLocation p2 r1.annotations r2.annotations := by
      intro kws tok sub w r1 hr1
      rcases ih ((ctx.enterSubschema reg kws sub).withInstanceLoc (ctx.instanceLocation.push tok))
        (p2.push tok) sub w r1 hr1 with ⟨r2, hr2, hv, hsh⟩
      rw [withInstanceLoc_withInstanceLoc] at hr2
      have hce : (c2.enterSubschema reg kws sub).withInstanceLoc (c2.instanceLocation.push tok) =
                 (ctx.enterSubschema reg kws sub).withInstanceLoc (p2.push tok) := by
        simp only [c2, enterSubschema_withInstanceLoc, withInstanceLoc_withInstanceLoc]; rfl
      rw [hce]
      refine ⟨r2, hr2, hv, shiftedAnnots_of_push ?_ ?_ hsh⟩
      · exact evalFuel_annots_prefix reg k _ sub w r1 hr1
      · exact evalFuel_annots_prefix reg k _ sub w r2 hr2
    have hrec_pushIndex : ∀ (kws : List String) (idx : Nat) (sub : Schema) (w : Value) (r1 : EvalOutcome),
        evalFuel reg k ((ctx.enterSubschema reg kws sub).withInstanceLoc (ctx.instanceLocation.pushIndex idx)) sub w = .ok r1 →
        ∃ r2, evalFuel reg k ((c2.enterSubschema reg kws sub).withInstanceLoc (c2.instanceLocation.pushIndex idx)) sub w = .ok r2 ∧
          r1.valid = r2.valid ∧
          ShiftedAnnots ctx.instanceLocation p2 r1.annotations r2.annotations :=
      fun kws idx sub w r1 hr1 => hrec_push kws (toString idx) sub w r1 hr1
    cases s with
    | bool b =>
      cases b <;> simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok ⊢ <;> subst hok
      · exact ⟨_, rfl, rfl, shiftedAnnots_nil _ _⟩
      · exact ⟨_, rfl, rfl, shiftedAnnots_nil _ _⟩
    | obj o =>
      simp only [evalFuel, evalNode] at hok ⊢
      rcases stepResult_map_ok_fa hok with ⟨acc1, hbody1, rfl⟩
      let AccSh (a b : ObjAcc) : Prop :=
        a.valid = b.valid ∧ ShiftedAnnots ctx.instanceLocation p2 a.annots b.annots
      have hacc_addAnnots : ∀ {a b : ObjAcc} {an1 an2 : List Annotation},
          AccSh a b → ShiftedAnnots ctx.instanceLocation p2 an1 an2 →
          AccSh (a.addAnnots an1) (b.addAnnots an2) :=
        fun h ha => ⟨h.1, shiftedAnnots_append h.2 ha⟩
      have hacc_addError : ∀ {a b : ObjAcc} (e1 e2 : ValidationError),
          AccSh a b → AccSh (a.addError e1) (b.addError e2) :=
        fun _ _ h => ⟨rfl, h.2⟩
      have hacc_merge : ∀ {a b : ObjAcc} {r1 r2 : EvalOutcome},
          AccSh a b → r1.valid = r2.valid →
          ShiftedAnnots ctx.instanceLocation p2 r1.annotations r2.annotations →
          AccSh (a.mergeOutcome r1) (b.mergeOutcome r2) := by
        intro a b r1 r2 hab hv han
        unfold ObjAcc.mergeOutcome; rw [hv]
        cases r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact ⟨rfl, hab.2⟩
        · exact ⟨hab.1, shiftedAnnots_append hab.2 han⟩
      have hbody : ∃ acc2, evalObjBody reg (evalFuel reg k) c2 o v = .ok acc2 ∧ AccSh acc1 acc2 := by
        unfold evalObjBody at hbody1 ⊢
        have hc2s : c2.spec = ctx.spec := rfl
        have hvalE : (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty =
            (collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v).isEmpty := by
          simp only [collectValidationErrors_isEmpty_iff]; rfl
        let initAcc2 : ObjAcc :=
          { valid := (collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v).isEmpty,
            annots := [], errors := collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v }
        have h0 : AccSh
            { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty,
              annots := [], errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v }
            initAcc2 :=
          ⟨hvalE, shiftedAnnots_nil _ _⟩
        -- 1. ref
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_1, hs1, hbody1⟩
        have h1 : ∃ a2_1, evalRefStep reg (evalFuel reg k) c2 o v initAcc2 = .ok a2_1 ∧ AccSh a1_1 a2_1 := by
          unfold evalRefStep at hs1 ⊢
          rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.core) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, h0⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.ref with
            | none => rw [ho] at hs1; simp only [StepResult.ok.injEq] at hs1; subst hs1; exact ⟨_, rfl, h0⟩
            | some refStr =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
              | none =>
                rw [hres] at hs1; cases hs1
              | some target =>
                have hres2 : reg.resolveRef c2.dynamicScope ctx.spec.dialect refStr = some target := hres
                rw [hres] at hs1; rw [hres2]; dsimp only at hs1 ⊢
                rcases stepResult_map_ok_fa hs1 with ⟨r1, hr1, rfl⟩
                rcases ih (ctx.fromResolved target) p2 target.schema v r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                have hfr : c2.fromResolved target = (ctx.fromResolved target).withInstanceLoc p2 := rfl
                rw [hfr, hr2]
                exact ⟨_, rfl, hacc_merge h0 hv hsh⟩
        rcases h1 with ⟨a2_1, hs2_1, heq1⟩
        dsimp only
        have hs2_1' : evalRefStep reg (evalFuel reg k) c2 o v
            { valid := (collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v).isEmpty,
              annots := [], errors := collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v } = .ok a2_1 := hs2_1
        rw [hs2_1']; dsimp only [StepResult.bind]
        -- 2. dynamicRef
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_2, hs1, hbody1⟩
        have h2 : ∃ a2_2, evalDynamicRefStep reg (evalFuel reg k) c2 o v a2_1 = .ok a2_2 ∧ AccSh a1_2 a2_2 := by
          unfold evalDynamicRefStep at hs1 ⊢
          rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.core) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq1⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.dynamicRef with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq1⟩
            | some drefStr =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
              | none =>
                rw [hres] at hs1; cases hs1
              | some target =>
                have hres2 : reg.resolveDynamicRef c2.dynamicScope ctx.spec.dialect drefStr = some target := hres
                rw [hres] at hs1; rw [hres2]; dsimp only at hs1 ⊢
                rcases stepResult_map_ok_fa hs1 with ⟨r1, hr1, rfl⟩
                rcases ih (ctx.fromResolved target) p2 target.schema v r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                have hfr : c2.fromResolved target = (ctx.fromResolved target).withInstanceLoc p2 := rfl
                rw [hfr, hr2]
                exact ⟨_, rfl, hacc_merge heq1 hv hsh⟩
        rcases h2 with ⟨a2_2, hs2_2, heq2⟩; rw [hs2_2]; dsimp only [StepResult.bind]
        -- 3. allOf
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_3, hs1, hbody1⟩
        have h3 : ∃ a2_3, evalAllOfStep reg (evalFuel reg k) c2 o v a2_2 = .ok a2_3 ∧ AccSh a1_3 a2_3 := by
          unfold evalAllOfStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq2⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.allOf with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq2⟩
            | some subs =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
              have hfl : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ hok' han' hf; cases hf; exact ⟨_, rfl, hok', han'⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf
                  simp only [foldStepIdx] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["allOf", toString idx] sub v r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl han' hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 hok' (shiftedAnnots_append han' hsh) hrest
              rcases hfl subs 0 true true [] [] [] [] _ rfl (shiftedAnnots_nil _ _) hfl1 with ⟨⟨ok2, an2, er2⟩, hfl2, hokE, hanE⟩
              (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hokE; subst hokE
              cases ok1 <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hacc_addError _ _ heq2
              · exact hacc_addAnnots heq2 hanE
        rcases h3 with ⟨a2_3, hs2_3, heq3⟩; rw [hs2_3]; dsimp only [StepResult.bind]
        -- 4. anyOf
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_4, hs1, hbody1⟩
        have h4 : ∃ a2_4, evalAnyOfStep reg (evalFuel reg k) c2 o v a2_3 = .ok a2_4 ∧ AccSh a1_4 a2_4 := by
          unfold evalAnyOfStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq3⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.anyOf with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq3⟩
            | some subs =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
              have hfl : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                  okA = okB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                  foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (ok, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (true, an ++ res.annotations, er) else (ok, an, er ++ res.errors)) idx (okB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ hok' han' hf; cases hf; exact ⟨_, rfl, hok', han'⟩
                | cons sub rest ihr =>
                  intro idx okA okB anA anB erA erB st1 hok' han' hf
                  simp only [foldStepIdx] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["anyOf", toString idx] sub v r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 hok' han' hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 rfl (shiftedAnnots_append han' hsh) hrest
              rcases hfl subs 0 false false [] [] [] [] _ rfl (shiftedAnnots_nil _ _) hfl1 with ⟨⟨ok2, an2, er2⟩, hfl2, hokE, hanE⟩
              (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hokE; subst hokE
              cases ok1 <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hacc_addError _ _ heq3
              · exact hacc_addAnnots heq3 hanE
        rcases h4 with ⟨a2_4, hs2_4, heq4⟩; rw [hs2_4]; dsimp only [StepResult.bind]
        -- 5. oneOf
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_5, hs1, hbody1⟩
        have h5 : ∃ a2_5, evalOneOfStep reg (evalFuel reg k) c2 o v a2_4 = .ok a2_5 ∧ AccSh a1_5 a2_5 := by
          unfold evalOneOfStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq4⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.oneOf with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq4⟩
            | some subs =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              rcases stepResult_map_ok_fa hs1 with ⟨⟨cnt1, an1, er1⟩, hfl1, rfl⟩
              have hfl : ∀ (ss : List Schema) (idx : Nat) (cA cB : Nat) (anA anB : List Annotation)
                  (erA erB : List ValidationError) (st1 : Nat × List Annotation × List ValidationError),
                  cA = cB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                  foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cA, anA, erA) ss = .ok st1 →
                  ∃ st2, foldStepIdx (fun (cnt, an, er) i sub =>
                    (evalFuel reg k (c2.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
                      if res.valid then (cnt + 1, an ++ res.annotations, er) else (cnt, an, er ++ res.errors)) idx (cB, anB, erB) ss = .ok st2 ∧
                    st1.1 = st2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.1 st2.2.1 := by
                intro ss; induction ss with
                | nil => intro _ _ _ _ _ _ _ _ hc' han' hf; cases hf; exact ⟨_, rfl, hc', han'⟩
                | cons sub rest ihr =>
                  intro idx cA cB anA anB erA erB st1 hc' han' hf
                  simp only [foldStepIdx] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["oneOf", toString idx] sub v r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 hc' han' hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ st1 (by omega) (shiftedAnnots_append han' hsh) hrest
              rcases hfl subs 0 0 0 [] [] [] [] _ rfl (shiftedAnnots_nil _ _) hfl1 with ⟨⟨cnt2, an2, er2⟩, hfl2, hcE, hanE⟩
              (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
              dsimp only at hcE; subst hcE
              cases (cnt1 == 1) <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hacc_addError _ _ heq4
              · exact hacc_addAnnots heq4 hanE
        rcases h5 with ⟨a2_5, hs2_5, heq5⟩; rw [hs2_5]; dsimp only [StepResult.bind]
        -- 6. not
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_6, hs1, hbody1⟩
        have h6 : ∃ a2_6, evalNotStep reg (evalFuel reg k) c2 o v a2_5 = .ok a2_6 ∧ AccSh a1_6 a2_6 := by
          unfold evalNotStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq5⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.«not» with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq5⟩
            | some notS =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              rcases stepResult_map_ok_fa hs1 with ⟨r1, hr1, rfl⟩
              rcases hrec_same ["not"] notS v r1 hr1 with ⟨r2, hr2, hv, _⟩
              simp only [hr2, StepResult.map]; refine ⟨_, rfl, ?_⟩
              rw [hv]; cases r2.valid
              · exact heq5
              · exact hacc_addError _ _ heq5
        rcases h6 with ⟨a2_6, hs2_6, heq6⟩; rw [hs2_6]; dsimp only [StepResult.bind]
        -- 7. if/then/else
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_7, hs1, hbody1⟩
        have h7 : ∃ a2_7, evalIfThenElseStep reg (evalFuel reg k) c2 o v a2_6 = .ok a2_7 ∧ AccSh a1_7 a2_7 := by
          unfold evalIfThenElseStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq6⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.«if» with
            | none => rw [ho] at hs1; cases hs1; exact ⟨_, rfl, heq6⟩
            | some ifS =>
              rw [ho] at hs1; dsimp only at hs1 ⊢
              rcases stepResult_bind_ok_fa hs1 with ⟨if1, hif1, hbr1⟩
              rcases hrec_same ["if"] ifS v if1 hif1 with ⟨if2, hif2, hifv, hifan⟩
              simp only [hif2, StepResult.bind]; rw [hifv] at hbr1
              cases hrv : if2.valid with
              | true =>
                simp only [hrv, ↓reduceIte] at hbr1 ⊢
                have heq6' := hacc_addAnnots heq6 hifan
                cases ht : o.«then» with
                | none => rw [ht] at hbr1; cases hbr1; exact ⟨_, rfl, heq6'⟩
                | some thenS =>
                  rw [ht] at hbr1; dsimp only at hbr1 ⊢
                  rcases stepResult_map_ok_fa hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["then"] thenS v r1 hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], hacc_merge heq6' hv han⟩
              | false =>
                simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hbr1 ⊢
                cases he : o.«else» with
                | none => rw [he] at hbr1; cases hbr1; exact ⟨_, rfl, heq6⟩
                | some elseS =>
                  rw [he] at hbr1; dsimp only at hbr1 ⊢
                  rcases stepResult_map_ok_fa hbr1 with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["else"] elseS v r1 hr1 with ⟨r2, hr2, hv, han⟩
                  exact ⟨_, by simp [hr2, StepResult.map], hacc_merge heq6 hv han⟩
        rcases h7 with ⟨a2_7, hs2_7, heq7⟩; rw [hs2_7]; dsimp only [StepResult.bind]
        -- 8. dependentSchemas
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_8, hs1, hbody1⟩
        have h8 : ∃ a2_8, evalDependentSchemasStep reg (evalFuel reg k) c2 o v a2_7 = .ok a2_8 ∧ AccSh a1_8 a2_8 := by
          unfold evalDependentSchemasStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq7⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.dependentSchemas <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq7⟩) | skip
            rename_i ds fs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (ps : List (String × Schema)) (okA okB : Bool) (anA anB : List Annotation)
                (erA erB : List ValidationError) (st1 : Bool × List Annotation × List ValidationError),
                okA = okB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStep (fun (ok, an, er) (prop, sub) =>
                  if (Value.lookupField fs prop).isSome then
                    (evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                  else .ok (ok, an, er)) (okA, anA, erA) ps = .ok st1 →
                ∃ st2, foldStep (fun (ok, an, er) (prop, sub) =>
                  if (Value.lookupField fs prop).isSome then
                    (evalFuel reg k (c2.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                      if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                  else .ok (ok, an, er)) (okB, anB, erB) ps = .ok st2 ∧
                  st1.1 = st2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.1 st2.2.1 := by
              intro ps; induction ps with
              | nil => intro _ _ _ _ _ _ _ hok' han' hf; cases hf; exact ⟨_, rfl, hok', han'⟩
              | cons kv rest ihr =>
                rcases kv with ⟨prop, sub⟩
                intro okA okB anA anB erA erB st1 hok' han' hf
                simp only [foldStep] at hf ⊢
                cases hlu : (Value.lookupField fs prop).isSome with
                | false => simp only [hlu, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr _ _ _ _ _ _ st1 hok' han' hf
                | true =>
                  simp only [hlu, ↓reduceIte] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_same ["dependentSchemas", prop] sub (.obj fs) r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr _ _ _ _ _ _ st1 rfl han' hrest
                  · exact ihr _ _ _ _ _ _ st1 hok' (shiftedAnnots_append han' hsh) hrest
            rcases hfl ds true true [] [] [] [] _ rfl (shiftedAnnots_nil _ _) hfl1 with ⟨⟨ok2, an2, er2⟩, hfl2, hokE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE; subst hokE
            cases ok1 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, heq7.2⟩
            · exact hacc_addAnnots heq7 hanE
        rcases h8 with ⟨a2_8, hs2_8, heq8⟩; rw [hs2_8]; dsimp only [StepResult.bind]
        -- 9. prefixItems
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_9, hs1, hbody1⟩
        have h9 : ∃ a2_9, evalPrefixItemsStep reg (evalFuel reg k) c2 o v a2_8 = .ok a2_9 ∧ AccSh a1_9 a2_9 := by
          unfold evalPrefixItemsStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq8⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.prefixItems <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq8⟩) | skip
            rename_i ps xs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, m1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (ss : List Schema) (idx : Nat) (okA okB : Bool) (mA mB : Option Nat)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Option Nat × List Annotation × List ValidationError),
                okA = okB → mA = mB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                  match xs[i]? with
                  | none => .ok (ok, mIdx, an, er)
                  | some item =>
                    let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro ss; induction ss with
              | nil => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons sub rest ihr =>
                intro idx okA okB mA mB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStepIdx] at hf ⊢
                cases hxi : xs[idx]? with
                | none => simp only [hxi, StepResult.bind] at hf ⊢; exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                | some item =>
                  simp only [hxi] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_pushIndex ["prefixItems", toString idx] idx sub item r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl h3 hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 rfl (shiftedAnnots_append h3 hsh) hrest
            rcases hfl ps 0 true true none none [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, m2, an2, er2⟩, hfl2, hokE, hmE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE hmE; subst hokE; subst hmE
            cases ok1 with
            | false => exact ⟨rfl, heq8.2⟩
            | true =>
              have hbase' := hacc_addAnnots heq8 hanE
              cases m1 with
              | none => exact hbase'
              | some maxIdx => exact hacc_addAnnots hbase' (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h9 with ⟨a2_9, hs2_9, heq9⟩; rw [hs2_9]; dsimp only [StepResult.bind]
        -- 10. items
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_10, hs1, hbody1⟩
        have h10 : ∃ a2_10, evalItemsStep reg (evalFuel reg k) c2 o v a2_9 = .ok a2_10 ∧ AccSh a1_10 a2_10 := by
          unfold evalItemsStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq9⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.items <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq9⟩) | skip
            rename_i itemsS xs
            let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (ys : List Value) (idx : Nat) (okA okB appA appB : Bool)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Bool × List Annotation × List ValidationError),
                okA = okB → appA = appB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStepIdx (fun (ok, app, an, er) i item =>
                  if i < startIdx then .ok (ok, app, an, er)
                  else
                    let subCtx := (ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons item rest ihr =>
                intro idx okA okB appA appB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStepIdx] at hf ⊢
                by_cases hlt : idx < startIdx
                · simp only [hlt, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                · simp only [hlt, ↓reduceIte] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_pushIndex ["items"] idx itemsS item r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl h3 hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 rfl (shiftedAnnots_append h3 hsh) hrest
            rcases hfl xs 0 true true false false [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, app2, an2, er2⟩, hfl2, hokE, happE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE happE; subst hokE; subst happE
            cases ok1 with
            | false => exact ⟨rfl, heq9.2⟩
            | true =>
              have hbase' := hacc_addAnnots heq9 hanE
              cases app1 with
              | false => exact hbase'
              | true => exact hacc_addAnnots hbase' (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h10 with ⟨a2_10, hs2_10, heq10⟩; rw [hs2_10]; dsimp only [StepResult.bind]
        -- 11. contains
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_11, hs1, hbody1⟩
        have h11 : ∃ a2_11, evalContainsStep reg (evalFuel reg k) c2 o v a2_10 = .ok a2_11 ∧ AccSh a1_11 a2_11 := by
          unfold evalContainsStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq10⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.contains <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq10⟩) | skip
            rename_i contS xs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨idxs1, an1⟩, hfl1, rfl⟩
            have hfl : ∀ (ys : List Value) (idx : Nat) (idA idB : List Nat) (anA anB : List Annotation)
                (st1 : List Nat × List Annotation),
                idA = idB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStepIdx (fun (idxs, an) i item =>
                  let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg k subCtx contS item).map fun res =>
                    if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idA, anA) ys = .ok st1 →
                ∃ st2, foldStepIdx (fun (idxs, an) i item =>
                  let subCtx := (c2.enterSubschema reg ["contains"] contS).withInstanceLoc (c2.instanceLocation.pushIndex i)
                  (evalFuel reg k subCtx contS item).map fun res =>
                    if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an)) idx (idB, anB) ys = .ok st2 ∧
                  st1.1 = st2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2 st2.2 := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ _ _ h1 h2 hf; cases hf; exact ⟨_, rfl, h1, h2⟩
              | cons item rest ihr =>
                intro idx idA idB anA anB st1 h1 h2 hf
                simp only [foldStepIdx] at hf ⊢
                rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                rcases hrec_pushIndex ["contains"] idx contS item r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                · exact ihr (idx + 1) _ _ _ _ st1 h1 h2 hrest
                · exact ihr (idx + 1) _ _ _ _ st1 (by rw [h1]) (shiftedAnnots_append h2 hsh) hrest
            rcases hfl xs 0 [] [] [] [] _ rfl (shiftedAnnots_nil _ _) hfl1 with ⟨⟨idxs2, an2⟩, hfl2, hidE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hidE; subst hidE
            cases ctx.spec.vocabularies.validation <;> cases o.maxContains <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> split
            all_goals first
              | exact hacc_addAnnots (hacc_addAnnots heq10 hanE) (shiftedAnnots_singleton _ _ _ _ _ _)
              | exact hacc_addError _ _ heq10
        rcases h11 with ⟨a2_11, hs2_11, heq11⟩; rw [hs2_11]; dsimp only [StepResult.bind]
        -- 12. properties
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_12, hs1, hbody1⟩
        have h12 : ∃ a2_12, evalPropertiesStep reg (evalFuel reg k) c2 o v a2_11 = .ok a2_12 ∧ AccSh a1_12 a2_12 := by
          unfold evalPropertiesStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq11⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.properties <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq11⟩) | skip
            rename_i props fs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStep (fun (ok, ks, an, er) (pk, sub) =>
                  match Value.lookupField fs pk with
                  | none => .ok (ok, ks, an, er)
                  | some val =>
                    let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro ps; induction ps with
              | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, sub⟩
                intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStep] at hf ⊢
                cases hlu : Value.lookupField fs pk with
                | none => simp only [hlu, StepResult.bind] at hf ⊢; exact ihr _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                | some val =>
                  simp only [hlu] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_push ["properties", pk] pk sub val r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [h2]) h3 hrest
                  · exact ihr _ _ _ _ _ _ _ _ st1 h1 (by rw [h2]) (shiftedAnnots_append h3 hsh) hrest
            rcases hfl props true true [] [] [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE hksE; subst hokE; subst hksE
            cases ok1 with
            | false => exact ⟨rfl, heq11.2⟩
            | true => exact hacc_addAnnots (hacc_addAnnots heq11 hanE) (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h12 with ⟨a2_12, hs2_12, heq12⟩; rw [hs2_12]; dsimp only [StepResult.bind]
        -- 13. patternProperties
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_13, hs1, hbody1⟩
        have h13 : ∃ a2_13, evalPatternPropertiesStep reg (evalFuel reg k) c2 o v a2_12 = .ok a2_13 ∧ AccSh a1_13 a2_13 := by
          unfold evalPatternPropertiesStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq12⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.patternProperties <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq12⟩) | skip
            rename_i patProps fs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
            have hinner : ∀ (pat : String) (sub : Schema) (entries : List (String × Value))
                (okA okB : Bool) (ksA ksB : List String) (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                  if Regex.test pat pk then
                    let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro pat sub entries; induction entries with
              | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, val⟩
                intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStep] at hf ⊢
                cases hrgx : Regex.test pat pk with
                | false => simp only [hrgx, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                | true =>
                  simp only [hrgx, ↓reduceIte] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_push ["patternProperties", pat] pk sub val r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [h2]) h3 hrest
                  · exact ihr _ _ _ _ _ _ _ _ st1 h1 (by rw [h2]) (shiftedAnnots_append h3 hsh) hrest
            have houter : ∀ (ps : List (String × Schema)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStep (fun state (pat, sub) =>
                  foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                    if Regex.test pat pk then
                      let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push pk)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro ps; induction ps with
              | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons p rest ihr =>
                rcases p with ⟨pat, sub⟩
                intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStep] at hf ⊢
                rcases stepResult_bind_ok_fa hf with ⟨⟨okM, ksM, anM, erM⟩, hmid, hrest⟩
                rcases hinner pat sub fs okA okB ksA ksB anA anB erA erB _ h1 h2 h3 hmid with
                  ⟨⟨okM2, ksM2, anM2, erM2⟩, hmid2, h1', h2', h3'⟩
                (try dsimp only at hmid2); erw [hmid2]; dsimp only [StepResult.bind]
                exact ihr okM okM2 ksM ksM2 anM anM2 erM erM2 st1 h1' h2' h3' hrest
            rcases houter patProps true true [] [] [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE hksE; subst hokE; subst hksE
            cases ok1 with
            | false => exact ⟨rfl, heq12.2⟩
            | true => exact hacc_addAnnots (hacc_addAnnots heq12 hanE) (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h13 with ⟨a2_13, hs2_13, heq13⟩; rw [hs2_13]; dsimp only [StepResult.bind]
        -- 14. additionalProperties
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_14, hs1, hbody1⟩
        have h14 : ∃ a2_14, evalAdditionalPropertiesStep reg (evalFuel reg k) c2 o v a2_13 = .ok a2_14 ∧ AccSh a1_14 a2_14 := by
          unfold evalAdditionalPropertiesStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq13⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.additionalProperties <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq13⟩) | skip
            rename_i addS fs
            let isCovered (k : String) : Bool :=
              (o.properties.getD []).any (fun (pk, _) => pk == k) ||
              (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (entries : List (String × Value)) (okA okB : Bool) (ksA ksB : List String)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × List String × List Annotation × List ValidationError),
                okA = okB → ksA = ksB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStep (fun (ok, ks, an, er) (pk, val) =>
                  if isCovered pk then .ok (ok, ks, an, er)
                  else
                    let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push pk)
                    (evalFuel reg k subCtx addS val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okA, ksA, anA, erA) entries = .ok st1 →
                ∃ st2, foldStep (fun (ok, ks, an, er) (pk, val) =>
                  if isCovered pk then .ok (ok, ks, an, er)
                  else
                    let subCtx := (c2.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (c2.instanceLocation.push pk)
                    (evalFuel reg k subCtx addS val).map fun res =>
                      if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                  (okB, ksB, anB, erB) entries = .ok st2 ∧
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro entries; induction entries with
              | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, val⟩
                intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStep] at hf ⊢
                cases hcv : isCovered pk with
                | true => simp only [hcv, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                | false =>
                  simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_push ["additionalProperties"] pk addS val r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [h2]) h3 hrest
                  · exact ihr _ _ _ _ _ _ _ _ st1 h1 (by rw [h2]) (shiftedAnnots_append h3 hsh) hrest
            rcases hfl fs true true [] [] [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE hksE; subst hokE; subst hksE
            cases ok1 with
            | false => exact ⟨rfl, heq13.2⟩
            | true => exact hacc_addAnnots (hacc_addAnnots heq13 hanE) (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h14 with ⟨a2_14, hs2_14, heq14⟩; rw [hs2_14]; dsimp only [StepResult.bind]
        -- 15. propertyNames
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_15, hs1, hbody1⟩
        have h15 : ∃ a2_15, evalPropertyNamesStep reg (evalFuel reg k) c2 o v a2_14 = .ok a2_15 ∧ AccSh a1_15 a2_15 := by
          unfold evalPropertyNamesStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq14⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.propertyNames <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq14⟩) | skip
            rename_i pnS fs
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (entries : List (String × Value)) (okA okB : Bool) (erA erB : List ValidationError)
                (st1 : Bool × List ValidationError),
                okA = okB →
                foldStep (fun (ok, er) (pk, _) =>
                  (evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)).map fun res =>
                    if res.valid then (ok, er) else (false, er ++ res.errors)) (okA, erA) entries = .ok st1 →
                ∃ st2, foldStep (fun (ok, er) (pk, _) =>
                  (evalFuel reg k (c2.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)).map fun res =>
                    if res.valid then (ok, er) else (false, er ++ res.errors)) (okB, erB) entries = .ok st2 ∧
                  st1.1 = st2.1 := by
              intro entries; induction entries with
              | nil => intro _ _ _ _ _ h1 hf; cases hf; exact ⟨_, rfl, h1⟩
              | cons kv rest ihr =>
                rcases kv with ⟨pk, _⟩
                intro okA okB erA erB st1 h1 hf
                simp only [foldStep] at hf ⊢
                rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                rcases hrec_same ["propertyNames"] pnS (.str pk) r1 hr1 with ⟨r2, hr2, hv, _⟩
                simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                · exact ihr _ _ _ _ st1 rfl hrest
                · exact ihr _ _ _ _ st1 h1 hrest
            rcases hfl fs true true [] [] _ rfl hfl1 with ⟨⟨ok2, er2⟩, hfl2, hokE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE; subst hokE
            cases ok1 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨rfl, heq14.2⟩
            · exact heq14
        rcases h15 with ⟨a2_15, hs2_15, heq15⟩; rw [hs2_15]; dsimp only [StepResult.bind]
        -- 16. unevaluatedItems
        rcases stepResult_bind_ok_fa hbody1 with ⟨a1_16, hs1, hbody1⟩
        have h16 : ∃ a2_16, evalUnevaluatedItemsStep reg (evalFuel reg k) c2 o v a2_15 = .ok a2_16 ∧ AccSh a1_16 a2_16 := by
          unfold evalUnevaluatedItemsStep at hs1 ⊢; rw [hc2s]
          by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
          · simp only [hvc, ↓reduceIte] at hs1 ⊢; cases hs1; exact ⟨_, rfl, heq15⟩
          · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
            cases ho : o.unevaluatedItems <;> cases hv : v <;> simp only [ho, hv] at hs1 ⊢ <;>
              first | (cases hs1; exact ⟨_, rfl, heq15⟩) | skip
            rename_i uiS xs
            have hroot := (shiftedAnnots_at_root heq15.2).1
            rcases stepResult_map_ok_fa hs1 with ⟨⟨ok1, app1, an1, er1⟩, hfl1, rfl⟩
            have hfl : ∀ (ys : List Value) (idx : Nat) (okA okB appA appB : Bool)
                (anA anB : List Annotation) (erA erB : List ValidationError)
                (st1 : Bool × Bool × List Annotation × List ValidationError),
                okA = okB → appA = appB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
                foldStepIdx (fun (ok, app, an, er) i item =>
                  if Annotation.isItemEvaluatedAt a1_15.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                  else
                    let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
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
                  st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
              | cons item rest ihr =>
                intro idx okA okB appA appB anA anB erA erB st1 h1 h2 h3 hf
                simp only [foldStepIdx] at hf ⊢
                have hev : Annotation.isItemEvaluatedAt a1_15.annots ctx.instanceLocation idx =
                           Annotation.isItemEvaluatedAt a2_15.annots c2.instanceLocation idx := hroot idx
                rw [hev] at hf
                cases hbit : Annotation.isItemEvaluatedAt a2_15.annots c2.instanceLocation idx with
                | true => simp only [hbit, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
                | false =>
                  simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                  rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                  rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                  rcases hrec_pushIndex ["unevaluatedItems"] idx uiS item r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                  simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                  cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 rfl rfl h3 hrest
                  · exact ihr (idx + 1) _ _ _ _ _ _ _ _ st1 h1 rfl (shiftedAnnots_append h3 hsh) hrest
            rcases hfl xs 0 true true false false [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
              ⟨⟨ok2, app2, an2, er2⟩, hfl2, hokE, happE, hanE⟩
            (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
            dsimp only at hokE happE; subst hokE; subst happE
            cases ok1 with
            | false => exact ⟨rfl, heq15.2⟩
            | true =>
              have hbase' := hacc_addAnnots heq15 hanE
              cases app1 with
              | false => exact hbase'
              | true => exact hacc_addAnnots hbase' (shiftedAnnots_singleton _ _ _ _ _ _)
        rcases h16 with ⟨a2_16, hs2_16, heq16⟩; rw [hs2_16]; dsimp only [StepResult.bind]
        -- 17. unevaluatedProperties
        unfold evalUnevaluatedPropertiesStep at hbody1 ⊢; rw [hc2s]
        by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
        · simp only [hvc, ↓reduceIte] at hbody1 ⊢; cases hbody1; exact ⟨_, rfl, heq16⟩
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hbody1 ⊢
          cases ho : o.unevaluatedProperties <;> cases hv : v <;> simp only [ho, hv] at hbody1 ⊢ <;>
            first | (cases hbody1; exact ⟨_, rfl, heq16⟩) | skip
          rename_i upS fs
          have hroot := (shiftedAnnots_at_root heq16.2).2
          rcases stepResult_map_ok_fa hbody1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
          have hfl : ∀ (entries : List (String × Value)) (okA okB : Bool) (ksA ksB : List String)
              (anA anB : List Annotation) (erA erB : List ValidationError)
              (st1 : Bool × List String × List Annotation × List ValidationError),
              okA = okB → ksA = ksB → ShiftedAnnots ctx.instanceLocation p2 anA anB →
              foldStep (fun (ok, ks, an, er) (pk, val) =>
                if Annotation.isPropEvaluatedAt a1_16.annots ctx.instanceLocation pk then .ok (ok, ks, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push pk)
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
                st1.1 = st2.1 ∧ st1.2.1 = st2.2.1 ∧ ShiftedAnnots ctx.instanceLocation p2 st1.2.2.1 st2.2.2.1 := by
            intro entries; induction entries with
            | nil => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 hf; cases hf; exact ⟨_, rfl, h1, h2, h3⟩
            | cons kv rest ihr =>
              rcases kv with ⟨pk, val⟩
              intro okA okB ksA ksB anA anB erA erB st1 h1 h2 h3 hf
              simp only [foldStep] at hf ⊢
              have hev : Annotation.isPropEvaluatedAt a1_16.annots ctx.instanceLocation pk =
                         Annotation.isPropEvaluatedAt a2_16.annots c2.instanceLocation pk := hroot pk
              rw [hev] at hf
              cases hbit : Annotation.isPropEvaluatedAt a2_16.annots c2.instanceLocation pk with
              | true => simp only [hbit, ↓reduceIte, StepResult.bind] at hf ⊢; exact ihr _ _ _ _ _ _ _ _ st1 h1 h2 h3 hf
              | false =>
                simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
                rcases stepResult_map_ok_fa hm with ⟨r1, hr1, rfl⟩
                rcases hrec_push ["unevaluatedProperties"] pk upS val r1 hr1 with ⟨r2, hr2, hv, hsh⟩
                simp only [hr2, StepResult.map, StepResult.bind]; rw [hv] at hrest
                cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest ⊢
                · exact ihr _ _ _ _ _ _ _ _ st1 rfl (by rw [h2]) h3 hrest
                · exact ihr _ _ _ _ _ _ _ _ st1 h1 (by rw [h2]) (shiftedAnnots_append h3 hsh) hrest
          rcases hfl fs true true [] [] [] [] [] [] _ rfl rfl (shiftedAnnots_nil _ _) hfl1 with
            ⟨⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanE⟩
          (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
          dsimp only at hokE hksE; subst hokE; subst hksE
          cases ok1 with
          | false => exact ⟨rfl, heq16.2⟩
          | true => exact hacc_addAnnots (hacc_addAnnots heq16 hanE) (shiftedAnnots_singleton _ _ _ _ _ _)
      rcases hbody with ⟨acc2, hbody2, hvalEq, hanEq⟩
      rw [hbody2, StepResult.map]
      refine ⟨_, rfl, ?_⟩
      rw [hvalEq]
      cases acc2.valid with
      | true =>
        simp only [↓reduceIte, EvalOutcome.pass]
        exact ⟨trivial, shiftedAnnots_append hanEq (collectDirectAnnotations_shifted ctx c2 rfl o v)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
        exact ⟨trivial, shiftedAnnots_nil _ _⟩

/-- Corollary: `Validates` is completely independent of `ctx.instanceLocation`. -/
theorem validates_instanceLocation_irrel (reg : Registry) (ctx : EvalCtx)
    (p2 : JsonPointer) (s : Schema) (v : Value) :
    Validates reg ctx s v ↔ Validates reg (ctx.withInstanceLoc p2) s v := by
  constructor
  · rintro ⟨out1, ⟨n, hn⟩, hv1⟩
    rcases evalFuel_instanceLocation_shift reg n ctx p2 s v out1 hn with ⟨out2, hn2, hveq, _⟩
    exact ⟨out2, ⟨n, hn2⟩, by rw [← hveq, hv1]⟩
  · rintro ⟨out2, ⟨n, hn⟩, hv2⟩
    rcases evalFuel_instanceLocation_shift reg n (ctx.withInstanceLoc p2) ctx.instanceLocation s v out2 hn with
      ⟨out1, hn1, hveq, _⟩
    have hctx : (ctx.withInstanceLoc p2).withInstanceLoc ctx.instanceLocation = ctx := by
      cases ctx; rfl
    rw [hctx] at hn1
    exact ⟨out1, ⟨n, hn1⟩, by rw [← hveq, hv2]⟩

/-! ### Part 2: Standard Schemas (`NoSpoofedUnknown`) & `ItemsPrefixOrEqv` Shape Theorem -/

/-- True iff `k` is one of the 8 evaluation-annotation keywords read by `unevaluatedItems`
or `unevaluatedProperties`. -/
def isEvalAnnotKeyword (k : String) : Bool :=
  k == "prefixItems" || k == "items" || k == "contains" || k == "unevaluatedItems" ||
  k == "properties" || k == "patternProperties" || k == "additionalProperties" ||
  k == "unevaluatedProperties"

/-- True iff `o.unknown` does not spoof any evaluation-annotation keyword (holds automatically
for every schema object produced by `Schema.fromValue`). -/
def objUnknownClean (o : SchemaObj) : Bool :=
  o.unknown.all (fun (k, _) => !isEvalAnnotKeyword k)

mutual
/-- True iff no schema object inside `s` spoofs an evaluation-annotation keyword in `unknown`. -/
def schemaNoSpoofedUnknown : Schema → Bool
  | .bool _ => true
  | .obj o => objNoSpoofedUnknown o

/-- Structural check that a `SchemaObj` spoofs no evaluation-annotation keywords in `unknown`. -/
def objNoSpoofedUnknown : SchemaObj → Bool
  | { allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties,
      additionalProperties, propertyNames, unevaluatedItems, unevaluatedProperties, unknown, .. } =>
    unknown.all (fun (k, _) => !isEvalAnnotKeyword k) &&
    optListNSU allOf && optListNSU anyOf && optListNSU oneOf &&
    optNSU «not» && optNSU «if» && optNSU «then» && optNSU «else» &&
    optAssocNSU dependentSchemas && optListNSU prefixItems &&
    optNSU items && optNSU contains &&
    optAssocNSU properties && optAssocNSU patternProperties &&
    optNSU additionalProperties && optNSU propertyNames &&
    optNSU unevaluatedItems && optNSU unevaluatedProperties

/-- Lift `schemaNoSpoofedUnknown` to `Option Schema`. -/
def optNSU : Option Schema → Bool
  | none => true
  | some s => schemaNoSpoofedUnknown s

/-- Lift `schemaNoSpoofedUnknown` to `List Schema`. -/
def listNSU : List Schema → Bool
  | [] => true
  | s :: rest => schemaNoSpoofedUnknown s && listNSU rest

/-- Lift `schemaNoSpoofedUnknown` to `Option (List Schema)`. -/
def optListNSU : Option (List Schema) → Bool
  | none => true
  | some ss => listNSU ss

/-- Lift `schemaNoSpoofedUnknown` to `List (String × Schema)`. -/
def assocNSU : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => schemaNoSpoofedUnknown s && assocNSU rest

/-- Lift `schemaNoSpoofedUnknown` to `Option (List (String × Schema))`. -/
def optAssocNSU : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => assocNSU ps
end

theorem objNoSpoofedUnknown_unfold (o : SchemaObj) :
    objNoSpoofedUnknown o =
      (objUnknownClean o &&
       optListNSU o.allOf && optListNSU o.anyOf && optListNSU o.oneOf &&
       optNSU o.«not» && optNSU o.«if» && optNSU o.«then» && optNSU o.«else» &&
       optAssocNSU o.dependentSchemas && optListNSU o.prefixItems &&
       optNSU o.items && optNSU o.contains &&
       optAssocNSU o.properties && optAssocNSU o.patternProperties &&
       optNSU o.additionalProperties && optNSU o.propertyNames &&
       optNSU o.unevaluatedItems && optNSU o.unevaluatedProperties) := by
  cases o; rfl

theorem listNSU_mem {ss : List Schema} (h : listNSU ss = true) {s : Schema} (hm : s ∈ ss) :
    schemaNoSpoofedUnknown s = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    rw [listNSU.eq_def] at h
    simp only [Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

theorem assocNSU_mem {ps : List (String × Schema)} (h : assocNSU ps = true)
    {k : String} {s : Schema} (hm : (k, s) ∈ ps) :
    schemaNoSpoofedUnknown s = true := by
  induction ps with
  | nil => cases hm
  | cons kv rest ih =>
    rcases kv with ⟨k', x⟩
    rw [assocNSU.eq_def] at h
    simp only [Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

/-- True iff all sibling subschemas and `unknown` fields of an `ObjFrame` contain no spoofed
evaluation-annotation keywords (regardless of what is plugged into the hole!). -/
def ObjFrame.noSpoofedUnknown (f : ObjFrame) : Bool :=
  schemaNoSpoofedUnknown (Schema.obj (f.plug (.bool true)))

/-- True iff every frame of a `SchemaCtx` satisfies `noSpoofedUnknown`. -/
def SchemaCtx.noSpoofedUnknown : SchemaCtx → Bool
  | .hole => true
  | .frame f inner => f.noSpoofedUnknown && inner.noSpoofedUnknown

/-- A `Registry` is standard (`RegistryNoSpoofedUnknown`) iff every `$ref`/`$dynamicRef` target
it resolves satisfies `schemaNoSpoofedUnknown = true`. -/
def RegistryNoSpoofedUnknown (reg : Registry) : Prop :=
  (∀ scope dialect refStr target,
    reg.resolveRef scope dialect refStr = some target →
    schemaNoSpoofedUnknown target.schema = true) ∧
  (∀ scope dialect drefStr target,
    reg.resolveDynamicRef scope dialect drefStr = some target →
    schemaNoSpoofedUnknown target.schema = true)

private theorem resolveRefGeneral_empty (scope : DynamicScope) (dialect : Dialect) (refStr : String) :
    Registry.empty.resolveRefGeneral scope dialect refStr = none := by
  unfold Registry.resolveRefGeneral Registry.empty
  simp

private theorem resolveRef_empty (scope : DynamicScope) (dialect : Dialect) (refStr : String) :
    Registry.empty.resolveRef scope dialect refStr = none := by
  unfold Registry.resolveRef
  split
  · simp [Registry.empty]; exact resolveRefGeneral_empty scope dialect refStr
  · cases Registry.parseSimpleDefRef refStr with
    | none => exact resolveRefGeneral_empty scope dialect refStr
    | some _ => simp [Registry.empty]; exact resolveRefGeneral_empty scope dialect refStr

private theorem findOutermostDynamicAnchor_empty (frames : List ScopeFrame) (name : String) :
    Registry.empty.findOutermostDynamicAnchor frames name = none := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
    unfold Registry.findOutermostDynamicAnchor
    simp only [List.findSome?_cons, Registry.empty]
    have hget : (({} : Std.HashMap String Resource).get? f.baseUri) = none := by simp
    rw [hget]
    exact ih

theorem registryNoSpoofedUnknown_empty : RegistryNoSpoofedUnknown Registry.empty := by
  constructor
  · intro scope dialect refStr target h
    rw [resolveRef_empty] at h; cases h
  · intro scope dialect drefStr target h
    unfold Registry.resolveDynamicRef at h
    cases dialect with
    | v1 =>
      simp only [findOutermostDynamicAnchor_empty] at h; cases h
    | draft202012 =>
      dsimp only at h
      cases hfr : (Url.RFC3986.splitFragment (Url.RFC3986.resolve scope.currentBaseUri drefStr)).2 with
      | none =>
        rw [hfr] at h; dsimp only at h; rw [resolveRef_empty] at h; cases h
      | some frag =>
        rw [hfr] at h; dsimp only at h
        split at h
        · simp [Registry.empty] at h
        · rw [resolveRef_empty] at h; cases h

/-- An annotation list has `ItemsPrefixOrEqv` shape at `(loc, xs)` iff the evaluated indices
on `xs` are the union of a downward-closed prefix `{j | j < m}` and a `Value.eqv`-invariant
element predicate `P`. -/
def ItemsPrefixOrEqv (an : List Annotation) (loc : JsonPointer) (xs : List Value) : Prop :=
  ∃ (m : Nat) (P : Value → Prop),
    (∀ u v, u.WellFormed → v.WellFormed → u.eqv v → (P u ↔ P v)) ∧
    ∀ (j : Nat) (_ : j < xs.length),
      Annotation.isItemEvaluatedAt an loc j = true ↔ (j < m ∨ P xs[j])

theorem itemsPrefixOrEqv_nil (loc : JsonPointer) (xs : List Value) :
    ItemsPrefixOrEqv [] loc xs :=
  ⟨0, fun _ => False, fun _ _ _ _ _ => Iff.rfl, fun j _ => by simp [Annotation.isItemEvaluatedAt]⟩

theorem itemsPrefixOrEqv_of_false {an : List Annotation} {loc : JsonPointer} {xs : List Value}
    (h : ∀ j, j < xs.length → Annotation.isItemEvaluatedAt an loc j = false) :
    ItemsPrefixOrEqv an loc xs :=
  ⟨0, fun _ => False, fun _ _ _ _ _ => Iff.rfl, fun j hj => by simp [h j hj]⟩

theorem itemsPrefixOrEqv_of_true {an : List Annotation} {loc : JsonPointer} {xs : List Value}
    (h : ∀ j, j < xs.length → Annotation.isItemEvaluatedAt an loc j = true) :
    ItemsPrefixOrEqv an loc xs :=
  ⟨0, fun _ => True, fun _ _ _ _ _ => Iff.rfl, fun j hj => by simp [h j hj]⟩

theorem itemsPrefixOrEqv_of_ne {an : List Annotation} {loc : JsonPointer} {xs : List Value}
    (hne : ∀ a ∈ an, a.instanceLocation ≠ loc) :
    ItemsPrefixOrEqv an loc xs :=
  itemsPrefixOrEqv_of_false (fun j _ => isItemEvaluatedAt_false_of_ne hne j)

theorem itemsPrefixOrEqv_append {a1 a2 : List Annotation} {loc : JsonPointer} {xs : List Value}
    (h1 : ItemsPrefixOrEqv a1 loc xs) (h2 : ItemsPrefixOrEqv a2 loc xs) :
    ItemsPrefixOrEqv (a1 ++ a2) loc xs := by
  rcases h1 with ⟨m1, P1, hinv1, hiff1⟩
  rcases h2 with ⟨m2, P2, hinv2, hiff2⟩
  refine ⟨max m1 m2, fun v => P1 v ∨ P2 v, ?_, ?_⟩
  · intro u v hu hv heq
    dsimp only
    rw [hinv1 u v hu hv heq, hinv2 u v hu hv heq]
  · intro j hj
    rw [Annotation.isItemEvaluatedAt_append, Bool.or_eq_true, hiff1 j hj, hiff2 j hj]
    constructor
    · rintro ((hm | hp) | (hm | hp))
      · exact Or.inl (Nat.lt_of_lt_of_le hm (Nat.le_max_left m1 m2))
      · exact Or.inr (Or.inl hp)
      · exact Or.inl (Nat.lt_of_lt_of_le hm (Nat.le_max_right m1 m2))
      · exact Or.inr (Or.inr hp)
    · rintro (hm | (hp | hp))
      · by_cases hm1 : j < m1
        · exact Or.inl (Or.inl hm1)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr (Or.inr hp)

private theorem decimal_ofNat_div (m : Nat) :
    ((Decimal.ofNat m).mantissa / Decimal.pow10 (Decimal.ofNat m).scale).toNat = m := by
  simp [Decimal.ofNat, Decimal.pow10]

private theorem decimal_ofNat_isInt_nonneg (m : Nat) :
    ((Decimal.ofNat m).isIntegerB && decide ((Decimal.ofNat m).mantissa ≥ 0)) = true := by
  simp [Decimal.ofNat, Decimal.isIntegerB, Decimal.isIntegerFields]

theorem decimal_beqFast_ofNat_iff (a b : Nat) :
    (Decimal.ofNat a).beqFast (Decimal.ofNat b) = true ↔ a = b := by
  rw [Decimal.beqFast_iff_eqv, Decimal.eqv]
  simp [Decimal.ofNat, Decimal.pow10]
  omega

theorem itemsPrefixOrEqv_prefixItems (loc : JsonPointer) (sloc : String) (maxIdx : Nat)
    (b : Bool) (xs : List Value) :
    ItemsPrefixOrEqv
      [⟨loc, sloc, "prefixItems", if b then .bool true else .num (Decimal.ofNat maxIdx)⟩]
      loc xs := by
  cases b with
  | true =>
    exact itemsPrefixOrEqv_of_true (fun j _ => by
      simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt])
  | false =>
    refine ⟨maxIdx + 1, fun _ => False, fun _ _ _ _ _ => Iff.rfl, fun j _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Annotation.isItemEvaluatedAt, List.any_cons,
      List.any_nil, Bool.or_false, Annotation.evaluatesItemAt, bne_self_eq_false,
      decimal_ofNat_isInt_nonneg, decimal_ofNat_div, decide_eq_true_eq, or_false]
    omega

theorem itemsPrefixOrEqv_items_true (loc : JsonPointer) (sloc : String) (xs : List Value) :
    ItemsPrefixOrEqv [⟨loc, sloc, "items", .bool true⟩] loc xs :=
  itemsPrefixOrEqv_of_true (fun j _ => by
    simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt])

theorem itemsPrefixOrEqv_unevaluatedItems_true (loc : JsonPointer) (sloc : String) (xs : List Value) :
    ItemsPrefixOrEqv [⟨loc, sloc, "unevaluatedItems", .bool true⟩] loc xs :=
  itemsPrefixOrEqv_of_true (fun j _ => by
    simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt])

theorem collectDirectAnnotations_item_false (ctx : EvalCtx) (o : SchemaObj) (v : Value)
    (hclean : objUnknownClean o = true) (loc : JsonPointer) (idx : Nat) :
    Annotation.isItemEvaluatedAt (collectDirectAnnotations ctx o v) loc idx = false := by
  have hkw : ∀ (sloc kw : String) (val : Value),
      isEvalAnnotKeyword kw = false →
      Annotation.isItemEvaluatedAt [⟨ctx.instanceLocation, sloc, kw, val⟩] loc idx = false := by
    intro sloc kw val hk
    simp only [Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
      Annotation.evaluatesItemAt]
    split
    · rfl
    · simp only [isEvalAnnotKeyword, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _⟩
      cases val <;> split <;> simp_all
  have happ : ∀ {a b : List Annotation},
      Annotation.isItemEvaluatedAt a loc idx = false →
      Annotation.isItemEvaluatedAt b loc idx = false →
      Annotation.isItemEvaluatedAt (a ++ b) loc idx = false := by
    intro a b ha hb; simp [Annotation.isItemEvaluatedAt_append, ha, hb]
  unfold collectDirectAnnotations
  refine happ (happ (happ ?_ ?_) ?_) ?_
  · split
    · rfl
    · refine happ (happ (happ (happ (happ (happ ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · cases o.title with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.description with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.default with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.deprecated with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.readOnly with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.writeOnly with | none => rfl | some _ => exact hkw _ _ _ rfl
      · cases o.examples with | none => rfl | some _ => exact hkw _ _ _ rfl
  · split
    · rfl
    · cases o.format with | none => rfl | some _ => exact hkw _ _ _ rfl
  · split
    · rfl
    · cases v with
      | str _ =>
        refine happ (happ ?_ ?_) ?_
        · cases o.contentEncoding with | none => rfl | some _ => exact hkw _ _ _ rfl
        · cases o.contentMediaType with | none => rfl | some _ => exact hkw _ _ _ rfl
        · cases o.contentMediaType <;> cases o.contentSchema
          · rfl
          · rfl
          · rfl
          · exact hkw _ _ _ rfl
      | _ => rfl
  · have hlist : ∀ (us : List (String × Value)),
        us.all (fun (k, _) => !isEvalAnnotKeyword k) = true →
        Annotation.isItemEvaluatedAt
          (us.map fun (k, val) => ⟨ctx.instanceLocation, ctx.schemaLocation, k, val⟩) loc idx = false := by
      intro us
      induction us with
      | nil => intro _; rfl
      | cons kv rest ih =>
        intro hu
        rcases kv with ⟨k, val⟩
        simp only [List.all_cons, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
        exact happ (hkw _ k val hu.1) (ih hu.2)
    exact hlist o.unknown hclean

private theorem contains_annots_shape (reg : Registry) (k : Nat) (ctx : EvalCtx)
    (contS : Schema) (xs : List Value)
    (matchedIdxs : List Nat) (aCont : List Annotation)
    (hfl : foldStepIdx (fun (idxs, an) i item =>
        let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc
          (ctx.instanceLocation.pushIndex i)
        (evalFuel reg k subCtx contS item).map fun res =>
          if res.valid then (idxs ++ [i], an ++ res.annotations)
          else (idxs, an)) 0 ([], []) xs = .ok (matchedIdxs, aCont)) :
    ItemsPrefixOrEqv
      [⟨ctx.instanceLocation, ctx.schemaLocation, "contains",
        .arr (matchedIdxs.map fun i => .num (Decimal.ofNat i))⟩]
      ctx.instanceLocation xs := by
  let baseCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc JsonPointer.empty
  let P (w : Value) : Prop :=
    ∃ r, evalFuel reg k baseCtx contS w = .ok r ∧ r.valid = true
  have hP_inv : ∀ u v, u.WellFormed → v.WellFormed → u.eqv v → (P u ↔ P v) := by
    intro u v hu hv heq
    constructor
    · rintro ⟨r1, hr1, hv1⟩
      rcases evalFuel_of_value_eqv reg k baseCtx contS r1 hu hv heq hr1 with ⟨r2, hr2, hveq, _⟩
      exact ⟨r2, hr2, hveq ▸ hv1⟩
    · rintro ⟨r2, hr2, hv2⟩
      rcases evalFuel_of_value_eqv reg k baseCtx contS r2 hv hu (Value.eqv_symm heq) hr2 with ⟨r1, hr1, hveq, _⟩
      exact ⟨r1, hr1, hveq ▸ hv2⟩
  -- Relate `j ∈ matchedIdxs` directly to `P xs[j]` via `evalFuel_instanceLocation_shift`
  have hmem_iff : ∀ (ys : List Value) (start : Nat) (init : List Nat) (an0 : List Annotation)
      (resIdxs : List Nat) (resAn : List Annotation),
      foldStepIdx (fun (idxs, an) i item =>
        let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc
          (ctx.instanceLocation.pushIndex i)
        (evalFuel reg k subCtx contS item).map fun res =>
          if res.valid then (idxs ++ [i], an ++ res.annotations)
          else (idxs, an)) start (init, an0) ys = .ok (resIdxs, resAn) →
      ∀ (j : Nat), j ∈ resIdxs ↔
        (j ∈ init ∨ ∃ (d : Nat) (hd : d < ys.length), j = start + d ∧ P ys[d]) := by
    intro ys
    induction ys with
    | nil =>
      intro start init an0 resIdxs resAn hf j
      cases hf
      simp
    | cons item rest ih =>
      intro start init an0 resIdxs resAn hf j
      simp only [foldStepIdx] at hf
      rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
      rcases stepResult_map_ok_fa hm with ⟨r, hr, rfl⟩
      have hP_item : r.valid = true ↔ P item := by
        constructor
        · intro hrv
          rcases evalFuel_instanceLocation_shift reg k _ JsonPointer.empty contS item r hr with
            ⟨r0, hr0, hveq, _⟩
          rw [withInstanceLoc_withInstanceLoc] at hr0
          exact ⟨r0, hr0, hveq ▸ hrv⟩
        · rintro ⟨r0, hr0, hr0v⟩
          rcases evalFuel_instanceLocation_shift reg k baseCtx
            (ctx.instanceLocation.pushIndex start) contS item r0 hr0 with ⟨r', hr', hveq, _⟩
          rw [withInstanceLoc_withInstanceLoc] at hr'
          have hreq : r = r' := by rw [hr] at hr'; exact StepResult.ok.inj hr'
          subst hreq; exact hveq.symm.trans hr0v
      cases hrv : r.valid with
      | true =>
        simp only [hrv, ↓reduceIte] at hrest
        rw [ih (start + 1) (init ++ [start]) (an0 ++ r.annotations) resIdxs resAn hrest j]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((hj | rfl) | ⟨d, hd, rfl, hPd⟩)
          · exact Or.inl hj
          · exact Or.inr ⟨0, by simp, by omega, hP_item.mp hrv⟩
          · exact Or.inr ⟨d + 1, by simp; omega, by omega, hPd⟩
        · rintro (hj | ⟨d, hd, rfl, hPd⟩)
          · exact Or.inl (Or.inl hj)
          · cases d with
            | zero => exact Or.inl (Or.inr (by omega))
            | succ d' => exact Or.inr ⟨d', by simp at hd; omega, by omega, hPd⟩
      | false =>
        simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest
        rw [ih (start + 1) init an0 resIdxs resAn hrest j]
        constructor
        · rintro (hj | ⟨d, hd, rfl, hPd⟩)
          · exact Or.inl hj
          · exact Or.inr ⟨d + 1, by simp; omega, by omega, hPd⟩
        · rintro (hj | ⟨d, hd, rfl, hPd⟩)
          · exact Or.inl hj
          · cases d with
            | zero =>
              have htrue : r.valid = true := hP_item.mpr hPd
              rw [hrv] at htrue; cases htrue
            | succ d' => exact Or.inr ⟨d', by simp at hd; omega, by omega, hPd⟩
  refine ⟨0, P, hP_inv, fun j hj => ?_⟩
  simp only [Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
    Annotation.evaluatesItemAt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_true, List.mem_map, Nat.not_lt_zero, false_or]
  constructor
  · rintro ⟨v', ⟨idx, hidx, rfl⟩, hbeq⟩
    have heq : idx = j := (decimal_beqFast_ofNat_iff idx j).mp hbeq
    subst heq
    rcases (hmem_iff xs 0 [] [] matchedIdxs aCont hfl idx).mp hidx with hnil | ⟨d, hd, heq', hPd⟩
    · cases hnil
    · simp only [Nat.zero_add] at heq'; subst heq'; exact hPd
  · intro hPj
    have hmem : j ∈ matchedIdxs :=
      (hmem_iff xs 0 [] [] matchedIdxs aCont hfl j).mpr (Or.inr ⟨j, hj, by omega, hPj⟩)
    exact ⟨.num (Decimal.ofNat j), ⟨j, hmem, rfl⟩, (decimal_beqFast_ofNat_iff j j).mpr rfl⟩

/--
**Standard-Schema Item-Annotation Shape Theorem**:
For any standard (`NoSpoofedUnknown`) schema `s`, standard registry `reg`, and array `xs`,
the set of indices evaluated at `ctx.instanceLocation` by `evalFuel reg n ctx s (.arr xs)`
always has `ItemsPrefixOrEqv` shape (a union of a downward-closed prefix and a `Value.eqv`-invariant
element predicate).
-/
theorem evalFuel_std_items_shape (reg : Registry) (hreg : RegistryNoSpoofedUnknown reg) :
    ∀ (n : Nat) (ctx : EvalCtx) (s : Schema) (xs : List Value) (out : EvalOutcome),
      schemaNoSpoofedUnknown s = true →
      evalFuel reg n ctx s (.arr xs) = .ok out →
      ItemsPrefixOrEqv out.annotations ctx.instanceLocation xs := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro ctx s xs out hnsu hok
    cases s with
    | bool b =>
      cases b <;> simp only [evalFuel, evalNode, StepResult.ok.injEq] at hok <;>
        subst hok <;> exact itemsPrefixOrEqv_nil _ _
    | obj o =>
      rw [schemaNoSpoofedUnknown.eq_def] at hnsu
      dsimp only at hnsu
      rw [objNoSpoofedUnknown_unfold] at hnsu
      simp only [Bool.and_eq_true] at hnsu
      rcases hnsu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hclean, hall⟩, hany⟩, hone⟩, _⟩, hif⟩, hthen⟩, helse⟩,
        _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      simp only [evalFuel, evalNode] at hok
      rcases stepResult_map_ok_fa hok with ⟨acc, hbody, rfl⟩
      have hsub_push : ∀ (c' : EvalCtx) (tok : String) (sub : Schema) (w : Value) (r : EvalOutcome),
          evalFuel reg k (c'.withInstanceLoc (ctx.instanceLocation.push tok)) sub w = .ok r →
          ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
        intro c' tok sub w r hr
        exact itemsPrefixOrEqv_of_ne (fun a ha => ptrPrefix_push_ne (evalFuel_annots_prefix reg k _ sub w r hr a ha))
      have hacc : ItemsPrefixOrEqv acc.annots ctx.instanceLocation xs := by
        unfold evalObjBody at hbody
        rcases stepResult_bind_ok_fa hbody with ⟨a1, hs1, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a2, hs2, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a3, hs3, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a4, hs4, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a5, hs5, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a6, hs6, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a7, hs7, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a8, hs8, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a9, hs9, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a10, hs10, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a11, hs11, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a12, hs12, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a13, hs13, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a14, hs14, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a15, hs15, hbody⟩
        rcases stepResult_bind_ok_fa hbody with ⟨a16, hs16, hs17⟩
        have h0 : ItemsPrefixOrEqv ([] : List Annotation) ctx.instanceLocation xs :=
          itemsPrefixOrEqv_nil _ _
        -- 1. ref
        have h1 : ItemsPrefixOrEqv a1.annots ctx.instanceLocation xs := by
          unfold evalRefStep at hs1; split at hs1
          · cases hs1; exact h0
          · cases ho : o.ref with
            | none => rw [ho] at hs1; cases hs1; exact h0
            | some refStr =>
              rw [ho] at hs1; dsimp only at hs1
              cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
              | none => rw [hres] at hs1; cases hs1
              | some target =>
                rw [hres] at hs1; dsimp only at hs1
                rcases stepResult_map_ok_fa hs1 with ⟨r, hr, rfl⟩
                unfold ObjAcc.mergeOutcome; split
                · exact itemsPrefixOrEqv_append h0 (ih (ctx.fromResolved target) target.schema xs r (hreg.1 _ _ _ _ hres) hr)
                · exact h0
        -- 2. dynamicRef
        have h2 : ItemsPrefixOrEqv a2.annots ctx.instanceLocation xs := by
          unfold evalDynamicRefStep at hs2; split at hs2
          · cases hs2; exact h1
          · cases ho : o.dynamicRef with
            | none => rw [ho] at hs2; cases hs2; exact h1
            | some drefStr =>
              rw [ho] at hs2; dsimp only at hs2
              cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
              | none => rw [hres] at hs2; cases hs2
              | some target =>
                rw [hres] at hs2; dsimp only at hs2
                rcases stepResult_map_ok_fa hs2 with ⟨r, hr, rfl⟩
                unfold ObjAcc.mergeOutcome; split
                · exact itemsPrefixOrEqv_append h1 (ih (ctx.fromResolved target) target.schema xs r (hreg.2 _ _ _ _ hres) hr)
                · exact h1
        -- Helper for list combinators (allOf / anyOf / oneOf)
        have hlist_step : ∀ {σ : Type} (kw : String) (ss : List Schema) (hss : listNSU ss = true)
            (getAn : σ → List Annotation) (upd : σ → EvalOutcome → σ)
            (hupd : ∀ st r, ItemsPrefixOrEqv (getAn st) ctx.instanceLocation xs →
              ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs →
              ItemsPrefixOrEqv (getAn (upd st r)) ctx.instanceLocation xs)
            (init stf : σ),
            ItemsPrefixOrEqv (getAn init) ctx.instanceLocation xs →
            foldStepIdx (fun st i sub =>
              (evalFuel reg k (ctx.enterSubschema reg [kw, toString i] sub) sub (.arr xs)).map (upd st))
              0 init ss = .ok stf →
            ItemsPrefixOrEqv (getAn stf) ctx.instanceLocation xs := by
          intro σ kw ss hss getAn upd hupd init stf hinit hfl
          have hloop : ∀ (ys : List Schema) (idx : Nat) (st st' : σ),
              listNSU ys = true → ItemsPrefixOrEqv (getAn st) ctx.instanceLocation xs →
              foldStepIdx (fun s i sub =>
                (evalFuel reg k (ctx.enterSubschema reg [kw, toString i] sub) sub (.arr xs)).map (upd s))
                idx st ys = .ok st' →
              ItemsPrefixOrEqv (getAn st') ctx.instanceLocation xs := by
            intro ys; induction ys with
            | nil => intro _ _ _ _ hs hf; cases hf; exact hs
            | cons sub rest ihr =>
              intro idx st st' hy hs hf
              rw [listNSU.eq_def] at hy; simp only [Bool.and_eq_true] at hy
              simp only [foldStepIdx] at hf
              rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
              rcases stepResult_map_ok_fa hm with ⟨r, hr, rfl⟩
              have hrsh : ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
                have hsh := ih (ctx.enterSubschema reg [kw, toString idx] sub) sub xs r hy.1 hr
                rwa [enterSubschema_instanceLocation] at hsh
              exact ihr (idx + 1) _ st' hy.2 (hupd st r hs hrsh) hrest
          exact hloop ss 0 init stf hss hinit hfl
        -- 3. allOf
        have h3 : ItemsPrefixOrEqv a3.annots ctx.instanceLocation xs := by
          unfold evalAllOfStep at hs3; split at hs3
          · cases hs3; exact h2
          · cases ho : o.allOf with
            | none => rw [ho] at hs3; cases hs3; exact h2
            | some subs =>
              rw [ho] at hs3 hall; rw [optListNSU.eq_def] at hall; dsimp only at hs3
              rcases stepResult_map_ok_fa hs3 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                hlist_step "allOf" subs hall (fun s => s.2.1)
                  (fun (ok, an, er) r => if r.valid then (ok, an ++ r.annotations, er) else (false, an, er ++ r.errors))
                  (fun ⟨_, an0, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  (true, [], []) (ok, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · exact itemsPrefixOrEqv_append h2 han
              · exact h2
        -- 4. anyOf
        have h4 : ItemsPrefixOrEqv a4.annots ctx.instanceLocation xs := by
          unfold evalAnyOfStep at hs4; split at hs4
          · cases hs4; exact h3
          · cases ho : o.anyOf with
            | none => rw [ho] at hs4; cases hs4; exact h3
            | some subs =>
              rw [ho] at hs4 hany; rw [optListNSU.eq_def] at hany; dsimp only at hs4
              rcases stepResult_map_ok_fa hs4 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                hlist_step "anyOf" subs hany (fun s => s.2.1)
                  (fun (ok, an, er) r => if r.valid then (true, an ++ r.annotations, er) else (ok, an, er ++ r.errors))
                  (fun ⟨_, an0, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  (false, [], []) (ok, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · exact itemsPrefixOrEqv_append h3 han
              · exact h3
        -- 5. oneOf
        have h5 : ItemsPrefixOrEqv a5.annots ctx.instanceLocation xs := by
          unfold evalOneOfStep at hs5; split at hs5
          · cases hs5; exact h4
          · cases ho : o.oneOf with
            | none => rw [ho] at hs5; cases hs5; exact h4
            | some subs =>
              rw [ho] at hs5 hone; rw [optListNSU.eq_def] at hone; dsimp only at hs5
              rcases stepResult_map_ok_fa hs5 with ⟨⟨cnt, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                hlist_step "oneOf" subs hone (fun s => s.2.1)
                  (fun (cnt, an, er) r => if r.valid then (cnt + 1, an ++ r.annotations, er) else (cnt, an, er ++ r.errors))
                  (fun ⟨_, an0, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  (0, [], []) (cnt, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · exact itemsPrefixOrEqv_append h4 han
              · exact h4
        -- 6. not
        have h6 : ItemsPrefixOrEqv a6.annots ctx.instanceLocation xs := by
          unfold evalNotStep at hs6; split at hs6
          · cases hs6; exact h5
          · cases ho : o.«not» with
            | none => rw [ho] at hs6; cases hs6; exact h5
            | some _ => rw [ho] at hs6; rcases stepResult_map_ok_fa hs6 with ⟨r, _, rfl⟩; split <;> exact h5
        -- 7. if/then/else
        have h7 : ItemsPrefixOrEqv a7.annots ctx.instanceLocation xs := by
          unfold evalIfThenElseStep at hs7; split at hs7
          · cases hs7; exact h6
          · cases ho : o.«if» with
            | none => rw [ho] at hs7; cases hs7; exact h6
            | some ifS =>
              rw [ho] at hs7 hif; rw [optNSU.eq_def] at hif; dsimp only at hs7
              rcases stepResult_bind_ok_fa hs7 with ⟨ifR, hifR, hbr⟩
              split at hbr
              · have hifSh : ItemsPrefixOrEqv ifR.annotations ctx.instanceLocation xs := by
                  have h := ih (ctx.enterSubschema reg ["if"] ifS) ifS xs ifR hif hifR
                  rwa [enterSubschema_instanceLocation] at h
                have h6' := itemsPrefixOrEqv_append h6 hifSh
                cases ht : o.«then» with
                | none => rw [ht] at hbr; cases hbr; exact h6'
                | some thenS =>
                  rw [ht] at hbr hthen; rw [optNSU.eq_def] at hthen; dsimp only at hbr
                  rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · have hrSh : ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
                      have h := ih (ctx.enterSubschema reg ["then"] thenS) thenS xs r hthen hr
                      rwa [enterSubschema_instanceLocation] at h
                    exact itemsPrefixOrEqv_append h6' hrSh
                  · exact h6'
              · cases he : o.«else» with
                | none => rw [he] at hbr; cases hbr; exact h6
                | some elseS =>
                  rw [he] at hbr helse; rw [optNSU.eq_def] at helse; dsimp only at hbr
                  rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · have hrSh : ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
                      have h := ih (ctx.enterSubschema reg ["else"] elseS) elseS xs r helse hr
                      rwa [enterSubschema_instanceLocation] at h
                    exact itemsPrefixOrEqv_append h6 hrSh
                  · exact h6
        -- 8. dependentSchemas (no-op on .arr)
        have h8 : ItemsPrefixOrEqv a8.annots ctx.instanceLocation xs := by
          unfold evalDependentSchemasStep at hs8; split at hs8
          · cases hs8; exact h7
          · cases ho : o.dependentSchemas <;> simp only [ho] at hs8 <;> cases hs8 <;> exact h7
        -- 9. prefixItems
        have h9 : ItemsPrefixOrEqv a9.annots ctx.instanceLocation xs := by
          unfold evalPrefixItemsStep at hs9; split at hs9
          · cases hs9; exact h8
          · cases ho : o.prefixItems with
            | none => rw [ho] at hs9; cases hs9; exact h8
            | some ps =>
              rw [ho] at hs9; dsimp only at hs9
              rcases stepResult_map_ok_fa hs9 with ⟨⟨ok, mIdx, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                foldStepIdx_inv (P := fun st => ItemsPrefixOrEqv st.2.2.1 ctx.instanceLocation xs)
                  (fun ⟨_, _, an0, _⟩ i sub _ hst h1' => by
                    cases hxi : xs[i]? with
                    | none => rw [hxi] at h1'; cases h1'; exact hst
                    | some item =>
                      rw [hxi] at h1'
                      rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                      dsimp only; split
                      · exact itemsPrefixOrEqv_append hst (hsub_push _ (toString i) sub item r hr)
                      · exact hst)
                  ps 0 (true, none, [], []) (ok, mIdx, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · cases mIdx with
                | none => exact itemsPrefixOrEqv_append h8 han
                | some maxIdx =>
                  have hpre := itemsPrefixOrEqv_prefixItems ctx.instanceLocation ctx.schemaLocation maxIdx
                    (decide (ps.length ≥ xs.length)) xs
                  by_cases hge : ps.length ≥ xs.length
                  · simp only [hge, decide_true, ↓reduceIte] at hpre ⊢
                    exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append h8 han) hpre
                  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
                    exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append h8 han) hpre
              · exact h8
        -- 10. items
        have h10 : ItemsPrefixOrEqv a10.annots ctx.instanceLocation xs := by
          unfold evalItemsStep at hs10; split at hs10
          · cases hs10; exact h9
          · cases ho : o.items with
            | none => rw [ho] at hs10; cases hs10; exact h9
            | some itemsS =>
              rw [ho] at hs10; dsimp only at hs10
              rcases stepResult_map_ok_fa hs10 with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs := by
                cases hpi : o.prefixItems with
                | none =>
                  rw [hpi] at hfl
                  exact foldStepIdx_inv (P := fun st => ItemsPrefixOrEqv st.2.2.1 ctx.instanceLocation xs)
                    (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                      simp only [Nat.not_lt_zero, ↓reduceIte] at h1'
                      rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                      split
                      · exact itemsPrefixOrEqv_append hst (hsub_push _ (toString i) itemsS item r hr)
                      · exact hst)
                    xs 0 (true, false, [], []) (ok, app, an, er) (itemsPrefixOrEqv_nil _ _) hfl
                | some ps =>
                  rw [hpi] at hfl
                  exact foldStepIdx_inv (P := fun st => ItemsPrefixOrEqv st.2.2.1 ctx.instanceLocation xs)
                    (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                      by_cases hlt : i < ps.length
                      · simp only [hlt, ↓reduceIte, StepResult.ok.injEq] at h1'; subst h1'; exact hst
                      · simp only [hlt, ↓reduceIte] at h1'
                        rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                        split
                        · exact itemsPrefixOrEqv_append hst (hsub_push _ (toString i) itemsS item r hr)
                        · exact hst)
                    xs 0 (true, false, [], []) (ok, app, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · split
                · exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append h9 han)
                    (itemsPrefixOrEqv_items_true ctx.instanceLocation ctx.schemaLocation xs)
                · exact itemsPrefixOrEqv_append h9 han
              · exact h9
        -- 11. contains
        have h11 : ItemsPrefixOrEqv a11.annots ctx.instanceLocation xs := by
          unfold evalContainsStep at hs11; split at hs11
          · cases hs11; exact h10
          · cases ho : o.contains with
            | none => rw [ho] at hs11; cases hs11; exact h10
            | some contS =>
              rw [ho] at hs11; dsimp only at hs11
              rcases stepResult_map_ok_fa hs11 with ⟨⟨idxs, an⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                foldStepIdx_inv (P := fun st => ItemsPrefixOrEqv st.2 ctx.instanceLocation xs)
                  (fun ⟨_, an0⟩ i item _ hst h1' => by
                    rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                    dsimp only; split
                    · exact itemsPrefixOrEqv_append hst (hsub_push _ (toString i) contS item r hr)
                    · exact hst)
                  xs 0 ([], []) (idxs, an) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only
              cases ctx.spec.vocabularies.validation <;> cases o.maxContains <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> split
              all_goals first
                | exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append h10 han)
                    (contains_annots_shape reg k ctx contS xs idxs an hfl)
                | exact h10
        -- 12–15. properties / patternProperties / additionalProperties / propertyNames (no-op on .arr)
        have h12 : ItemsPrefixOrEqv a12.annots ctx.instanceLocation xs := by
          unfold evalPropertiesStep at hs12; split at hs12
          · cases hs12; exact h11
          · cases ho : o.properties <;> simp only [ho] at hs12 <;> cases hs12 <;> exact h11
        have h13 : ItemsPrefixOrEqv a13.annots ctx.instanceLocation xs := by
          unfold evalPatternPropertiesStep at hs13; split at hs13
          · cases hs13; exact h12
          · cases ho : o.patternProperties <;> simp only [ho] at hs13 <;> cases hs13 <;> exact h12
        have h14 : ItemsPrefixOrEqv a14.annots ctx.instanceLocation xs := by
          unfold evalAdditionalPropertiesStep at hs14; split at hs14
          · cases hs14; exact h13
          · cases ho : o.additionalProperties <;> simp only [ho] at hs14 <;> cases hs14 <;> exact h13
        have h15 : ItemsPrefixOrEqv a15.annots ctx.instanceLocation xs := by
          unfold evalPropertyNamesStep at hs15; split at hs15
          · cases hs15; exact h14
          · cases ho : o.propertyNames <;> simp only [ho] at hs15 <;> cases hs15 <;> exact h14
        -- 16. unevaluatedItems
        have h16 : ItemsPrefixOrEqv a16.annots ctx.instanceLocation xs := by
          unfold evalUnevaluatedItemsStep at hs16; split at hs16
          · cases hs16; exact h15
          · cases ho : o.unevaluatedItems with
            | none => rw [ho] at hs16; cases hs16; exact h15
            | some uiS =>
              rw [ho] at hs16; dsimp only at hs16
              rcases stepResult_map_ok_fa hs16 with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                foldStepIdx_inv (P := fun st => ItemsPrefixOrEqv st.2.2.1 ctx.instanceLocation xs)
                  (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
                    split at h1'
                    · cases h1'; exact hst
                    · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
                      dsimp only; split
                      · exact itemsPrefixOrEqv_append hst (hsub_push _ (toString i) uiS item r hr)
                      · exact hst)
                  xs 0 (true, false, [], []) (ok, app, an, er) (itemsPrefixOrEqv_nil _ _) hfl
              dsimp only; split
              · split
                · exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append h15 han)
                    (itemsPrefixOrEqv_unevaluatedItems_true ctx.instanceLocation ctx.schemaLocation xs)
                · exact itemsPrefixOrEqv_append h15 han
              · exact h15
        -- 17. unevaluatedProperties (no-op on .arr)
        unfold evalUnevaluatedPropertiesStep at hs17; split at hs17
        · cases hs17; exact h16
        · cases ho : o.unevaluatedProperties <;> simp only [ho] at hs17 <;> cases hs17 <;> exact h16
      split
      · exact itemsPrefixOrEqv_append hacc
          (itemsPrefixOrEqv_of_false (fun j _ => collectDirectAnnotations_item_false ctx o (.arr xs) hclean _ j))
      · exact itemsPrefixOrEqv_nil _ _

/-! ### Part 3: Local Observational Equivalences & `CoversEqvSuffix` Algebra -/

/-- For an array `xs` and index `i`, `CoversEqvSuffix an loc xs i` holds iff every index `j ≥ i`
whose element is JSON-equivalent to `xs[i]` is marked evaluated at `loc` by `an`. -/
def CoversEqvSuffix (an : List Annotation) (loc : JsonPointer) (xs : List Value) (i : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < xs.length) (hi : i < xs.length),
    i ≤ j → xs[j].eqv xs[i] → Annotation.isItemEvaluatedAt an loc j = true

/-- Union with any `ItemsPrefixOrEqv` annotation list preserves `CoversEqvSuffix` equivalence! -/
theorem coversEqvSuffix_append_itemsPrefixOrEqv {a1 a2 b : List Annotation}
    {loc : JsonPointer} {xs : List Value}
    (hwf : ∀ x ∈ xs, x.WellFormed)
    (hb : ItemsPrefixOrEqv b loc xs)
    (hiff : ∀ i, i < xs.length → (CoversEqvSuffix a1 loc xs i ↔ CoversEqvSuffix a2 loc xs i)) :
    ∀ i, i < xs.length →
      (CoversEqvSuffix (a1 ++ b) loc xs i ↔ CoversEqvSuffix (a2 ++ b) loc xs i) := by
  have hone : ∀ {x y : List Annotation},
      (∀ i, i < xs.length → (CoversEqvSuffix x loc xs i ↔ CoversEqvSuffix y loc xs i)) →
      ∀ i, i < xs.length → CoversEqvSuffix (x ++ b) loc xs i → CoversEqvSuffix (y ++ b) loc xs i := by
    intro x y hxy i hi h1 j hj _ hij heq
    rw [Annotation.isItemEvaluatedAt_append, Bool.or_eq_true]
    cases hbj : Annotation.isItemEvaluatedAt b loc j with
    | true => exact Or.inr rfl
    | false =>
      left
      rcases hb with ⟨m, P, hPinv, hPb⟩
      have hnbj : ¬(j < m ∨ P xs[j]) := by
        intro h; have ht := (hPb j hj).mpr h; rw [hbj] at ht; cases ht
      have hcov_x : CoversEqvSuffix x loc xs j := by
        intro r hr _ hjr heqrj
        have hnr : ¬(r < m ∨ P xs[r]) := by
          rintro (hrm | hPr)
          · exact hnbj (Or.inl (by omega))
          · exact hnbj (Or.inr ((hPinv xs[r] xs[j] (hwf _ (List.getElem_mem hr))
              (hwf _ (List.getElem_mem hj)) heqrj).mp hPr))
        have hbr : Annotation.isItemEvaluatedAt b loc r = false := by
          cases h : Annotation.isItemEvaluatedAt b loc r with
          | false => rfl
          | true => exact absurd ((hPb r hr).mp h) hnr
        have hxr := h1 r hr hi (by omega) (Value.eqv_trans heqrj heq)
        rw [Annotation.isItemEvaluatedAt_append, hbr, Bool.or_false] at hxr
        exact hxr
      exact (hxy j hj).mp hcov_x j hj hj (Nat.le_refl j) (Value.eqv_refl _)
  intro i hi
  exact ⟨hone hiff i hi, hone (fun k hk => (hiff k hk).symm) i hi⟩

/-- If two annotation lists agree on `CoversEqvSuffix` at every index of `xs`, then they leave the
exact same `Value.eqv`-classes of elements unevaluated. -/
theorem coversEqvSuffix_uneval_exists {a1 a2 : List Annotation} {loc : JsonPointer} {xs : List Value}
    (hiff : ∀ i, i < xs.length → (CoversEqvSuffix a1 loc xs i ↔ CoversEqvSuffix a2 loc xs i))
    {j : Nat} (hj : j < xs.length) (h2 : Annotation.isItemEvaluatedAt a2 loc j = false) :
    ∃ (r : Nat) (hr : r < xs.length), xs[r].eqv xs[j] ∧ Annotation.isItemEvaluatedAt a1 loc r = false := by
  have hnc2 : ¬CoversEqvSuffix a2 loc xs j := by
    intro hc
    have ht := hc j hj hj (Nat.le_refl j) (Value.eqv_refl _)
    rw [h2] at ht; cases ht
  have hnc1 : ¬CoversEqvSuffix a1 loc xs j := fun hc => hnc2 ((hiff j hj).mp hc)
  exact Classical.byContradiction fun hnone =>
    hnc1 fun r hr _ _ heqrj => by
      cases h1r : Annotation.isItemEvaluatedAt a1 loc r with
      | true => rfl
      | false => exact absurd ⟨r, hr, heqrj, h1r⟩ hnone

/-- Unified local annotation relation parameterized by `exactMode`:
- `exactMode = true`: exact root property-evaluation on present keys + exact root item-evaluation
  on in-bounds indices (captures unrestricted `SchemaCtx`s with arbitrary `unknown`).
- `exactMode = false`: exact root property-evaluation on present keys + `CoversEqvSuffix` on arrays
  (captures standard JSON Schema `NoSpoofedUnknown` contexts). -/
def LocalAnnotsRel (exactMode : Bool) (loc : JsonPointer) (v : Value)
    (a1 a2 : List Annotation) : Prop :=
  match v with
  | .obj fs =>
    ∀ k, (∃ val, (k, val) ∈ fs) →
      Annotation.isPropEvaluatedAt a1 loc k = Annotation.isPropEvaluatedAt a2 loc k
  | .arr xs =>
    if exactMode then
      ∀ i, i < xs.length →
        Annotation.isItemEvaluatedAt a1 loc i = Annotation.isItemEvaluatedAt a2 loc i
    else
      ∀ i, i < xs.length →
        (CoversEqvSuffix a1 loc xs i ↔ CoversEqvSuffix a2 loc xs i)
  | _ => True

theorem localAnnotsRel_refl (exactMode : Bool) (loc : JsonPointer) (v : Value) (a : List Annotation) :
    LocalAnnotsRel exactMode loc v a a := by
  cases v with
  | obj _ => intro _ _; rfl
  | arr _ => cases exactMode <;> intro _ _ <;> rfl
  | _ => trivial

theorem localAnnotsRel_symm {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : List Annotation} (h : LocalAnnotsRel exactMode loc v a1 a2) :
    LocalAnnotsRel exactMode loc v a2 a1 := by
  cases v with
  | obj fs => intro k hk; exact (h k hk).symm
  | arr xs =>
    cases exactMode with
    | true => intro i hi; exact (h i hi).symm
    | false => intro i hi; exact (h i hi).symm
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_trans {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 a3 : List Annotation}
    (h12 : LocalAnnotsRel exactMode loc v a1 a2) (h23 : LocalAnnotsRel exactMode loc v a2 a3) :
    LocalAnnotsRel exactMode loc v a1 a3 := by
  cases v with
  | obj fs => intro k hk; exact (h12 k hk).trans (h23 k hk)
  | arr xs =>
    cases exactMode with
    | true => intro i hi; exact (h12 i hi).trans (h23 i hi)
    | false => intro i hi; exact (h12 i hi).trans (h23 i hi)
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_append_right {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 b : List Annotation}
    (ha : LocalAnnotsRel exactMode loc v a1 a2)
    (hb : exactMode = false → ∀ xs, v = .arr xs → (∀ x ∈ xs, x.WellFormed) ∧ ItemsPrefixOrEqv b loc xs) :
    LocalAnnotsRel exactMode loc v (a1 ++ b) (a2 ++ b) := by
  cases v with
  | obj fs =>
    intro k hk
    simp only [Annotation.isPropEvaluatedAt_append, ha k hk]
  | arr xs =>
    cases exactMode with
    | true =>
      intro i hi
      simp only [Annotation.isItemEvaluatedAt_append, ha i hi]
    | false =>
      rcases hb rfl xs rfl with ⟨hwf, hsh⟩
      exact coversEqvSuffix_append_itemsPrefixOrEqv hwf hsh ha
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_comm_append {exactMode : Bool} {loc : JsonPointer} {v : Value}
    (a b : List Annotation) :
    LocalAnnotsRel exactMode loc v (a ++ b) (b ++ a) := by
  cases v with
  | obj fs =>
    intro k _
    simp only [Annotation.isPropEvaluatedAt_append, Bool.or_comm]
  | arr xs =>
    cases exactMode with
    | true =>
      intro i _
      simp only [Annotation.isItemEvaluatedAt_append, Bool.or_comm]
    | false =>
      intro i _
      constructor <;> intro hc j hj hi hij heq <;>
        have h := hc j hj hi hij heq <;>
        simpa only [Annotation.isItemEvaluatedAt_append, Bool.or_comm] using h
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_append_left {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 b : List Annotation}
    (ha : LocalAnnotsRel exactMode loc v a1 a2)
    (hb : exactMode = false → ∀ xs, v = .arr xs → (∀ x ∈ xs, x.WellFormed) ∧ ItemsPrefixOrEqv b loc xs) :
    LocalAnnotsRel exactMode loc v (b ++ a1) (b ++ a2) :=
  localAnnotsRel_trans (localAnnotsRel_comm_append b a1)
    (localAnnotsRel_trans (localAnnotsRel_append_right ha hb) (localAnnotsRel_comm_append a2 b))

theorem localAnnotsRel_append_ne {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 b1 b2 : List Annotation}
    (ha : LocalAnnotsRel exactMode loc v a1 a2)
    (hb1 : ∀ a ∈ b1, a.instanceLocation ≠ loc)
    (hb2 : ∀ a ∈ b2, a.instanceLocation ≠ loc) :
    LocalAnnotsRel exactMode loc v (a1 ++ b1) (a2 ++ b2) := by
  cases v with
  | obj fs =>
    intro k hk
    simp only [Annotation.isPropEvaluatedAt_append,
      isPropEvaluatedAt_false_of_ne hb1, isPropEvaluatedAt_false_of_ne hb2, Bool.or_false]
    exact ha k hk
  | arr xs =>
    cases exactMode with
    | true =>
      intro i hi
      simp only [Annotation.isItemEvaluatedAt_append,
        isItemEvaluatedAt_false_of_ne hb1, isItemEvaluatedAt_false_of_ne hb2, Bool.or_false]
      exact ha i hi
    | false =>
      intro i hi
      have h1 : CoversEqvSuffix (a1 ++ b1) loc xs i ↔ CoversEqvSuffix a1 loc xs i := by
        constructor <;> intro hc j hj hi' hij heq
        · have h := hc j hj hi' hij heq
          rwa [Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_false_of_ne hb1, Bool.or_false] at h
        · rw [Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_false_of_ne hb1, Bool.or_false]
          exact hc j hj hi' hij heq
      have h2 : CoversEqvSuffix (a2 ++ b2) loc xs i ↔ CoversEqvSuffix a2 loc xs i := by
        constructor <;> intro hc j hj hi' hij heq
        · have h := hc j hj hi' hij heq
          rwa [Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_false_of_ne hb2, Bool.or_false] at h
        · rw [Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_false_of_ne hb2, Bool.or_false]
          exact hc j hj hi' hij heq
      exact h1.trans ((ha i hi).trans h2.symm)
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_of_annotsEvalEquiv {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : List Annotation} (h : Annotation.AnnotsEvalEquiv a1 a2) :
    LocalAnnotsRel exactMode loc v a1 a2 := by
  cases v with
  | obj fs => intro k _; exact h.2 loc k
  | arr xs =>
    cases exactMode with
    | true => intro i _; exact h.1 loc i
    | false =>
      intro i _
      constructor <;> intro hc j hj hi' hij heq
      · rw [← h.1 loc j]; exact hc j hj hi' hij heq
      · rw [h.1 loc j]; exact hc j hj hi' hij heq
  | null | bool _ | num _ | str _ => trivial

theorem localAnnotsRel_of_shifted {exactMode : Bool} {p1 p2 : JsonPointer} {v : Value}
    {a1 a2 b1 b2 : List Annotation}
    (hs1 : ShiftedAnnots p1 p2 a1 b1) (hs2 : ShiftedAnnots p1 p2 a2 b2)
    (h : LocalAnnotsRel exactMode p1 v a1 a2) :
    LocalAnnotsRel exactMode p2 v b1 b2 := by
  have hr1 := shiftedAnnots_at_root hs1
  have hr2 := shiftedAnnots_at_root hs2
  cases v with
  | obj fs =>
    intro k hk
    rw [← hr1.2 k, ← hr2.2 k]; exact h k hk
  | arr xs =>
    cases exactMode with
    | true =>
      intro i hi
      rw [← hr1.1 i, ← hr2.1 i]; exact h i hi
    | false =>
      intro i hi
      have h1 : CoversEqvSuffix b1 p2 xs i ↔ CoversEqvSuffix a1 p1 xs i := by
        constructor <;> intro hc j hj hi' hij heq
        · rw [hr1.1 j]; exact hc j hj hi' hij heq
        · rw [← hr1.1 j]; exact hc j hj hi' hij heq
      have h2 : CoversEqvSuffix b2 p2 xs i ↔ CoversEqvSuffix a2 p1 xs i := by
        constructor <;> intro hc j hj hi' hij heq
        · rw [hr2.1 j]; exact hc j hj hi' hij heq
        · rw [← hr2.1 j]; exact hc j hj hi' hij heq
      exact h1.trans ((h i hi).trans h2.symm)
  | null | bool _ | num _ | str _ => trivial

/-- Local outcome agreement (validity + `LocalAnnotsRel` when valid). -/
def LocalOutcomeRel (exactMode : Bool) (loc : JsonPointer) (v : Value)
    (out1 out2 : EvalOutcome) : Prop :=
  out1.valid = out2.valid ∧
  (out1.valid = true → LocalAnnotsRel exactMode loc v out1.annotations out2.annotations)

theorem localOutcomeRel_refl (exactMode : Bool) (loc : JsonPointer) (v : Value) (o : EvalOutcome) :
    LocalOutcomeRel exactMode loc v o o :=
  ⟨rfl, fun _ => localAnnotsRel_refl exactMode loc v o.annotations⟩

theorem localOutcomeRel_symm {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {o1 o2 : EvalOutcome} (h : LocalOutcomeRel exactMode loc v o1 o2) :
    LocalOutcomeRel exactMode loc v o2 o1 :=
  ⟨h.1.symm, fun hv2 => localAnnotsRel_symm (h.2 (h.1.trans hv2))⟩

theorem localOutcomeRel_trans {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {o1 o2 o3 : EvalOutcome}
    (h12 : LocalOutcomeRel exactMode loc v o1 o2)
    (h23 : LocalOutcomeRel exactMode loc v o2 o3) :
    LocalOutcomeRel exactMode loc v o1 o3 :=
  ⟨h12.1.trans h23.1, fun hv1 => localAnnotsRel_trans (h12.2 hv1) (h23.2 (h12.1.symm.trans hv1))⟩

/-- Co-termination + `LocalOutcomeRel` agreement between `(c1, s1)` and `(c2, s2)` on `v`. -/
def LocalOutcomesAgree (exactMode : Bool) (reg : Registry) (c1 : EvalCtx) (s1 : Schema)
    (c2 : EvalCtx) (s2 : Schema) (v : Value) : Prop :=
  (∀ o1, EvaluatesTo reg c1 s1 v o1 →
    ∃ o2, EvaluatesTo reg c2 s2 v o2 ∧ LocalOutcomeRel exactMode c1.instanceLocation v o1 o2) ∧
  (∀ o2, EvaluatesTo reg c2 s2 v o2 →
    ∃ o1, EvaluatesTo reg c1 s1 v o1 ∧ LocalOutcomeRel exactMode c1.instanceLocation v o1 o2)

/-- **Local Exact Observational Equivalence (fixed scope)**: characterizes unrestricted
contextual equivalence (all 17-keyword `SchemaCtx`s including arbitrary `unknown`). -/
def LocalExactObsEquivIn (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s1 s2 : Schema) : Prop :=
  ∀ (v : Value),
    let c := mkScopeCtx JsonPointer.empty baseUri spec scope
    LocalOutcomesAgree true reg (c.enterSubschema reg [] s1) s1 (c.enterSubschema reg [] s2) s2 v

/-- **Local Exact Observational Equivalence (dialect-scoped)**. -/
def LocalExactObsEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope),
    LocalExactObsEquivIn reg baseUri spec scope s1 s2

/-- **Local Standard Observational Equivalence (fixed scope)**: characterizes standard JSON Schema
contextual equivalence (all `NoSpoofedUnknown` 17-keyword `SchemaCtx`s on well-formed values). -/
def LocalObsEquivIn (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s1 s2 : Schema) : Prop :=
  ∀ (v : Value), v.WellFormed →
    let c := mkScopeCtx JsonPointer.empty baseUri spec scope
    LocalOutcomesAgree false reg (c.enterSubschema reg [] s1) s1 (c.enterSubschema reg [] s2) s2 v

/-- **Local Standard Observational Equivalence (dialect-scoped)** over all standard registries. -/
def LocalObsEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry), RegistryNoSpoofedUnknown reg →
    ∀ (baseUri : String) (scope : DynamicScope),
      LocalObsEquivIn reg baseUri spec scope s1 s2

/-- **Unrestricted Contextual Equivalence (fixed scope)**: identical `Validates` in every
`$id`-free 17-keyword `SchemaCtx` (including arbitrary `SchemaObj.unknown`). -/
def UnrestrictedCtxEquivIn (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s1 s2 : Schema) : Prop :=
  ∀ (C : SchemaCtx), C.noId = true →
    ∀ (v : Value),
      let c := mkScopeCtx JsonPointer.empty baseUri spec scope
      Validates reg (c.enterSubschema reg [] (C.plug s1)) (C.plug s1) v ↔
      Validates reg (c.enterSubschema reg [] (C.plug s2)) (C.plug s2) v

/-- **Unrestricted Contextual Equivalence (dialect-scoped)** across all dialect-preserving contexts. -/
def UnrestrictedCtxEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope)
    (C : SchemaCtx), C.noDialectSwitch = true →
    ∀ (v : Value),
      let c := mkScopeCtx JsonPointer.empty baseUri spec scope
      Validates reg (c.enterSubschema reg [] (C.plug s1)) (C.plug s1) v ↔
      Validates reg (c.enterSubschema reg [] (C.plug s2)) (C.plug s2) v

/-- **Standard JSON Schema Contextual Equivalence (fixed scope)**: identical `Validates` on every
well-formed JSON value in every `$id`-free standard (`NoSpoofedUnknown`) 17-keyword `SchemaCtx`. -/
def StdCtxEquivIn (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (s1 s2 : Schema) : Prop :=
  ∀ (C : SchemaCtx), C.noId = true → C.noSpoofedUnknown = true →
    ∀ (v : Value), v.WellFormed →
      let c := mkScopeCtx JsonPointer.empty baseUri spec scope
      Validates reg (c.enterSubschema reg [] (C.plug s1)) (C.plug s1) v ↔
      Validates reg (c.enterSubschema reg [] (C.plug s2)) (C.plug s2) v

/-- **Standard JSON Schema Contextual Equivalence (dialect-scoped)** across all standard registries
and dialect-preserving standard contexts. -/
def StdCtxEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry), RegistryNoSpoofedUnknown reg →
    ∀ (baseUri : String) (scope : DynamicScope)
      (C : SchemaCtx), C.noDialectSwitch = true → C.noSpoofedUnknown = true →
      ∀ (v : Value), v.WellFormed →
        let c := mkScopeCtx JsonPointer.empty baseUri spec scope
        Validates reg (c.enterSubschema reg [] (C.plug s1)) (C.plug s1) v ↔
        Validates reg (c.enterSubschema reg [] (C.plug s2)) (C.plug s2) v

/-- Lift `LocalOutcomesAgree` from `JsonPointer.empty` to any `instLoc` and any schemaPointer `kws`,
using `evalFuel_instanceLocation_shift` + `evalFuel_sameSemCtx`. -/
theorem localOutcomesAgree_lift_ctx {exactMode : Bool} {reg : Registry}
    {ctx : EvalCtx} {kws : List String} {s1 s2 : Schema} {v : Value}
    (h : LocalOutcomesAgree exactMode reg
      ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
      ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 v)
    (instLoc : JsonPointer) :
    LocalOutcomesAgree exactMode reg
      ((ctx.enterSubschema reg kws s1).withInstanceLoc instLoc) s1
      ((ctx.enterSubschema reg kws s2).withInstanceLoc instLoc) s2 v := by
  let c0 := mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope
  have hsem1 : SameSemCtx
      (((ctx.enterSubschema reg kws s1).withInstanceLoc instLoc).withInstanceLoc JsonPointer.empty)
      (c0.enterSubschema reg [] s1) := by
    rw [withInstanceLoc_withInstanceLoc, ← enterSubschema_withInstanceLoc]
    have hc : SameSemCtx (ctx.withInstanceLoc JsonPointer.empty) c0 := ⟨rfl, rfl, rfl, rfl⟩
    exact sameSemCtx_enterSubschema_kws reg hc kws [] s1
  have hsem2 : SameSemCtx
      (((ctx.enterSubschema reg kws s2).withInstanceLoc instLoc).withInstanceLoc JsonPointer.empty)
      (c0.enterSubschema reg [] s2) := by
    rw [withInstanceLoc_withInstanceLoc, ← enterSubschema_withInstanceLoc]
    have hc : SameSemCtx (ctx.withInstanceLoc JsonPointer.empty) c0 := ⟨rfl, rfl, rfl, rfl⟩
    exact sameSemCtx_enterSubschema_kws reg hc kws [] s2
  have hloc1 : ((ctx.enterSubschema reg kws s1).withInstanceLoc instLoc).instanceLocation = instLoc := rfl
  have hloc2 : ((ctx.enterSubschema reg kws s2).withInstanceLoc instLoc).instanceLocation = instLoc := rfl
  have hloc0 : (c0.enterSubschema reg [] s1).instanceLocation = JsonPointer.empty :=
    enterSubschema_instanceLocation c0 reg [] s1
  constructor
  · rintro o1 ⟨n1, hn1⟩
    rcases evalFuel_instanceLocation_shift reg n1 _ JsonPointer.empty s1 v o1 hn1 with
      ⟨o1s, ho1s, hv1s, hsh1⟩
    rcases evalFuel_sameSemCtx reg n1 _ _ s1 v o1s hsem1 ho1s with
      ⟨o10, ho10, hv10, han10⟩
    rcases h.1 o10 ⟨n1, ho10⟩ with ⟨o20, ⟨n2, ho20⟩, hrel0⟩
    rcases evalFuel_sameSemCtx reg n2 _ _ s2 v o20 (sameSemCtx_symm hsem2) ho20 with
      ⟨o2s, ho2s, hv20, han20⟩
    rcases evalFuel_instanceLocation_shift reg n2 _ instLoc s2 v o2s ho2s with
      ⟨o2, ho2, hv2s, hsh2⟩
    rw [withInstanceLoc_withInstanceLoc] at ho2
    refine ⟨o2, ⟨n2, ho2⟩, ?_, ?_⟩
    · exact hv1s.trans (hv10.trans (hrel0.1.trans (hv20.trans hv2s)))
    · intro ho1v
      have ho10v : o10.valid = true := hv10.symm.trans (hv1s.symm.trans ho1v)
      have hrel_empty : LocalAnnotsRel exactMode JsonPointer.empty v o1s.annotations o2s.annotations := by
        have hmid : LocalAnnotsRel exactMode JsonPointer.empty v o10.annotations o20.annotations := by
          rw [← hloc0]; exact hrel0.2 ho10v
        exact localAnnotsRel_trans (localAnnotsRel_of_annotsEvalEquiv han10)
          (localAnnotsRel_trans hmid (localAnnotsRel_of_annotsEvalEquiv han20))
      have hsh1' : ShiftedAnnots JsonPointer.empty instLoc o1s.annotations o1.annotations :=
        ⟨fun suf i => (hsh1.1 suf i).symm, fun suf k => (hsh1.2 suf k).symm⟩
      have hsh2' : ShiftedAnnots JsonPointer.empty instLoc o2s.annotations o2.annotations := hsh2
      rw [hloc1]
      exact localAnnotsRel_of_shifted hsh1' hsh2' hrel_empty
  · rintro o2 ⟨n2, hn2⟩
    rcases evalFuel_instanceLocation_shift reg n2 _ JsonPointer.empty s2 v o2 hn2 with
      ⟨o2s, ho2s, hv2s, hsh2⟩
    rcases evalFuel_sameSemCtx reg n2 _ _ s2 v o2s hsem2 ho2s with
      ⟨o20, ho20, hv20, han20⟩
    rcases h.2 o20 ⟨n2, ho20⟩ with ⟨o10, ⟨n1, ho10⟩, hrel0⟩
    rcases evalFuel_sameSemCtx reg n1 _ _ s1 v o10 (sameSemCtx_symm hsem1) ho10 with
      ⟨o1s, ho1s, hv10, han10⟩
    rcases evalFuel_instanceLocation_shift reg n1 _ instLoc s1 v o1s ho1s with
      ⟨o1, ho1, hv1s, hsh1⟩
    rw [withInstanceLoc_withInstanceLoc] at ho1
    refine ⟨o1, ⟨n1, ho1⟩, ?_, ?_⟩
    · exact hv1s.symm.trans (hv10.symm.trans (hrel0.1.trans (hv20.symm.trans hv2s.symm)))
    · intro ho1v
      have ho10v : o10.valid = true := hv10.trans (hv1s.trans ho1v)
      have hrel_empty : LocalAnnotsRel exactMode JsonPointer.empty v o1s.annotations o2s.annotations := by
        have hmid : LocalAnnotsRel exactMode JsonPointer.empty v o10.annotations o20.annotations := by
          rw [← hloc0]; exact hrel0.2 ho10v
        exact localAnnotsRel_trans (localAnnotsRel_of_annotsEvalEquiv (Annotation.AnnotsEvalEquiv.symm han10))
          (localAnnotsRel_trans hmid (localAnnotsRel_of_annotsEvalEquiv (Annotation.AnnotsEvalEquiv.symm han20)))
      have hsh1' : ShiftedAnnots JsonPointer.empty instLoc o1s.annotations o1.annotations := hsh1
      have hsh2' : ShiftedAnnots JsonPointer.empty instLoc o2s.annotations o2.annotations :=
        ⟨fun suf i => (hsh2.1 suf i).symm, fun suf k => (hsh2.2 suf k).symm⟩
      rw [hloc1]
      exact localAnnotsRel_of_shifted hsh1' hsh2' hrel_empty

/-! ### Part 4: Congruence Across All 17 Keywords of `ObjFrame` & `SchemaCtx` -/

private def StepMonoFA {α : Type} (f : Nat → StepResult α) : Prop :=
  ∀ {n m : Nat} {a : α}, n ≤ m → f n = .ok a → f m = .ok a

private theorem stepMonoFA_const {α : Type} (r : StepResult α) : StepMonoFA (fun _ => r) :=
  fun _ h => h

private theorem evalFuel_mono_ok (reg : Registry) {n m : Nat} (hle : n ≤ m)
    (ctx : EvalCtx) (s : Schema) (v : Value) {out : EvalOutcome}
    (h : evalFuel reg n ctx s v = .ok out) : evalFuel reg m ctx s v = .ok out := by
  have hr := evalFuel_mono reg hle ctx s v
  rw [h] at hr; exact hr

private theorem stepMonoFA_map {α β : Type} {f : Nat → StepResult α} (g : α → β)
    (hf : StepMonoFA f) : StepMonoFA (fun n => (f n).map g) := by
  intro n m b hle h
  dsimp only at h ⊢
  rcases stepResult_map_ok_fa h with ⟨a, ha, rfl⟩
  rw [hf hle ha]; rfl

private theorem stepMonoFA_bind {α β : Type} {f : Nat → StepResult α} {g : Nat → α → StepResult β}
    (hf : StepMonoFA f) (hg : ∀ a, StepMonoFA (fun n => g n a)) :
    StepMonoFA (fun n => (f n).bind (g n)) := by
  intro n m b hle h
  dsimp only at h ⊢
  rcases stepResult_bind_ok_fa h with ⟨a, ha, hga⟩
  rw [hf hle ha]; exact hg a hle hga

private theorem stepMonoFA_evalFuel (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) :
    StepMonoFA (fun n => evalFuel reg n ctx s v) :=
  fun hle h => evalFuel_mono_ok reg hle ctx s v h

private theorem stepMonoFA_step (reg : Registry)
    (step : Registry → EvalOracle → EvalCtx → SchemaObj → Value → ObjAcc → StepResult ObjAcc)
    (hmono : ∀ {r1 r2}, OracleRefines r1 r2 → ∀ ctx o v acc,
      StepRefines (step reg r1 ctx o v acc) (step reg r2 ctx o v acc))
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepMonoFA (fun n => step reg (evalFuel reg n) ctx o v acc) := by
  intro n m a hle h
  dsimp only at h ⊢
  have href := hmono (fun c s w => evalFuel_mono reg hle c s w) ctx o v acc
  rw [h] at href; exact href

private theorem stepMonoFA_foldStep {α β : Type} {f : Nat → β → α → StepResult β}
    (hf : ∀ b x, StepMonoFA (fun n => f n b x)) (xs : List α) (init : β) :
    StepMonoFA (fun n => foldStep (f n) init xs) := by
  induction xs generalizing init with
  | nil => exact stepMonoFA_const _
  | cons x rest ih => exact stepMonoFA_bind (hf init x) (fun mid => ih mid)

private theorem stepMonoFA_foldStepIdx {α β : Type} {f : Nat → β → Nat → α → StepResult β}
    (hf : ∀ b i x, StepMonoFA (fun n => f n b i x)) (xs : List α) (idx : Nat) (init : β) :
    StepMonoFA (fun n => foldStepIdx (f n) idx init xs) := by
  induction xs generalizing idx init with
  | nil => exact stepMonoFA_const _
  | cons x rest ih => exact stepMonoFA_bind (hf init idx x) (fun mid => ih (idx + 1) mid)

private theorem bind_lift_fa {α β : Type}
    {Ra : α → α → Prop} {Rb : β → β → Prop}
    {f1 : StepResult α} {g1 : α → StepResult β}
    {f2 : Nat → StepResult α} {g2 : Nat → α → StepResult β}
    (hmf : StepMonoFA f2) (hmg : ∀ a, StepMonoFA (fun n => g2 n a))
    (hf : ∀ a1, f1 = .ok a1 → ∃ n a2, f2 n = .ok a2 ∧ Ra a1 a2)
    (hg : ∀ a1 a2 b1, Ra a1 a2 → g1 a1 = .ok b1 → ∃ n b2, g2 n a2 = .ok b2 ∧ Rb b1 b2)
    {b1 : β} (h : f1.bind g1 = .ok b1) :
    ∃ n b2, (f2 n).bind (g2 n) = .ok b2 ∧ Rb b1 b2 := by
  rcases stepResult_bind_ok_fa h with ⟨a1, ha1, hb1⟩
  rcases hf a1 ha1 with ⟨nf, a2, hf2, hra⟩
  rcases hg a1 a2 b1 hra hb1 with ⟨ng, b2, hg2, hrb⟩
  refine ⟨max nf ng, b2, ?_, hrb⟩
  rw [hmf (Nat.le_max_left nf ng) hf2]
  exact hmg a2 (Nat.le_max_right nf ng) hg2

private theorem map_lift_fa {α β : Type}
    {Ra : α → α → Prop} {Rb : β → β → Prop}
    {f1 : StepResult α} {g1 : α → β} {f2 : Nat → StepResult α} {g2 : α → β}
    (hf : ∀ a1, f1 = .ok a1 → ∃ n a2, f2 n = .ok a2 ∧ Ra a1 a2)
    (hg : ∀ a1 a2, Ra a1 a2 → Rb (g1 a1) (g2 a2))
    {b1 : β} (h : f1.map g1 = .ok b1) :
    ∃ n b2, (f2 n).map g2 = .ok b2 ∧ Rb b1 b2 := by
  rcases stepResult_map_ok_fa h with ⟨a1, ha1, rfl⟩
  rcases hf a1 ha1 with ⟨n, a2, hf2, hra⟩
  exact ⟨n, g2 a2, by rw [hf2]; rfl, hg a1 a2 hra⟩

private theorem foldStep_sameList_lift_fa {α β : Type} {Rel : β → β → Prop}
    {f1 : β → α → StepResult β} {f2 : Nat → β → α → StepResult β}
    (hm : ∀ b x, StepMonoFA (fun n => f2 n b x))
    (hstep : ∀ b1 b2 x b1', Rel b1 b2 → f1 b1 x = .ok b1' →
      ∃ n b2', f2 n b2 x = .ok b2' ∧ Rel b1' b2')
    (xs : List α) {b1 b2 b1' : β} (hrel : Rel b1 b2)
    (h : foldStep f1 b1 xs = .ok b1') :
    ∃ n b2', foldStep (f2 n) b2 xs = .ok b2' ∧ Rel b1' b2' := by
  induction xs generalizing b1 b2 b1' with
  | nil => cases h; exact ⟨0, b2, rfl, hrel⟩
  | cons x rest ih =>
    simp only [foldStep] at h ⊢
    exact bind_lift_fa (hm b2 x) (fun mid => stepMonoFA_foldStep hm rest mid)
      (fun m1 hm1 => hstep b1 b2 x m1 hrel hm1)
      (fun m1 m2 r1 hrm hr1 => ih hrm hr1) h

private theorem foldStepIdx_sameList_lift_fa {α β : Type} {Rel : β → β → Prop}
    {f1 : β → Nat → α → StepResult β} {f2 : Nat → β → Nat → α → StepResult β}
    (hm : ∀ b i x, StepMonoFA (fun n => f2 n b i x))
    (hstep : ∀ b1 b2 i x b1', Rel b1 b2 → f1 b1 i x = .ok b1' →
      ∃ n b2', f2 n b2 i x = .ok b2' ∧ Rel b1' b2')
    (xs : List α) {idx : Nat} {b1 b2 b1' : β} (hrel : Rel b1 b2)
    (h : foldStepIdx f1 idx b1 xs = .ok b1') :
    ∃ n b2', foldStepIdx (f2 n) idx b2 xs = .ok b2' ∧ Rel b1' b2' := by
  induction xs generalizing idx b1 b2 b1' with
  | nil => cases h; exact ⟨0, b2, rfl, hrel⟩
  | cons x rest ih =>
    simp only [foldStepIdx] at h ⊢
    exact bind_lift_fa (hm b2 idx x) (fun mid => stepMonoFA_foldStepIdx hm rest (idx + 1) mid)
      (fun m1 hm1 => hstep b1 b2 idx x m1 hrel hm1)
      (fun m1 m2 r1 hrm hr1 => ih hrm hr1) h

private theorem listNSU_append (xs ys : List Schema) :
    listNSU (xs ++ ys) = (listNSU xs && listNSU ys) := by
  induction xs with
  | nil => simp [listNSU]
  | cons x rest ih =>
    rw [List.cons_append, listNSU.eq_def, listNSU.eq_def]
    dsimp only; rw [ih, Bool.and_assoc]

private theorem assocNSU_append (xs ys : List (String × Schema)) :
    assocNSU (xs ++ ys) = (assocNSU xs && assocNSU ys) := by
  induction xs with
  | nil => simp [assocNSU]
  | cons p rest ih =>
    rcases p with ⟨k, x⟩
    rw [List.cons_append, assocNSU.eq_def, assocNSU.eq_def]
    dsimp only; rw [ih, Bool.and_assoc]

/-- Accumulator equivalence at `ctx.instanceLocation` on `v`. -/
def ObjAccLocalRel (exactMode : Bool) (loc : JsonPointer) (v : Value)
    (a1 a2 : ObjAcc) : Prop :=
  a1.valid = a2.valid ∧ LocalAnnotsRel exactMode loc v a1.annots a2.annots

private theorem objAccLocalRel_of_update {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 b1 b2 : ObjAcc} {ok : Bool} {extra : List Annotation}
    (ha : ObjAccLocalRel exactMode loc v a1 a2)
    (hv1 : b1.valid = (a1.valid && ok)) (hv2 : b2.valid = (a2.valid && ok))
    (han1 : b1.annots = a1.annots ++ extra) (han2 : b2.annots = a2.annots ++ extra)
    (hex : exactMode = false → ∀ xs, v = .arr xs → (∀ x ∈ xs, x.WellFormed) ∧ ItemsPrefixOrEqv extra loc xs) :
    ObjAccLocalRel exactMode loc v b1 b2 :=
  ⟨by rw [hv1, hv2, ha.1], by rw [han1, han2]; exact localAnnotsRel_append_right ha.2 hex⟩

private theorem objAccLocalRel_addAnnots_ne {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} {b1 b2 : List Annotation}
    (ha : ObjAccLocalRel exactMode loc v a1 a2)
    (hb1 : ∀ a ∈ b1, a.instanceLocation ≠ loc)
    (hb2 : ∀ a ∈ b2, a.instanceLocation ≠ loc) :
    ObjAccLocalRel exactMode loc v (a1.addAnnots b1) (a2.addAnnots b2) :=
  ⟨ha.1, localAnnotsRel_append_ne ha.2 hb1 hb2⟩

private theorem objAccLocalRel_addError {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} (e1 e2 : ValidationError) (ha : ObjAccLocalRel exactMode loc v a1 a2) :
    ObjAccLocalRel exactMode loc v (a1.addError e1) (a2.addError e2) :=
  ⟨rfl, ha.2⟩

private theorem objAccLocalRel_fail {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} (e1 e2 : List ValidationError) (ha : ObjAccLocalRel exactMode loc v a1 a2) :
    ObjAccLocalRel exactMode loc v { a1 with valid := false, errors := e1 } { a2 with valid := false, errors := e2 } :=
  ⟨rfl, ha.2⟩

private theorem objAccLocalRel_addAnnots_same {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} {extra : List Annotation}
    (ha : ObjAccLocalRel exactMode loc v a1 a2)
    (hex : exactMode = false → ∀ xs, v = .arr xs → (∀ x ∈ xs, x.WellFormed) ∧ ItemsPrefixOrEqv extra loc xs) :
    ObjAccLocalRel exactMode loc v (a1.addAnnots extra) (a2.addAnnots extra) :=
  ⟨ha.1, localAnnotsRel_append_right ha.2 hex⟩

/-- Helper: running any step 1..15 on the SAME `SchemaObj` `o` (with the same fuel `n`) is
accumulator-independent and preserves `ObjAccLocalRel`! -/
private theorem evalRefStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalRefStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalRefStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalRefStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.core) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.ref with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some refStr =>
      rw [ho] at h1; dsimp only at h1 ⊢
      cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
      | none => rw [hres] at h1; cases h1
      | some target =>
        rw [hres] at h1; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨r, hr, rfl⟩
        rw [hr]; refine ⟨a2.mergeOutcome r, rfl, ?_⟩
        unfold ObjAcc.mergeOutcome; cases r.valid with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
        | true =>
          simp only [↓reduceIte]
          refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
          subst hv
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
            evalFuel_std_items_shape reg (hreg hm) n (ctx.fromResolved target) target.schema xs r
              ((hreg hm).1 _ _ _ _ hres) hr⟩

private theorem evalDynamicRefStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalDynamicRefStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalDynamicRefStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalDynamicRefStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.core) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.dynamicRef with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some drefStr =>
      rw [ho] at h1; dsimp only at h1 ⊢
      cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
      | none => rw [hres] at h1; cases h1
      | some target =>
        rw [hres] at h1; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨r, hr, rfl⟩
        rw [hr]; refine ⟨a2.mergeOutcome r, rfl, ?_⟩
        unfold ObjAcc.mergeOutcome; cases r.valid with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
        | true =>
          simp only [↓reduceIte]
          refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
          subst hv
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
            evalFuel_std_items_shape reg (hreg hm) n (ctx.fromResolved target) target.schema xs r
              ((hreg hm).2 _ _ _ _ hres) hr⟩

private theorem list_comb_annots_shape (reg : Registry) (hreg : RegistryNoSpoofedUnknown reg)
    (n : Nat) (ctx : EvalCtx) (kw : String) (xs : List Value)
    {σ : Type} (getAn : σ → List Annotation) (upd : σ → EvalOutcome → σ)
    (hupd : ∀ st r, ItemsPrefixOrEqv (getAn st) ctx.instanceLocation xs →
      ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs →
      ItemsPrefixOrEqv (getAn (upd st r)) ctx.instanceLocation xs) :
    ∀ (ss : List Schema) (idx : Nat) (st st' : σ),
      listNSU ss = true →
      ItemsPrefixOrEqv (getAn st) ctx.instanceLocation xs →
      foldStepIdx (fun s i sub =>
        (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub (.arr xs)).map (upd s))
        idx st ss = .ok st' →
      ItemsPrefixOrEqv (getAn st') ctx.instanceLocation xs := by
  intro ss; induction ss with
  | nil => intro _ _ _ _ hst hf; cases hf; exact hst
  | cons sub rest ih =>
    intro idx st st' hss hst hf
    rw [listNSU.eq_def] at hss; simp only [Bool.and_eq_true] at hss
    simp only [foldStepIdx] at hf
    rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
    rcases stepResult_map_ok_fa hm with ⟨r, hr, rfl⟩
    have hrsh : ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
      have h := evalFuel_std_items_shape reg hreg n (ctx.enterSubschema reg [kw, toString idx] sub) sub xs r hss.1 hr
      rwa [enterSubschema_instanceLocation] at h
    exact ih (idx + 1) _ st' hss.2 (hupd st r hst hrsh) hrest

private theorem evalAllOfStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (hnsu : exactMode = false → optListNSU o.allOf = true)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAllOfStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalAllOfStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalAllOfStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.allOf with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some subs =>
      rw [ho] at h1; dsimp only at h1 ⊢
      rcases stepResult_map_ok_fa h1 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
      rw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      cases ok with
      | false => exact objAccLocalRel_addError _ _ ha
      | true =>
        refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
        subst hv
        have hss : listNSU subs = true := by have h := hnsu hm; rw [ho, optListNSU.eq_def] at h; exact h
        exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
          list_comb_annots_shape reg (hreg hm) n ctx "allOf" xs (fun s => s.2.1)
            (fun (ok, an, er) r => if r.valid then (ok, an ++ r.annotations, er) else (false, an, er ++ r.errors))
            (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
            subs 0 (true, [], []) (true, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl⟩

private theorem evalAnyOfStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (hnsu : exactMode = false → optListNSU o.anyOf = true)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAnyOfStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalAnyOfStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalAnyOfStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.anyOf with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some subs =>
      rw [ho] at h1; dsimp only at h1 ⊢
      rcases stepResult_map_ok_fa h1 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
      rw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      cases ok with
      | false => exact objAccLocalRel_addError _ _ ha
      | true =>
        refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
        subst hv
        have hss : listNSU subs = true := by have h := hnsu hm; rw [ho, optListNSU.eq_def] at h; exact h
        exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
          list_comb_annots_shape reg (hreg hm) n ctx "anyOf" xs (fun s => s.2.1)
            (fun (ok, an, er) r => if r.valid then (true, an ++ r.annotations, er) else (ok, an, er ++ r.errors))
            (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
            subs 0 (false, [], []) (true, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl⟩

private theorem evalOneOfStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (hnsu : exactMode = false → optListNSU o.oneOf = true)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalOneOfStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalOneOfStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalOneOfStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.oneOf with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some subs =>
      rw [ho] at h1; dsimp only at h1 ⊢
      rcases stepResult_map_ok_fa h1 with ⟨⟨cnt, an, er⟩, hfl, rfl⟩
      rw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      by_cases hc1 : (cnt == 1) = true
      · simp only [hc1, ↓reduceIte]
        refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
        subst hv
        have hss : listNSU subs = true := by have h := hnsu hm; rw [ho, optListNSU.eq_def] at h; exact h
        exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
          list_comb_annots_shape reg (hreg hm) n ctx "oneOf" xs (fun s => s.2.1)
            (fun (cnt, an, er) r => if r.valid then (cnt + 1, an ++ r.annotations, er) else (cnt, an, er ++ r.errors))
            (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
            subs 0 (0, [], []) (cnt, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl⟩
      · simp only [hc1]; exact objAccLocalRel_addError _ _ ha

private theorem evalNotStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalNotStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalNotStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalNotStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.«not» with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some notS =>
      rw [ho] at h1; dsimp only at h1 ⊢
      rcases stepResult_map_ok_fa h1 with ⟨r, hr, rfl⟩
      rw [hr]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact ha
      · exact objAccLocalRel_addError _ _ ha

private theorem evalIfThenElseStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (hifN : exactMode = false → optNSU o.«if» = true)
    (hthN : exactMode = false → optNSU o.«then» = true)
    (helN : exactMode = false → optNSU o.«else» = true)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalIfThenElseStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalIfThenElseStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalIfThenElseStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.«if» with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some ifS =>
      rw [ho] at h1; dsimp only at h1 ⊢
      rcases stepResult_bind_ok_fa h1 with ⟨ifR, hifR, hbr⟩
      rw [hifR]; dsimp only [StepResult.bind]
      cases hrv : ifR.valid with
      | true =>
        simp only [hrv, ↓reduceIte] at hbr ⊢
        have ha' : ObjAccLocalRel exactMode ctx.instanceLocation v
            (a1.addAnnots ifR.annotations) (a2.addAnnots ifR.annotations) := by
          refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
          subst hv
          have hi : schemaNoSpoofedUnknown ifS = true := by have h := hifN hm; rw [ho, optNSU.eq_def] at h; exact h
          have hsh := evalFuel_std_items_shape reg (hreg hm) n (ctx.enterSubschema reg ["if"] ifS) ifS xs ifR hi hifR
          rw [enterSubschema_instanceLocation] at hsh
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hsh⟩
        cases ht : o.«then» with
        | none => rw [ht] at hbr; cases hbr; exact ⟨_, rfl, ha'⟩
        | some thenS =>
          rw [ht] at hbr; dsimp only at hbr ⊢
          rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
          rw [hr]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
          unfold ObjAcc.mergeOutcome; cases r.valid with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha'.2⟩
          | true =>
            simp only [↓reduceIte]
            refine objAccLocalRel_addAnnots_same ha' fun hm xs hv => ?_
            subst hv
            have htn : schemaNoSpoofedUnknown thenS = true := by have h := hthN hm; rw [ht, optNSU.eq_def] at h; exact h
            have hsh := evalFuel_std_items_shape reg (hreg hm) n (ctx.enterSubschema reg ["then"] thenS) thenS xs r htn hr
            rw [enterSubschema_instanceLocation] at hsh
            exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hsh⟩
      | false =>
        simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
        cases he : o.«else» with
        | none => rw [he] at hbr; cases hbr; exact ⟨_, rfl, ha⟩
        | some elseS =>
          rw [he] at hbr; dsimp only at hbr ⊢
          rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
          rw [hr]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
          unfold ObjAcc.mergeOutcome; cases r.valid with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha.2⟩
          | true =>
            simp only [↓reduceIte]
            refine objAccLocalRel_addAnnots_same ha fun hm xs hv => ?_
            subst hv
            have hel : schemaNoSpoofedUnknown elseS = true := by have h := helN hm; rw [he, optNSU.eq_def] at h; exact h
            have hsh := evalFuel_std_items_shape reg (hreg hm) n (ctx.enterSubschema reg ["else"] elseS) elseS xs r hel hr
            rw [enterSubschema_instanceLocation] at hsh
            exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hsh⟩

private theorem evalDependentSchemasStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalDependentSchemasStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalDependentSchemasStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalDependentSchemasStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.dependentSchemas with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some ds =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, an, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true => exact objAccLocalRel_addAnnots_same ha (fun _ _ h => by cases h)

private theorem evalPrefixItemsStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPrefixItemsStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalPrefixItemsStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalPrefixItemsStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.prefixItems with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some ps =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | obj _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | arr xs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, mIdx, an, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    have han_ne : ∀ a ∈ an, a.instanceLocation ≠ ctx.instanceLocation :=
      foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
        (fun ⟨_, _, an0, _⟩ i sub _ hst h1' => by
          cases hxi : xs[i]? with
          | none => rw [hxi] at h1'; cases h1'; exact hst
          | some item =>
            rw [hxi] at h1'
            rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
            dsimp only; split
            · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
              · exact hst a h0
              · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ sub item r hr a hr')
            · exact hst)
        ps 0 (true, none, [], []) (ok, mIdx, an, er) (fun _ ha' => by cases ha') hfl
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      have ha1 := objAccLocalRel_addAnnots_ne ha han_ne han_ne
      cases mIdx with
      | none => exact ha1
      | some maxIdx =>
        refine objAccLocalRel_addAnnots_same ha1 fun hm ys hy => ?_
        injection hy with hxy; subst hxy
        have hpre := itemsPrefixOrEqv_prefixItems ctx.instanceLocation ctx.schemaLocation maxIdx
          (decide (ps.length ≥ xs.length)) xs
        by_cases hge : ps.length ≥ xs.length
        · simp only [hge, decide_true, ↓reduceIte] at hpre ⊢
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hpre⟩
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hpre⟩

private theorem evalItemsStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalItemsStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalItemsStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalItemsStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.items with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some itemsS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | obj _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | arr xs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    have han_ne : ∀ a ∈ an, a.instanceLocation ≠ ctx.instanceLocation := by
      cases hpi : o.prefixItems with
      | none =>
        rw [hpi] at hfl
        exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
          (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
            simp only [Nat.not_lt_zero, ↓reduceIte] at h1'
            rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
            split
            · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
              · exact hst a h0
              · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ itemsS item r hr a hr')
            · exact hst)
          xs 0 (true, false, [], []) (ok, app, an, er) (fun _ ha' => by cases ha') hfl
      | some ps =>
        rw [hpi] at hfl
        exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
          (fun ⟨_, _, an0, _⟩ i item _ hst h1' => by
            by_cases hlt : i < ps.length
            · simp only [hlt, ↓reduceIte, StepResult.ok.injEq] at h1'; subst h1'; exact hst
            · simp only [hlt, ↓reduceIte] at h1'
              rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
              split
              · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                · exact hst a h0
                · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ itemsS item r hr a hr')
              · exact hst)
          xs 0 (true, false, [], []) (ok, app, an, er) (fun _ ha' => by cases ha') hfl
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      have ha1 := objAccLocalRel_addAnnots_ne ha han_ne han_ne
      cases app with
      | false => exact ha1
      | true =>
        refine objAccLocalRel_addAnnots_same ha1 fun hm ys hy => ?_
        injection hy with hxy; subst hxy
        exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
          itemsPrefixOrEqv_items_true ctx.instanceLocation ctx.schemaLocation xs⟩

private theorem evalContainsStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalContainsStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalContainsStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalContainsStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.contains with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some contS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | obj _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | arr xs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨idxs, an⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    have han_ne : ∀ a ∈ an, a.instanceLocation ≠ ctx.instanceLocation :=
      foldStepIdx_inv (P := fun st => ∀ a ∈ st.2, a.instanceLocation ≠ ctx.instanceLocation)
        (fun ⟨_, an0⟩ i item _ hst h1' => by
          rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
          dsimp only; split
          · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
            · exact hst a h0
            · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ contS item r hr a hr')
          · exact hst)
        xs 0 ([], []) (idxs, an) (fun _ ha' => by cases ha') hfl
    have ha1 := objAccLocalRel_addAnnots_ne ha han_ne han_ne
    cases ctx.spec.vocabularies.validation <;> cases o.maxContains <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals first
      | (refine objAccLocalRel_addAnnots_same ha1 fun hm ys hy => ?_
         injection hy with hxy; subst hxy
         exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
           contains_annots_shape reg n ctx contS xs idxs an hfl⟩)
      | exact objAccLocalRel_addError _ _ ha

private theorem evalPropertiesStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPropertiesStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalPropertiesStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalPropertiesStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.properties with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some props =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      exact objAccLocalRel_addAnnots_same
        (objAccLocalRel_addAnnots_same ha (fun _ _ h => by cases h))
        (fun _ _ h => by cases h)

private theorem evalPatternPropertiesStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPatternPropertiesStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalPatternPropertiesStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalPatternPropertiesStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.patternProperties with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some patProps =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      exact objAccLocalRel_addAnnots_same
        (objAccLocalRel_addAnnots_same ha (fun _ _ h => by cases h))
        (fun _ _ h => by cases h)

private theorem evalAdditionalPropertiesStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o1 o2 : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hadd : o1.additionalProperties = o2.additionalProperties)
    (hcov : ∀ k,
      ((o1.properties.getD []).any (fun (pk, _) => pk == k) ||
       (o1.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) =
      ((o2.properties.getD []).any (fun (pk, _) => pk == k) ||
       (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)))
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAdditionalPropertiesStep reg (evalFuel reg n) ctx o1 v a1 = .ok b1) :
    ∃ b2, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx o2 v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalAdditionalPropertiesStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    rw [hadd] at h1
    cases ho : o2.additionalProperties with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some addS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    have hcovFun : (fun (k : String) =>
        (o1.properties.getD []).any (fun (pk, _) => pk == k) ||
        (o1.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) =
      (fun (k : String) =>
        (o2.properties.getD []).any (fun (pk, _) => pk == k) ||
        (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) := funext hcov
    dsimp only at h1 ⊢
    simp only [hcov] at h1
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, ks, an, er⟩, hfl, rfl⟩
    rw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      exact objAccLocalRel_addAnnots_same
        (objAccLocalRel_addAnnots_same ha (fun _ _ h => by cases h))
        (fun _ _ h => by cases h)

private theorem evalPropertyNamesStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPropertyNamesStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalPropertyNamesStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalPropertyNamesStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.propertyNames with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some pnS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok, er⟩, hfl, rfl⟩
    (try dsimp only at hfl); erw [hfl]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok with
    | false => exact objAccLocalRel_fail _ _ ha
    | true => exact ha

/-- Step 16 (`unevaluatedItems`) on the SAME schema `uiS` when prior annotations satisfy
`LocalAnnotsRel`: works for BOTH `exactMode = true` AND `exactMode = false` (using
`coversEqvSuffix_uneval_exists` + `evalFuel_instanceLocation_shift` + `evalFuel_of_value_eqv`!). -/
private theorem evalUnevaluatedItemsStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (hwf : exactMode = false → v.WellFormed)
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalUnevaluatedItemsStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalUnevaluatedItemsStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.unevaluatedItems with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some uiS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | obj _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | arr xs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, app1, an1, er1⟩, hfl1, rfl⟩
    cases exactMode with
    | true =>
      -- Exact mode: `isItemEvaluatedAt` agrees identically at every in-bounds index `i < xs.length`!
      have hsame : ∀ (ys : List Value) (start : Nat) (st : Bool × Bool × List Annotation × List ValidationError),
          (∀ d, d < ys.length →
            Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + d) =
            Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation (start + d)) →
          foldStepIdx (fun (ok, app, an, er) i item =>
            if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
            else
              let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
              (evalFuel reg n subCtx uiS item).map fun res =>
                if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
            start st ys =
          foldStepIdx (fun (ok, app, an, er) i item =>
            if Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation i then .ok (ok, app, an, er)
            else
              let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
              (evalFuel reg n subCtx uiS item).map fun res =>
                if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
            start st ys := by
        intro ys; induction ys with
        | nil => intro _ _ _; rfl
        | cons item rest ih =>
          intro start st heq
          simp only [foldStepIdx]
          have h0 : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation start =
                    Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation start := by
            simpa using heq 0 (by simp)
          rw [h0]
          cases (if Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation start = true then
              StepResult.ok st
            else
              StepResult.map
                (fun res => if res.valid = true then (st.1, true, st.2.2.1 ++ res.annotations, st.2.2.2)
                  else (false, true, st.2.2.1, st.2.2.2 ++ res.errors))
                (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
                  (ctx.instanceLocation.pushIndex start)) uiS item)) with
          | err _ => rfl
          | outOfFuel => rfl
          | ok mid =>
            exact ih (start + 1) mid (fun d hd => by
              have := heq (d + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 d] using this)
      have hfl2 := (hsame xs 0 (true, false, [], []) (fun d hd => by simpa using ha.2 d hd)).symm.trans hfl1
      (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      cases ok1 with
      | false => exact objAccLocalRel_fail _ _ ha
      | true =>
        have ha1 := objAccLocalRel_addAnnots_same (extra := an1) ha (fun h => by cases h)
        cases app1 with
        | false => exact ha1
        | true => exact objAccLocalRel_addAnnots_same ha1 (fun h => by cases h)
    | false =>
      -- Standard mode: `CoversEqvSuffix` agrees at every `i < xs.length`!
      have hwf_xs : ∀ x ∈ xs, x.WellFormed := Value.wellFormed_arr_iff.mp (hwf rfl)
      have hiff : ∀ i, i < xs.length →
          (CoversEqvSuffix a1.annots ctx.instanceLocation xs i ↔
           CoversEqvSuffix a2.annots ctx.instanceLocation xs i) := ha.2
      -- Characterize the `foldStepIdx` result on `xs` in terms of per-index outcomes!
      have hchar1 : ∀ (ys : List Value) (start : Nat) (okA appA : Bool) (anA : List Annotation)
          (erA : List ValidationError) (okF appF : Bool) (anF : List Annotation) (erF : List ValidationError),
          foldStepIdx (fun (ok, app, an, er) i item =>
            if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
            else
              let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
              (evalFuel reg n subCtx uiS item).map fun res =>
                if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
            start (okA, appA, anA, erA) ys = .ok (okF, appF, anF, erF) →
          (∀ (d : Nat) (hd : d < ys.length),
            Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + d) = false →
            ∃ r, evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
              (ctx.instanceLocation.pushIndex (start + d))) uiS ys[d] = .ok r ∧
              (okF = true → r.valid = true) ∧ appF = true) ∧
          (okF = false → okA = false ∨ ∃ (d : Nat) (hd : d < ys.length) (r : EvalOutcome),
            Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + d) = false ∧
            evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
              (ctx.instanceLocation.pushIndex (start + d))) uiS ys[d] = .ok r ∧ r.valid = false) ∧
          (appF = true → appA = true ∨ ∃ (d : Nat) (_ : d < ys.length),
            Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + d) = false) ∧
          ((∀ a ∈ anA, a.instanceLocation ≠ ctx.instanceLocation) →
            ∀ a ∈ anF, a.instanceLocation ≠ ctx.instanceLocation) := by
        intro ys; induction ys with
        | nil =>
          intro start okA appA anA erA okF appF anF erF hf
          cases hf
          exact ⟨(fun _ hd => by cases hd), fun h => Or.inl h, fun h => Or.inl h, fun h => h⟩
        | cons item rest ih =>
          intro start okA appA anA erA okF appF anF erF hf
          simp only [foldStepIdx] at hf
          cases hev : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation start with
          | true =>
            simp only [hev, ↓reduceIte, StepResult.bind] at hf
            rcases ih (start + 1) okA appA anA erA okF appF anF erF hf with ⟨h1', h2', h3', h4'⟩
            refine ⟨?_, ?_, ?_, h4'⟩
            · intro d hd hnd
              cases d with
              | zero => simp [hev] at hnd
              | succ d' =>
                have hnd' : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + 1 + d') = false := by
                  simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd
                simpa [Nat.add_assoc, Nat.add_comm 1 d'] using h1' d' (by simp at hd; omega) hnd'
            · intro hokf
              rcases h2' hokf with hokA | ⟨d', hd', r, hnd', hr, hrv⟩
              · exact Or.inl hokA
              · exact Or.inr ⟨d' + 1, by simp; omega, r, by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd',
                  by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr, hrv⟩
            · intro happf
              rcases h3' happf with happA | ⟨d', hd', hnd'⟩
              · exact Or.inl happA
              · exact Or.inr ⟨d' + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd'⟩
          | false =>
            simp only [hev, Bool.false_eq_true, ↓reduceIte] at hf
            rcases stepResult_bind_ok_fa hf with ⟨mid, hm, hrest⟩
            rcases stepResult_map_ok_fa hm with ⟨r0, hr0, rfl⟩
            have hne0 : ∀ a ∈ r0.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
              fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ uiS item r0 hr0 a ha')
            cases hrv0 : r0.valid with
            | true =>
              simp only [hrv0, ↓reduceIte] at hrest
              rcases ih (start + 1) okA true (anA ++ r0.annotations) erA okF appF anF erF hrest with
                ⟨h1', h2', _, h4'⟩
              have happF_true : appF = true := by
                have hmon : ∀ (zs : List Value) (s : Nat) (ok0 : Bool) (an0 : List Annotation)
                    (er0 : List ValidationError) (oF aF : Bool) (anF' : List Annotation) (erF' : List ValidationError),
                    foldStepIdx (fun (ok, app, an, er) i it =>
                      if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                      else
                        let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                        (evalFuel reg n subCtx uiS it).map fun res =>
                          if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                      s (ok0, true, an0, er0) zs = .ok (oF, aF, anF', erF') → aF = true := by
                  intro zs; induction zs with
                  | nil => intro _ _ _ _ _ _ _ _ h; cases h; rfl
                  | cons _ _ ihz =>
                    intro s ok0 an0 er0 oF aF anF' erF' h
                    simp only [foldStepIdx] at h
                    split at h
                    · simp only [StepResult.bind] at h; exact ihz _ _ _ _ _ _ _ _ h
                    · rcases stepResult_bind_ok_fa h with ⟨m, hm', hr'⟩
                      rcases stepResult_map_ok_fa hm' with ⟨r', _, rfl⟩
                      cases hrv' : r'.valid <;> simp only [hrv', ↓reduceIte, Bool.false_eq_true] at hr' <;>
                        exact ihz _ _ _ _ _ _ _ _ hr'
                exact hmon rest (start + 1) okA (anA ++ r0.annotations) erA okF appF anF erF hrest
              refine ⟨?_, ?_, fun _ => Or.inr ⟨0, by simp, by simpa using hev⟩, fun hneA =>
                h4' (fun a ha' => by rcases List.mem_append.mp ha' with ha0 | har; exact hneA a ha0; exact hne0 a har)⟩
              · intro d hd hnd
                cases d with
                | zero => exact ⟨r0, by simpa using hr0, fun _ => hrv0, happF_true⟩
                | succ d' =>
                  have hnd' : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + 1 + d') = false := by
                    simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd
                  simpa [Nat.add_assoc, Nat.add_comm 1 d'] using h1' d' (by simp at hd; omega) hnd'
              · intro hokf
                rcases h2' hokf with hokA | ⟨d', hd', r, hnd', hr, hrv⟩
                · exact Or.inl hokA
                · exact Or.inr ⟨d' + 1, by simp; omega, r, by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd',
                    by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr, hrv⟩
            | false =>
              simp only [hrv0, Bool.false_eq_true, ↓reduceIte] at hrest
              rcases ih (start + 1) false true anA (erA ++ r0.errors) okF appF anF erF hrest with
                ⟨h1', _, _, h4'⟩
              have hokF_false : okF = false := by
                have hmon : ∀ (zs : List Value) (s : Nat) (ap0 : Bool) (an0 : List Annotation)
                    (er0 : List ValidationError) (oF aF : Bool) (anF' : List Annotation) (erF' : List ValidationError),
                    foldStepIdx (fun (ok, app, an, er) i it =>
                      if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                      else
                        let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                        (evalFuel reg n subCtx uiS it).map fun res =>
                          if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                      s (false, ap0, an0, er0) zs = .ok (oF, aF, anF', erF') → oF = false := by
                  intro zs; induction zs with
                  | nil => intro _ _ _ _ _ _ _ _ h; cases h; rfl
                  | cons _ _ ihz =>
                    intro s ap0 an0 er0 oF aF anF' erF' h
                    simp only [foldStepIdx] at h
                    split at h
                    · simp only [StepResult.bind] at h; exact ihz _ _ _ _ _ _ _ _ h
                    · rcases stepResult_bind_ok_fa h with ⟨m, hm', hr'⟩
                      rcases stepResult_map_ok_fa hm' with ⟨r', _, rfl⟩
                      cases hrv' : r'.valid <;> simp only [hrv', ↓reduceIte, Bool.false_eq_true] at hr' <;>
                        exact ihz _ _ _ _ _ _ _ _ hr'
                exact hmon rest (start + 1) true anA (erA ++ r0.errors) okF appF anF erF hrest
              have happF_true : appF = true := by
                have hmon : ∀ (zs : List Value) (s : Nat) (ok0 : Bool) (an0 : List Annotation)
                    (er0 : List ValidationError) (oF aF : Bool) (anF' : List Annotation) (erF' : List ValidationError),
                    foldStepIdx (fun (ok, app, an, er) i it =>
                      if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                      else
                        let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                        (evalFuel reg n subCtx uiS it).map fun res =>
                          if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                      s (ok0, true, an0, er0) zs = .ok (oF, aF, anF', erF') → aF = true := by
                  intro zs; induction zs with
                  | nil => intro _ _ _ _ _ _ _ _ h; cases h; rfl
                  | cons _ _ ihz =>
                    intro s ok0 an0 er0 oF aF anF' erF' h
                    simp only [foldStepIdx] at h
                    split at h
                    · simp only [StepResult.bind] at h; exact ihz _ _ _ _ _ _ _ _ h
                    · rcases stepResult_bind_ok_fa h with ⟨m, hm', hr'⟩
                      rcases stepResult_map_ok_fa hm' with ⟨r', _, rfl⟩
                      cases hrv' : r'.valid <;> simp only [hrv', ↓reduceIte, Bool.false_eq_true] at hr' <;>
                        exact ihz _ _ _ _ _ _ _ _ hr'
                exact hmon rest (start + 1) false anA (erA ++ r0.errors) okF appF anF erF hrest
              refine ⟨?_, fun _ => Or.inr ⟨0, by simp, r0, by simpa using hev, by simpa using hr0, hrv0⟩,
                fun _ => Or.inr ⟨0, by simp, by simpa using hev⟩, h4'⟩
              intro d hd hnd
              cases d with
              | zero => exact ⟨r0, by simpa using hr0, (fun h => by rw [hokF_false] at h; cases h), happF_true⟩
              | succ d' =>
                have hnd' : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation (start + 1 + d') = false := by
                  simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd
                simpa [Nat.add_assoc, Nat.add_comm 1 d'] using h1' d' (by simp at hd; omega) hnd'
      rcases hchar1 xs 0 true false [] [] ok1 app1 an1 er1 hfl1 with ⟨hall1, hfail1, happ1, hne1⟩
      -- Transfer every unevaluated index under `a2` from an equivalent unevaluated index under `a1`!
      have heval2_idx : ∀ (j : Nat) (hj : j < xs.length),
          Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation j = false →
          ∃ r2, evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
            (ctx.instanceLocation.pushIndex j)) uiS xs[j] = .ok r2 ∧
            (ok1 = true → r2.valid = true) ∧
            (∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation) := by
        intro j hj hna2
        rcases coversEqvSuffix_uneval_exists hiff hj hna2 with ⟨r, hr, heqrj, hna1⟩
        rcases hall1 r hr (by simpa using hna1) with ⟨r1, hr1, hok1r, _⟩
        simp only [Nat.zero_add] at hr1
        rcases evalFuel_instanceLocation_shift reg n _ (ctx.instanceLocation.pushIndex j) uiS xs[r] r1 hr1 with
          ⟨r1', hr1', hv1', _⟩
        rw [withInstanceLoc_withInstanceLoc] at hr1'
        rcases evalFuel_of_value_eqv reg n _ uiS r1' (hwf_xs _ (List.getElem_mem hr))
          (hwf_xs _ (List.getElem_mem hj)) heqrj hr1' with ⟨r2, hr2, hv2', _⟩
        refine ⟨r2, hr2, fun hok => hv2'.symm.trans (hv1'.symm.trans (hok1r hok)),
          fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n _ uiS xs[j] r2 hr2 a ha')⟩
      -- Execute the `foldStepIdx` on `a2`!
      have hrun2 : ∀ (ys : List Value) (start : Nat) (hdrop : ys = xs.drop start)
          (okA appA : Bool) (anA : List Annotation) (erA : List ValidationError),
          (∀ a ∈ anA, a.instanceLocation ≠ ctx.instanceLocation) →
          ∃ ok2 app2 an2 er2,
            foldStepIdx (fun (ok, app, an, er) i item =>
              if Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation i then .ok (ok, app, an, er)
              else
                let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                (evalFuel reg n subCtx uiS item).map fun res =>
                  if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
              start (okA, appA, anA, erA) ys = .ok (ok2, app2, an2, er2) ∧
            (ok2 = true ↔ okA = true ∧ ∀ (d : Nat) (hd : d < ys.length),
              Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation (start + d) = false →
              ∀ r, evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
                (ctx.instanceLocation.pushIndex (start + d))) uiS ys[d] = .ok r → r.valid = true) ∧
            (app2 = true ↔ appA = true ∨ ∃ (d : Nat) (_ : d < ys.length),
              Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation (start + d) = false) ∧
            (∀ a ∈ an2, a.instanceLocation ≠ ctx.instanceLocation) := by
        intro ys; induction ys with
        | nil =>
          intro start _ okA appA anA erA hneA
          exact ⟨okA, appA, anA, erA, rfl, by simp, by simp, hneA⟩
        | cons item rest ih =>
          intro start hdrop okA appA anA erA hneA
          have hst_lt : start < xs.length := by
            by_cases hlt : start < xs.length
            · exact hlt
            · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)] at hdrop; cases hdrop
          have hitem : item = xs[start] := by
            have h0 : (item :: rest)[0] = (xs.drop start)[0]'(by rw [← hdrop]; simp) := by
              congr 1
            simpa [List.getElem_drop] using h0
          have hrest_drop : rest = xs.drop (start + 1) := by
            have htl := congrArg List.tail hdrop
            simpa [List.tail_drop] using htl
          simp only [foldStepIdx]
          cases hev : Annotation.isItemEvaluatedAt a2.annots ctx.instanceLocation start with
          | true =>
            simp only [↓reduceIte, StepResult.bind]
            rcases ih (start + 1) hrest_drop okA appA anA erA hneA with ⟨ok2, app2, an2, er2, hf2, hok2, happ2, hne2⟩
            refine ⟨ok2, app2, an2, er2, hf2, ?_, ?_, hne2⟩
            · rw [hok2]; constructor
              · rintro ⟨hA, hrest⟩; refine ⟨hA, fun d hd hnd r hr => ?_⟩
                cases d with
                | zero => simp [hev] at hnd
                | succ d' =>
                  exact hrest d' (by simp at hd; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd) r
                    (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr)
              · rintro ⟨hA, hall⟩; refine ⟨hA, fun d' hd' hnd' r hr => ?_⟩
                exact hall (d' + 1) (by simp; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd') r
                  (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr)
            · rw [happ2]; constructor
              · rintro (hA | ⟨d', hd', hnd'⟩)
                · exact Or.inl hA
                · exact Or.inr ⟨d' + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd'⟩
              · rintro (hA | ⟨d, hd, hnd⟩)
                · exact Or.inl hA
                · cases d with
                  | zero => simp [hev] at hnd
                  | succ d' => exact Or.inr ⟨d', by simp at hd; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases heval2_idx start hst_lt hev with ⟨r0, hr0, _, hne0⟩
            rw [← hitem] at hr0
            simp only [hr0, StepResult.map, StepResult.bind]
            cases hrv0 : r0.valid with
            | true =>
              simp only [↓reduceIte]
              have hneA' : ∀ a ∈ anA ++ r0.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hneA a h; exact hne0 a h
              rcases ih (start + 1) hrest_drop okA true (anA ++ r0.annotations) erA hneA' with
                ⟨ok2, app2, an2, er2, hf2, hok2, happ2, hne2⟩
              refine ⟨ok2, app2, an2, er2, hf2, ?_, ?_, hne2⟩
              · rw [hok2]; constructor
                · rintro ⟨hA, hrest⟩; refine ⟨hA, fun d hd hnd r hr => ?_⟩
                  cases d with
                  | zero =>
                    simp only [Nat.add_zero, List.getElem_cons_zero] at hr
                    have hreq : r0 = r := by rw [hr0] at hr; exact StepResult.ok.inj hr
                    exact hreq ▸ hrv0
                  | succ d' =>
                    exact hrest d' (by simp at hd; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd) r
                      (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr)
                · rintro ⟨hA, hall⟩; refine ⟨hA, fun d' hd' hnd' r hr => ?_⟩
                  exact hall (d' + 1) (by simp; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hnd') r
                    (by simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hr)
              · rw [happ2]; simp only [true_or, true_iff]
                exact Or.inr ⟨0, by simp, by simpa using hev⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases ih (start + 1) hrest_drop false true anA (erA ++ r0.errors) hneA with
                ⟨ok2, app2, an2, er2, hf2, hok2, happ2, hne2⟩
              refine ⟨ok2, app2, an2, er2, hf2, ?_, ?_, hne2⟩
              · rw [hok2]; simp only [Bool.false_eq_true, false_and, false_iff]
                rintro ⟨_, hall⟩
                have ht := hall 0 (by simp) (by simpa using hev) r0 (by simpa using hr0)
                rw [hrv0] at ht; cases ht
              · rw [happ2]; simp only [true_or, true_iff]
                exact Or.inr ⟨0, by simp, by simpa using hev⟩
      rcases hrun2 xs 0 (by simp) true false [] [] (fun _ h => by cases h) with
        ⟨ok2, app2, an2, er2, hfl2, hok2, happ2, hne2⟩
      have hok_eq : ok1 = ok2 := by
        cases h1v : ok1 with
        | true =>
          symm; rw [hok2]; refine ⟨rfl, fun d hd hnd r hr => ?_⟩
          simp only [Nat.zero_add] at hnd hr
          rcases heval2_idx d hd hnd with ⟨r2, hr2, hok1r, _⟩
          have hreq : r2 = r := by rw [hr2] at hr; exact StepResult.ok.inj hr
          exact hreq ▸ hok1r h1v
        | false =>
          cases h2v : ok2 with
          | false => rfl
          | true =>
            exfalso
            rcases hfail1 h1v with hbad | ⟨d, hd, r1, hnd1, hr1, hrv1⟩
            · cases hbad
            · simp only [Nat.zero_add] at hnd1 hr1
              rcases coversEqvSuffix_uneval_exists (fun i hi => (hiff i hi).symm) hd hnd1 with
                ⟨j, hj, heqjd, hnd2⟩
              rcases evalFuel_instanceLocation_shift reg n _ (ctx.instanceLocation.pushIndex j) uiS xs[d] r1 hr1 with
                ⟨r1', hr1', hv1', _⟩
              rw [withInstanceLoc_withInstanceLoc] at hr1'
              rcases evalFuel_of_value_eqv reg n _ uiS r1' (hwf_xs _ (List.getElem_mem hd))
                (hwf_xs _ (List.getElem_mem hj)) (Value.eqv_symm heqjd) hr1' with ⟨r2, hr2, hv2', _⟩
              have hrt := (hok2.mp h2v).2 j hj (by simpa using hnd2) r2 (by simpa using hr2)
              have hrf : r2.valid = false := hv2'.symm.trans (hv1'.symm.trans hrv1)
              rw [hrf] at hrt; cases hrt
      have happ_eq : app1 = app2 := by
        cases ha1v : app1 with
        | true =>
          symm; rw [happ2]; right
          rcases happ1 ha1v with hbad | ⟨d, hd, hnd1⟩
          · cases hbad
          · simp only [Nat.zero_add] at hnd1
            rcases coversEqvSuffix_uneval_exists (fun i hi => (hiff i hi).symm) hd hnd1 with
              ⟨j, hj, _, hnd2⟩
            exact ⟨j, hj, by simpa using hnd2⟩
        | false =>
          cases ha2v : app2 with
          | false => rfl
          | true =>
            exfalso
            rcases happ2.mp ha2v with hbad | ⟨j, hj, hnd2⟩
            · cases hbad
            · simp only [Nat.zero_add] at hnd2
              rcases coversEqvSuffix_uneval_exists hiff hj hnd2 with ⟨d, hd, _, hnd1⟩
              rcases hall1 d hd (by simpa using hnd1) with ⟨_, _, _, ha1t⟩
              rw [ha1v] at ha1t; cases ha1t
      (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
      subst hok_eq; subst happ_eq
      cases ok1 with
      | false => exact objAccLocalRel_fail _ _ ha
      | true =>
        have ha1 := objAccLocalRel_addAnnots_ne ha (hne1 (fun _ h => by cases h)) hne2
        cases app1 with
        | false => exact ha1
        | true =>
          exact objAccLocalRel_addAnnots_same ha1 (fun _ ys hy => by
            injection hy with hxy; subst hxy
            exact ⟨hwf_xs, itemsPrefixOrEqv_unevaluatedItems_true ctx.instanceLocation ctx.schemaLocation xs⟩)

/-- Step 17 (`unevaluatedProperties`) on the SAME schema `upS` when prior annotations satisfy
`LocalAnnotsRel`: works identically for BOTH modes! -/
private theorem evalUnevaluatedPropertiesStep_same_lift {exactMode : Bool} (reg : Registry) (n : Nat)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) {a1 a2 b1 : ObjAcc}
    (ha : ObjAccLocalRel exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx o v a1 = .ok b1) :
    ∃ b2, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx o v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
  unfold evalUnevaluatedPropertiesStep at h1 ⊢
  by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
  · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨a2, rfl, ha⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases ho : o.unevaluatedProperties with
    | none => rw [ho] at h1; cases h1; exact ⟨a2, rfl, ha⟩
    | some upS =>
      rw [ho] at h1
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        cases h1; exact ⟨a2, rfl, ha⟩
      | obj fs =>
    dsimp only at h1 ⊢
    rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
    have hsame : ∀ (entries : List (String × Value)) (st : Bool × List String × List Annotation × List ValidationError),
        (∀ p ∈ entries,
          Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation p.1 =
          Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation p.1) →
        foldStep (fun (ok, ks, an, er) (k, val) =>
          if Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k then .ok (ok, ks, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push k)
            (evalFuel reg n subCtx upS val).map fun res =>
              if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
          st entries =
        foldStep (fun (ok, ks, an, er) (k, val) =>
          if Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation k then .ok (ok, ks, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push k)
            (evalFuel reg n subCtx upS val).map fun res =>
              if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
          st entries := by
      intro entries; induction entries with
      | nil => intro _ _; rfl
      | cons kv rest ih =>
        rcases kv with ⟨k, val⟩
        intro st heq
        simp only [foldStep]
        rw [heq (k, val) List.mem_cons_self]
        cases (if Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation k = true then
            StepResult.ok st
          else
            StepResult.map
              (fun res => if res.valid = true then (st.1, st.2.1 ++ [k], st.2.2.1 ++ res.annotations, st.2.2.2)
                else (false, st.2.1 ++ [k], st.2.2.1, st.2.2.2 ++ res.errors))
              (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc
                (ctx.instanceLocation.push k)) upS val)) with
        | err _ => rfl
        | outOfFuel => rfl
        | ok mid => exact ih mid (fun p hp => heq p (List.mem_cons_of_mem _ hp))
    have hfl2 := (hsame fs (true, [], [], []) (fun ⟨k, val⟩ hp => ha.2 k ⟨val, hp⟩)).symm.trans hfl1
    (try dsimp only at hfl2); erw [hfl2]; simp only [StepResult.map]; refine ⟨_, rfl, ?_⟩
    cases ok1 with
    | false => exact objAccLocalRel_fail _ _ ha
    | true =>
      exact objAccLocalRel_addAnnots_same
        (objAccLocalRel_addAnnots_same ha (fun _ _ h => by cases h))
        (fun _ _ h => by cases h)

/-! #### Single-Frame Lift Across All 17 Constructors of `ObjFrame` -/

private theorem objFrame_plug_strip (f : ObjFrame) (s1 s2 : Schema) :
    (f.plug s1).stripSubschemas = (f.plug s2).stripSubschemas := by
  cases f <;> rfl

private theorem objFrame_plug_unknown (f : ObjFrame) (s : Schema) :
    (f.plug s).unknown = (f.plug (.bool true)).unknown := by
  cases f <;> rfl

private theorem objFrame_plug_prefixItems_len (f : ObjFrame) (s1 s2 : Schema) :
    (match (f.plug s1).prefixItems with | some ps => ps.length | none => 0) =
    (match (f.plug s2).prefixItems with | some ps => ps.length | none => 0) := by
  cases f <;> simp [ObjFrame.plug]

private theorem objFrame_plug_isCovered (f : ObjFrame) (s1 s2 : Schema) (k : String) :
    (((f.plug s1).properties.getD []).any (fun (pk, _) => pk == k) ||
     ((f.plug s1).patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) =
    (((f.plug s2).properties.getD []).any (fun (pk, _) => pk == k) ||
     ((f.plug s2).patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)) := by
  cases f <;> simp [ObjFrame.plug, List.any_append]

/-- Helper for lifting `allOf` / `anyOf` / `oneOf` when the hole is inside `pre ++ s :: post`. -/
private theorem list_hole_lift {exactMode : Bool} (reg : Registry) (n1 : Nat) (ctx : EvalCtx)
    (kw : String) (v : Value) (pre post : List Schema) {s1 s2 : Schema}
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hpreN : exactMode = false → listNSU pre = true)
    (hpostN : exactMode = false → listNSU post = true)
    (hsub : LocalOutcomesAgree exactMode reg
      ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
      ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 v)
    {σ α : Type} (getVal : σ → α) (getAn : σ → List Annotation)
    (upd : σ → EvalOutcome → σ)
    (hupd_same : ∀ sA sB r, getVal sA = getVal sB →
      LocalAnnotsRel exactMode ctx.instanceLocation v (getAn sA) (getAn sB) →
      (exactMode = false → ∀ xs, v = .arr xs → ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs) →
      getVal (upd sA r) = getVal (upd sB r) ∧
      LocalAnnotsRel exactMode ctx.instanceLocation v (getAn (upd sA r)) (getAn (upd sB r)))
    (hupd_hole : ∀ sA r1 r2, LocalOutcomeRel exactMode ctx.instanceLocation v r1 r2 →
      (exactMode = false → ∀ xs, v = .arr xs → ItemsPrefixOrEqv (getAn sA) ctx.instanceLocation xs) →
      getVal (upd sA r1) = getVal (upd sA r2) ∧
      LocalAnnotsRel exactMode ctx.instanceLocation v (getAn (upd sA r1)) (getAn (upd sA r2)))
    (hupd_shape : ∀ sA r xs, ItemsPrefixOrEqv (getAn sA) ctx.instanceLocation xs →
      ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs →
      ItemsPrefixOrEqv (getAn (upd sA r)) ctx.instanceLocation xs)
    {init st1 : σ}
    (hinit_shape : ∀ xs, ItemsPrefixOrEqv (getAn init) ctx.instanceLocation xs)
    (hfl : foldStepIdx (fun st i sub =>
        (evalFuel reg n1 (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
        0 init (pre ++ s1 :: post) = .ok st1) :
    ∃ n2 st2,
      foldStepIdx (fun st i sub =>
        (evalFuel reg n2 (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
        0 init (pre ++ s2 :: post) = .ok st2 ∧
      getVal st1 = getVal st2 ∧
      LocalAnnotsRel exactMode ctx.instanceLocation v (getAn st1) (getAn st2) := by
  have hsplit : ∀ {γ β : Type} (f : β → Nat → γ → StepResult β) (xs ys : List γ) (idx : Nat) (st : β),
      foldStepIdx f idx st (xs ++ ys) =
        (foldStepIdx f idx st xs).bind (fun mid => foldStepIdx f (idx + xs.length) mid ys) := by
    intro γ β f xs; induction xs with
    | nil => intro ys idx st; simp [foldStepIdx, StepResult.bind]
    | cons x rest ih =>
      intro ys idx st; simp only [List.cons_append, foldStepIdx, List.length_cons]
      cases f st idx x with
      | err _ => rfl
      | outOfFuel => rfl
      | ok mid =>
        simp only [StepResult.bind]
        rw [ih ys (idx + 1) mid, show idx + 1 + rest.length = idx + (rest.length + 1) by omega]
        rfl
  rw [hsplit] at hfl
  rcases stepResult_bind_ok_fa hfl with ⟨midPre, hpre1, htail1⟩
  simp only [foldStepIdx] at htail1
  rcases stepResult_bind_ok_fa htail1 with ⟨midHole1, hhole1, hpost1⟩
  rcases stepResult_map_ok_fa hhole1 with ⟨r1, hr1, rfl⟩
  have hholeAgree := localOutcomesAgree_lift_ctx (kws := [kw, toString (0 + pre.length)]) hsub ctx.instanceLocation
  have hctx1 : ((ctx.enterSubschema reg [kw, toString (0 + pre.length)] s1).withInstanceLoc ctx.instanceLocation) =
               ctx.enterSubschema reg [kw, toString (0 + pre.length)] s1 := by
    have hloc := enterSubschema_instanceLocation ctx reg [kw, toString (0 + pre.length)] s1
    cases hc : ctx.enterSubschema reg [kw, toString (0 + pre.length)] s1
    rw [hc] at hloc; dsimp only at hloc; subst hloc; rfl
  have hctx2 : ((ctx.enterSubschema reg [kw, toString (0 + pre.length)] s2).withInstanceLoc ctx.instanceLocation) =
               ctx.enterSubschema reg [kw, toString (0 + pre.length)] s2 := by
    have hloc := enterSubschema_instanceLocation ctx reg [kw, toString (0 + pre.length)] s2
    cases hc : ctx.enterSubschema reg [kw, toString (0 + pre.length)] s2
    rw [hc] at hloc; dsimp only at hloc; subst hloc; rfl
  rw [hctx1, hctx2] at hholeAgree
  rcases hholeAgree.1 r1 ⟨n1, hr1⟩ with ⟨r2, ⟨nHole, hr2⟩, hrelHole⟩
  rw [enterSubschema_instanceLocation] at hrelHole
  have hmidPre_shape : exactMode = false → ∀ xs, v = .arr xs →
      ItemsPrefixOrEqv (getAn midPre) ctx.instanceLocation xs := by
    intro hm xs hv; subst hv
    exact list_comb_annots_shape reg (hreg hm) n1 ctx kw xs getAn upd
      (fun st r hs hr => hupd_shape st r xs hs hr) pre 0 init midPre (hpreN hm) (hinit_shape xs) hpre1
  have hmidRel := hupd_hole midPre r1 r2 hrelHole hmidPre_shape
  have hpostLift : ∀ (ys : List Schema) (idx : Nat) (sA sB sA' : σ),
      (exactMode = false → listNSU ys = true) →
      getVal sA = getVal sB →
      LocalAnnotsRel exactMode ctx.instanceLocation v (getAn sA) (getAn sB) →
      foldStepIdx (fun st i sub =>
        (evalFuel reg n1 (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
        idx sA ys = .ok sA' →
      ∃ sB',
        foldStepIdx (fun st i sub =>
          (evalFuel reg n1 (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
          idx sB ys = .ok sB' ∧
        getVal sA' = getVal sB' ∧
        LocalAnnotsRel exactMode ctx.instanceLocation v (getAn sA') (getAn sB') := by
    intro ys; induction ys with
    | nil => intro _ sA sB sA' _ hok han hf; cases hf; exact ⟨sB, rfl, hok, han⟩
    | cons sub rest ihr =>
      intro idx sA sB sA' hnsu hok han hf
      simp only [foldStepIdx] at hf ⊢
      rcases stepResult_bind_ok_fa hf with ⟨m1, hm1, hrest1⟩
      rcases stepResult_map_ok_fa hm1 with ⟨r, hr, rfl⟩
      rw [hr]; simp only [StepResult.map, StepResult.bind]
      have hrsh : exactMode = false → ∀ xs, v = .arr xs → ItemsPrefixOrEqv r.annotations ctx.instanceLocation xs := by
        intro hm xs hv; subst hv
        have hns := hnsu hm; rw [listNSU.eq_def] at hns; simp only [Bool.and_eq_true] at hns
        have h := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg [kw, toString idx] sub) sub xs r hns.1 hr
        rwa [enterSubschema_instanceLocation] at h
      have hmRel := hupd_same sA sB r hok han hrsh
      exact ihr (idx + 1) _ _ sA'
        (fun hm => by have hns := hnsu hm; rw [listNSU.eq_def] at hns; simp only [Bool.and_eq_true] at hns; exact hns.2)
        hmRel.1 hmRel.2 hrest1
  rcases hpostLift post (0 + pre.length + 1) (upd midPre r1) (upd midPre r2) st1
    hpostN hmidRel.1 hmidRel.2 hpost1 with ⟨st2, hpost2, hokF, hanF⟩
  refine ⟨max n1 nHole, st2, ?_, hokF, hanF⟩
  rw [hsplit]
  have hpre2 := stepMonoFA_foldStepIdx
    (f := fun n st i sub => (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
    (fun st i sub => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _)) pre 0 init (Nat.le_max_left n1 nHole) hpre1
  have hr2' := evalFuel_mono_ok reg (Nat.le_max_right n1 nHole) _ s2 v hr2
  have hpost2' := stepMonoFA_foldStepIdx
    (f := fun n st i sub => (evalFuel reg n (ctx.enterSubschema reg [kw, toString i] sub) sub v).map (upd st))
    (fun st i sub => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _)) post (0 + pre.length + 1) (upd midPre r2)
    (Nat.le_max_left n1 nHole) hpost2
  (try dsimp only at hpre2); erw [hpre2]; simp only [StepResult.bind, foldStepIdx, hr2', StepResult.map]
  exact hpost2'

private theorem foldStep_append_fa {α β : Type} (f : β → α → StepResult β) (xs ys : List α) (st : β) :
    foldStep f st (xs ++ ys) = (foldStep f st xs).bind (fun mid => foldStep f mid ys) := by
  induction xs generalizing st with
  | nil => simp [foldStep, StepResult.bind]
  | cons x rest ih =>
    simp only [List.cons_append, foldStep]
    cases f st x with
    | err _ => rfl
    | outOfFuel => rfl
    | ok mid => exact ih mid

private theorem foldStepIdx_append_fa {α β : Type} (f : β → Nat → α → StepResult β)
    (xs ys : List α) (idx : Nat) (st : β) :
    foldStepIdx f idx st (xs ++ ys) =
      (foldStepIdx f idx st xs).bind (fun mid => foldStepIdx f (idx + xs.length) mid ys) := by
  induction xs generalizing idx st with
  | nil => simp [foldStepIdx, StepResult.bind]
  | cons x rest ih =>
    simp only [List.cons_append, foldStepIdx, List.length_cons]
    cases f st idx x with
    | err _ => rfl
    | outOfFuel => rfl
    | ok mid =>
      simp only [StepResult.bind]
      rw [ih (idx + 1) mid, show idx + 1 + rest.length = idx + (rest.length + 1) by omega]
      rfl

/-- Step index (3..17) in `evalObjBody` where an `ObjFrame`'s hole resides. -/
private def ObjFrame.holeStep : ObjFrame → Nat
  | .allOf _ _ _ => 3
  | .anyOf _ _ _ => 4
  | .oneOf _ _ _ => 5
  | .«not» _ => 6
  | .«if» _ | .«then» _ | .«else» _ => 7
  | .dependentSchemas _ _ _ _ => 8
  | .prefixItems _ _ _ => 9
  | .items _ => 10
  | .contains _ => 11
  | .properties _ _ _ _ => 12
  | .patternProperties _ _ _ _ => 13
  | .additionalProperties _ => 14
  | .propertyNames _ => 15
  | .unevaluatedItems _ => 16
  | .unevaluatedProperties _ => 17

/-- Two-phase invariant across the 17 steps of `evalObjBody` on `f.plug s1` vs `f.plug s2`:
- `beforeHole = true`: `a1 = a2` and (in standard mode on arrays) `ItemsPrefixOrEqv a1.annots`.
- `beforeHole = false`: `ObjAccLocalRel exactMode loc v a1 a2`. -/
private def AccInv (beforeHole : Bool) (exactMode : Bool) (loc : JsonPointer) (v : Value)
    (a1 a2 : ObjAcc) : Prop :=
  ObjAccLocalRel exactMode loc v a1 a2 ∧
  (beforeHole = true → a1 = a2 ∧
    (exactMode = false → ∀ xs, v = .arr xs → ItemsPrefixOrEqv a1.annots loc xs))

private theorem accInv_to_false {b exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} (h : AccInv b exactMode loc v a1 a2) :
    AccInv false exactMode loc v a1 a2 :=
  ⟨h.1, fun hb => by cases hb⟩

private theorem accInv_of_local {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a1 a2 : ObjAcc} (h : ObjAccLocalRel exactMode loc v a1 a2) :
    AccInv false exactMode loc v a1 a2 :=
  ⟨h, fun hb => by cases hb⟩

private theorem accInv_of_eq_shape {exactMode : Bool} {loc : JsonPointer} {v : Value}
    {a : ObjAcc} (hsh : exactMode = false → ∀ xs, v = .arr xs → ItemsPrefixOrEqv a.annots loc xs) :
    AccInv true exactMode loc v a a :=
  ⟨⟨rfl, localAnnotsRel_refl exactMode loc v a.annots⟩, fun _ => ⟨rfl, hsh⟩⟩

/-- Every non-hole step `k` on an `ObjFrame` preserves `AccInv b` for BOTH `b = true` and `b = false`. -/
private theorem accInv_step_same {b exactMode : Bool} {loc : JsonPointer} {v : Value}
    {step : ObjAcc → StepResult ObjAcc}
    {a1 a2 b1 : ObjAcc}
    (ha : AccInv b exactMode loc v a1 a2)
    (h1 : step a1 = .ok b1)
    (hlocal : ∀ a1 a2 b1, ObjAccLocalRel exactMode loc v a1 a2 → step a1 = .ok b1 →
      ∃ b2, step a2 = .ok b2 ∧ ObjAccLocalRel exactMode loc v b1 b2)
    (hshape : exactMode = false → ∀ xs, v = .arr xs →
      ItemsPrefixOrEqv a1.annots loc xs → ItemsPrefixOrEqv b1.annots loc xs) :
    ∃ b2, step a2 = .ok b2 ∧ AccInv b exactMode loc v b1 b2 := by
  cases b with
  | false =>
    rcases hlocal a1 a2 b1 ha.1 h1 with ⟨b2, hb2, hrel⟩
    exact ⟨b2, hb2, accInv_of_local hrel⟩
  | true =>
    rcases ha.2 rfl with ⟨rfl, hsh⟩
    exact ⟨b1, h1, accInv_of_eq_shape (fun hm xs hv => hshape hm xs hv (hsh hm xs hv))⟩

private theorem objNoSpoofedUnknown_of_frame {exactMode : Bool} {f : ObjFrame}
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true) :
    exactMode = false → objNoSpoofedUnknown (f.plug (.bool true)) = true := by
  intro hm; have h := hfnsu hm
  unfold ObjFrame.noSpoofedUnknown at h
  rw [schemaNoSpoofedUnknown.eq_def] at h; exact h

private theorem hsub_at_fa {exactMode : Bool} (reg : Registry) (n1 : Nat) (ctx : EvalCtx)
    {s1 s2 : Schema}
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (kws : List String) (instLoc : JsonPointer) (w : Value) (r1 : EvalOutcome)
    (hwf_w : exactMode = false → w.WellFormed)
    (hr1 : evalFuel reg n1 ((ctx.enterSubschema reg kws s1).withInstanceLoc instLoc) s1 w = .ok r1) :
    ∃ n2 r2, evalFuel reg n2 ((ctx.enterSubschema reg kws s2).withInstanceLoc instLoc) s2 w = .ok r2 ∧
      LocalOutcomeRel exactMode instLoc w r1 r2 := by
  rcases (localOutcomesAgree_lift_ctx (kws := kws) (hsub w hwf_w) instLoc).1 r1 ⟨n1, hr1⟩ with
    ⟨r2, ⟨n2, hr2⟩, hrel⟩
  exact ⟨n2, r2, hr2, hrel⟩

private theorem hsub_same_fa {exactMode : Bool} (reg : Registry) (n1 : Nat) (ctx : EvalCtx)
    {s1 s2 : Schema}
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (kws : List String) (w : Value) (r1 : EvalOutcome)
    (hwf_w : exactMode = false → w.WellFormed)
    (hr1 : evalFuel reg n1 (ctx.enterSubschema reg kws s1) s1 w = .ok r1) :
    ∃ n2 r2, evalFuel reg n2 (ctx.enterSubschema reg kws s2) s2 w = .ok r2 ∧
      LocalOutcomeRel exactMode ctx.instanceLocation w r1 r2 := by
  have h1 : (ctx.enterSubschema reg kws s1).withInstanceLoc ctx.instanceLocation =
            ctx.enterSubschema reg kws s1 := by
    have hl := enterSubschema_instanceLocation ctx reg kws s1
    cases hc : ctx.enterSubschema reg kws s1; rw [hc] at hl; dsimp only at hl; subst hl; rfl
  have h2 : (ctx.enterSubschema reg kws s2).withInstanceLoc ctx.instanceLocation =
            ctx.enterSubschema reg kws s2 := by
    have hl := enterSubschema_instanceLocation ctx reg kws s2
    cases hc : ctx.enterSubschema reg kws s2; rw [hc] at hl; dsimp only at hl; subst hl; rfl
  rw [← h1] at hr1
  rcases hsub_at_fa reg n1 ctx hsub kws ctx.instanceLocation w r1 hwf_w hr1 with ⟨n2, r2, hr2, hrel⟩
  rw [h2] at hr2
  exact ⟨n2, r2, hr2, hrel⟩

-- Step 1: ref
private theorem evalObjBody_frame_step1 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (1 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalRefStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalRefStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (2 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    have h1eq : decide (1 ≤ f.holeStep) = true := by cases f <;> rfl
    have h2eq : decide (2 ≤ f.holeStep) = true := by cases f <;> rfl
    rw [h1eq] at ha; rw [h2eq]
    have href : o1.ref = o2.ref := by cases f <;> rfl
    have h1' : evalRefStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
      unfold evalRefStep at h1 ⊢; rw [href] at h1; exact h1
    rcases accInv_step_same ha h1'
      (fun x y z hxy hx => evalRefStep_same_lift reg n1 ctx o2 v hreg hwf hxy hx)
      (fun hm xs hv hsh => by
        subst hv; unfold evalRefStep at h1'; split at h1'
        · cases h1'; exact hsh
        · cases ho : o2.ref with
          | none => rw [ho] at h1'; cases h1'; exact hsh
          | some refStr =>
            rw [ho] at h1'; dsimp only at h1'
            cases hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
            | none => rw [hres] at h1'; cases h1'
            | some target =>
              rw [hres] at h1'; rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
              unfold ObjAcc.mergeOutcome; split
              · exact itemsPrefixOrEqv_append hsh
                  (evalFuel_std_items_shape reg (hreg hm) n1 (ctx.fromResolved target) target.schema xs r ((hreg hm).1 _ _ _ _ hres) hr)
              · exact hsh) with ⟨b2, hb2, hrel⟩
    exact ⟨n1, b2, hb2, hrel⟩

-- Step 2: dynamicRef
private theorem evalObjBody_frame_step2 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hwf : exactMode = false → v.WellFormed)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (2 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalDynamicRefStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalDynamicRefStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (3 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    have h2eq : decide (2 ≤ f.holeStep) = true := by cases f <;> rfl
    have h3eq : decide (3 ≤ f.holeStep) = true := by cases f <;> rfl
    rw [h2eq] at ha; rw [h3eq]
    have hdref : o1.dynamicRef = o2.dynamicRef := by cases f <;> rfl
    have h1' : evalDynamicRefStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
      unfold evalDynamicRefStep at h1 ⊢; rw [hdref] at h1; exact h1
    rcases accInv_step_same ha h1'
      (fun x y z hxy hx => evalDynamicRefStep_same_lift reg n1 ctx o2 v hreg hwf hxy hx)
      (fun hm xs hv hsh => by
        subst hv; unfold evalDynamicRefStep at h1'; split at h1'
        · cases h1'; exact hsh
        · cases ho : o2.dynamicRef with
          | none => rw [ho] at h1'; cases h1'; exact hsh
          | some drefStr =>
            rw [ho] at h1'; dsimp only at h1'
            cases hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
            | none => rw [hres] at h1'; cases h1'
            | some target =>
              rw [hres] at h1'; rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩
              unfold ObjAcc.mergeOutcome; split
              · exact itemsPrefixOrEqv_append hsh
                  (evalFuel_std_items_shape reg (hreg hm) n1 (ctx.fromResolved target) target.schema xs r ((hreg hm).2 _ _ _ _ hres) hr)
              · exact hsh) with ⟨b2, hb2, hrel⟩
    exact ⟨n1, b2, hb2, hrel⟩

-- Step 3: allOf
private theorem evalObjBody_frame_step3 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (3 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAllOfStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalAllOfStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (4 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 3 a1 a2 at ha
    change evalAllOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalAllOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 4 b1 b2
    have hf_parts := objNoSpoofedUnknown_of_frame hfnsu
    cases hf : f with
    | allOf base pre post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have ho1 : o1.allOf = some (pre ++ s1 :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.allOf = some (pre ++ s2 :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalAllOfStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
        have hns : exactMode = false → listNSU pre = true ∧ listNSU post = true := by
          intro hm; have hp := hf_parts hm; rw [hf, objNoSpoofedUnknown_unfold] at hp
          simp only [ObjFrame.plug, optListNSU, listNSU_append, listNSU, schemaNoSpoofedUnknown,
            Bool.and_eq_true] at hp
          exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2⟩
        rcases list_hole_lift (σ := Bool × List Annotation × List ValidationError) (α := Bool)
          reg n1 ctx "allOf" v pre post hreg (fun hm => (hns hm).1) (fun hm => (hns hm).2)
          (hsub v hwf) (fun s => s.1) (fun s => s.2.1)
          (fun (ok, an, er) r => if r.valid then (ok, an ++ r.annotations, er) else (false, an, er ++ r.errors))
          (fun ⟨okA, anA, _⟩ ⟨okB, anB, _⟩ r hok han hrsh => by
            dsimp only at hok han ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, han⟩
            · exact ⟨hok, localAnnotsRel_append_right han (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hrsh hm xs hv⟩)⟩)
          (fun ⟨okA, anA, _⟩ r1 r2 hr hanSh => by
            dsimp only at hanSh ⊢; rw [hr.1]
            cases hrv : r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, localAnnotsRel_refl _ _ _ _⟩
            · exact ⟨trivial, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv)) (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hanSh hm xs hv⟩)⟩)
          (fun ⟨_, anA, _⟩ r xs hs hr => by
            dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
          (fun xs => itemsPrefixOrEqv_nil _ xs) hfl1 with ⟨n2, ⟨ok2, an2, er2⟩, hfl2, hokE, hanE⟩
        refine ⟨n2, _, by rw [hfl2]; rfl, accInv_of_local ?_⟩
        dsimp only at hokE hanE; subst hokE
        cases ok1 with
        | false => exact ⟨rfl, localAnnotsRel_refl _ _ _ _⟩
        | true =>
          exact ⟨rfl, localAnnotsRel_append_left hanE (fun hm xs hv =>
            ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hshA hm xs hv⟩)⟩
    | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hall : o1.allOf = o2.allOf := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalAllOfStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalAllOfStep at h1 ⊢; rw [hall] at h1; exact h1
      have hns : exactMode = false → optListNSU o2.allOf = true := by
        intro hm; have hp := hf_parts hm; rw [objNoSpoofedUnknown_unfold] at hp
        simp only [Bool.and_eq_true] at hp
        have heq : o2.allOf = (f.plug (.bool true)).allOf := by dsimp only [o2]; rw [hf]; rfl
        rw [heq]; exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hbeq : decide (3 ≤ f.holeStep) = decide (4 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalAllOfStep_same_lift reg n1 ctx o2 v hreg hwf hns hxy hx)
        (fun hm xs hv hsh => by
          subst hv; unfold evalAllOfStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.allOf with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some subs =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have hss : listNSU subs = true := by have h := hns hm; rw [ho, optListNSU.eq_def] at h; exact h
              dsimp only; split
              · exact itemsPrefixOrEqv_append hsh (list_comb_annots_shape reg (hreg hm) n1 ctx "allOf" xs (fun s => s.2.1)
                  (fun (ok, an, er) r => if r.valid then (ok, an ++ r.annotations, er) else (false, an, er ++ r.errors))
                  (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  subs 0 (true, [], []) (ok, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl)
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 4: anyOf
private theorem evalObjBody_frame_step4 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (4 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAnyOfStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalAnyOfStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (5 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 4 a1 a2 at ha
    change evalAnyOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalAnyOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 5 b1 b2
    have hf_parts := objNoSpoofedUnknown_of_frame hfnsu
    cases hf : f with
    | anyOf base pre post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have ho1 : o1.anyOf = some (pre ++ s1 :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.anyOf = some (pre ++ s2 :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalAnyOfStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
        have hns : exactMode = false → listNSU pre = true ∧ listNSU post = true := by
          intro hm; have hp := hf_parts hm; rw [hf, objNoSpoofedUnknown_unfold] at hp
          simp only [ObjFrame.plug, optListNSU, listNSU_append, listNSU, schemaNoSpoofedUnknown,
            Bool.and_eq_true] at hp
          exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2⟩
        rcases list_hole_lift (σ := Bool × List Annotation × List ValidationError) (α := Bool)
          reg n1 ctx "anyOf" v pre post hreg (fun hm => (hns hm).1) (fun hm => (hns hm).2)
          (hsub v hwf) (fun s => s.1) (fun s => s.2.1)
          (fun (ok, an, er) r => if r.valid then (true, an ++ r.annotations, er) else (ok, an, er ++ r.errors))
          (fun ⟨okA, anA, _⟩ ⟨okB, anB, _⟩ r hok han hrsh => by
            dsimp only at hok han ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hok, han⟩
            · exact ⟨trivial, localAnnotsRel_append_right han (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hrsh hm xs hv⟩)⟩)
          (fun ⟨okA, anA, _⟩ r1 r2 hr hanSh => by
            dsimp only at hanSh ⊢; rw [hr.1]
            cases hrv : r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, localAnnotsRel_refl _ _ _ _⟩
            · exact ⟨trivial, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv)) (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hanSh hm xs hv⟩)⟩)
          (fun ⟨_, anA, _⟩ r xs hs hr => by
            dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
          (fun xs => itemsPrefixOrEqv_nil _ xs) hfl1 with ⟨n2, ⟨ok2, an2, er2⟩, hfl2, hokE, hanE⟩
        refine ⟨n2, _, by rw [hfl2]; rfl, accInv_of_local ?_⟩
        dsimp only at hokE hanE; subst hokE
        cases ok1 with
        | false => exact ⟨rfl, localAnnotsRel_refl _ _ _ _⟩
        | true =>
          exact ⟨rfl, localAnnotsRel_append_left hanE (fun hm xs hv =>
            ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hshA hm xs hv⟩)⟩
    | allOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hany : o1.anyOf = o2.anyOf := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalAnyOfStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalAnyOfStep at h1 ⊢; rw [hany] at h1; exact h1
      have hns : exactMode = false → optListNSU o2.anyOf = true := by
        intro hm; have hp := hf_parts hm; rw [objNoSpoofedUnknown_unfold] at hp
        simp only [Bool.and_eq_true] at hp
        have heq : o2.anyOf = (f.plug (.bool true)).anyOf := by dsimp only [o2]; rw [hf]; rfl
        rw [heq]; exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hbeq : decide (4 ≤ f.holeStep) = decide (5 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalAnyOfStep_same_lift reg n1 ctx o2 v hreg hwf hns hxy hx)
        (fun hm xs hv hsh => by
          subst hv; unfold evalAnyOfStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.anyOf with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some subs =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨ok, an, er⟩, hfl, rfl⟩
              have hss : listNSU subs = true := by have h := hns hm; rw [ho, optListNSU.eq_def] at h; exact h
              dsimp only; split
              · exact itemsPrefixOrEqv_append hsh (list_comb_annots_shape reg (hreg hm) n1 ctx "anyOf" xs (fun s => s.2.1)
                  (fun (ok, an, er) r => if r.valid then (true, an ++ r.annotations, er) else (ok, an, er ++ r.errors))
                  (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  subs 0 (false, [], []) (ok, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl)
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 5: oneOf
private theorem evalObjBody_frame_step5 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (5 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalOneOfStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalOneOfStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (6 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 5 a1 a2 at ha
    change evalOneOfStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalOneOfStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 6 b1 b2
    have hf_parts := objNoSpoofedUnknown_of_frame hfnsu
    cases hf : f with
    | oneOf base pre post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have ho1 : o1.oneOf = some (pre ++ s1 :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.oneOf = some (pre ++ s2 :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalOneOfStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨⟨cnt1, an1, er1⟩, hfl1, rfl⟩
        have hns : exactMode = false → listNSU pre = true ∧ listNSU post = true := by
          intro hm; have hp := hf_parts hm; rw [hf, objNoSpoofedUnknown_unfold] at hp
          simp only [ObjFrame.plug, optListNSU, listNSU_append, listNSU, schemaNoSpoofedUnknown,
            Bool.and_eq_true] at hp
          exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2⟩
        rcases list_hole_lift (σ := Nat × List Annotation × List ValidationError) (α := Nat)
          reg n1 ctx "oneOf" v pre post hreg (fun hm => (hns hm).1) (fun hm => (hns hm).2)
          (hsub v hwf) (fun s => s.1) (fun s => s.2.1)
          (fun (cnt, an, er) r => if r.valid then (cnt + 1, an ++ r.annotations, er) else (cnt, an, er ++ r.errors))
          (fun ⟨cntA, anA, _⟩ ⟨cntB, anB, _⟩ r hcnt han hrsh => by
            dsimp only at hcnt han ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨hcnt, han⟩
            · exact ⟨by omega, localAnnotsRel_append_right han (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hrsh hm xs hv⟩)⟩)
          (fun ⟨cntA, anA, _⟩ r1 r2 hr hanSh => by
            dsimp only at hanSh ⊢; rw [hr.1]
            cases hrv : r2.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨trivial, localAnnotsRel_refl _ _ _ _⟩
            · exact ⟨trivial, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv)) (fun hm xs hv =>
                ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hanSh hm xs hv⟩)⟩)
          (fun ⟨_, anA, _⟩ r xs hs hr => by
            dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
          (fun xs => itemsPrefixOrEqv_nil _ xs) hfl1 with ⟨n2, ⟨cnt2, an2, er2⟩, hfl2, hcntE, hanE⟩
        refine ⟨n2, _, by rw [hfl2]; rfl, accInv_of_local ?_⟩
        dsimp only at hcntE hanE; subst hcntE
        by_cases hc1 : (cnt1 == 1) = true
        · simp only [hc1, ↓reduceIte]
          exact ⟨rfl, localAnnotsRel_append_left hanE (fun hm xs hv =>
            ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hshA hm xs hv⟩)⟩
        · simp only [hc1]; exact ⟨rfl, localAnnotsRel_refl _ _ _ _⟩
    | allOf _ _ _ | anyOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hone : o1.oneOf = o2.oneOf := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalOneOfStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalOneOfStep at h1 ⊢; rw [hone] at h1; exact h1
      have hns : exactMode = false → optListNSU o2.oneOf = true := by
        intro hm; have hp := hf_parts hm; rw [objNoSpoofedUnknown_unfold] at hp
        simp only [Bool.and_eq_true] at hp
        have heq : o2.oneOf = (f.plug (.bool true)).oneOf := by dsimp only [o2]; rw [hf]; rfl
        rw [heq]; exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hbeq : decide (5 ≤ f.holeStep) = decide (6 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalOneOfStep_same_lift reg n1 ctx o2 v hreg hwf hns hxy hx)
        (fun hm xs hv hsh => by
          subst hv; unfold evalOneOfStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.oneOf with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some subs =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨cnt, an, er⟩, hfl, rfl⟩
              have hss : listNSU subs = true := by have h := hns hm; rw [ho, optListNSU.eq_def] at h; exact h
              dsimp only; split
              · exact itemsPrefixOrEqv_append hsh (list_comb_annots_shape reg (hreg hm) n1 ctx "oneOf" xs (fun s => s.2.1)
                  (fun (cnt, an, er) r => if r.valid then (cnt + 1, an ++ r.annotations, er) else (cnt, an, er ++ r.errors))
                  (fun ⟨_, _, _⟩ r hs hr => by dsimp only at hs ⊢; cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]; exact hs; exact itemsPrefixOrEqv_append hs hr)
                  subs 0 (0, [], []) (cnt, an, er) hss (itemsPrefixOrEqv_nil _ _) hfl)
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 6: not
private theorem evalObjBody_frame_step6 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (6 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalNotStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalNotStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (7 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 6 a1 a2 at ha
    change evalNotStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalNotStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 7 b1 b2
    cases hf : f with
    | «not» base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.«not» = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.«not» = some s2 := by dsimp only [o2]; rw [hf]; rfl
      unfold evalNotStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]; dsimp only at h1 ⊢
        rcases stepResult_map_ok_fa h1 with ⟨r1, hr1, rfl⟩
        rcases hsub_same_fa reg n1 ctx hsub ["not"] v r1 hwf hr1 with ⟨n2, r2, hr2, hr⟩
        refine ⟨n2, _, by rw [hr2]; rfl, accInv_of_local ?_⟩
        rw [hr.1]; cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true]
        · exact ha.1
        · exact objAccLocalRel_addError _ _ ha.1
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hnot : o1.«not» = o2.«not» := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalNotStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalNotStep at h1 ⊢; rw [hnot] at h1; exact h1
      have hbeq : decide (6 ≤ f.holeStep) = decide (7 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalNotStep_same_lift reg n1 ctx o2 v hxy hx)
        (fun _ _ _ hsh => by
          unfold evalNotStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.«not» with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some _ => rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨r, _, rfl⟩; split <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 7: if / then / else
private theorem evalObjBody_frame_step7 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (7 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalIfThenElseStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalIfThenElseStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (8 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 7 a1 a2 at ha
    change evalIfThenElseStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalIfThenElseStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 8 b1 b2
    have hf_parts := objNoSpoofedUnknown_of_frame hfnsu
    cases hf : f with
    | «if» base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have ho1 : o1.«if» = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.«if» = some s2 := by dsimp only [o2]; rw [hf]; rfl
      have hthEq : o1.«then» = o2.«then» := by dsimp only [o1, o2]; rw [hf]; rfl
      have helEq : o1.«else» = o2.«else» := by dsimp only [o1, o2]; rw [hf]; rfl
      unfold evalIfThenElseStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]; dsimp only at h1 ⊢
        rcases stepResult_bind_ok_fa h1 with ⟨if1, hif1, hbr1⟩
        rcases hsub_same_fa reg n1 ctx hsub ["if"] v if1 hwf hif1 with ⟨nIf, if2, hif2, hifRel⟩
        rw [hifRel.1] at hbr1
        cases hrv : if2.valid with
        | true =>
          simp only [hrv, ↓reduceIte] at hbr1
          have ha' : ObjAccLocalRel exactMode ctx.instanceLocation v
              (a1.addAnnots if1.annotations) (a1.addAnnots if2.annotations) :=
            ⟨rfl, localAnnotsRel_append_left (hifRel.2 (hifRel.1.trans hrv)) (fun hm xs hv =>
              ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hshA hm xs hv⟩)⟩
          rw [hthEq] at hbr1
          cases ht : o2.«then» with
          | none =>
            rw [ht] at hbr1; cases hbr1
            refine ⟨nIf, a1.addAnnots if2.annotations, ?_, accInv_of_local ha'⟩
            rw [hif2]; simp [StepResult.bind, hrv]
          | some thenS =>
            rw [ht] at hbr1; dsimp only at hbr1
            rcases stepResult_map_ok_fa hbr1 with ⟨r, hr, rfl⟩
            have hif2' := evalFuel_mono_ok reg (Nat.le_max_left nIf n1) _ s2 v hif2
            have hr' := evalFuel_mono_ok reg (Nat.le_max_right nIf n1) _ thenS v hr
            refine ⟨max nIf n1, (a1.addAnnots if2.annotations).mergeOutcome r, ?_, accInv_of_local ?_⟩
            · rw [hif2']; simp [StepResult.bind, hrv, hr', StepResult.map]
            · unfold ObjAcc.mergeOutcome; cases r.valid with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, ha'.2⟩
              | true =>
                simp only [↓reduceIte]
                refine objAccLocalRel_addAnnots_same ha' fun hm xs hv => ?_
                subst hv
                have htn : schemaNoSpoofedUnknown thenS = true := by
                  have hp := hf_parts hm; rw [hf, objNoSpoofedUnknown_unfold] at hp
                  simp only [ObjFrame.plug, Bool.and_eq_true] at hp
                  have h := hp.1.1.1.1.1.1.1.1.1.1.1.2
                  have hteq : base.«then» = some thenS := by simpa [o2, hf, ObjFrame.plug] using ht
                  rw [hteq, optNSU.eq_def] at h; exact h
                have hsh := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg ["then"] thenS) thenS xs r htn hr
                rw [enterSubschema_instanceLocation] at hsh
                exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), hsh⟩
        | false =>
          simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hbr1
          rw [helEq] at hbr1
          cases he : o2.«else» with
          | none =>
            rw [he] at hbr1; cases hbr1
            refine ⟨nIf, a1, ?_, accInv_to_false ha⟩
            rw [hif2]; simp [StepResult.bind, hrv]
          | some elseS =>
            rw [he] at hbr1; dsimp only at hbr1
            rcases stepResult_map_ok_fa hbr1 with ⟨r, hr, rfl⟩
            have hif2' := evalFuel_mono_ok reg (Nat.le_max_left nIf n1) _ s2 v hif2
            have hr' := evalFuel_mono_ok reg (Nat.le_max_right nIf n1) _ elseS v hr
            refine ⟨max nIf n1, a1.mergeOutcome r, ?_, accInv_of_local ⟨rfl, localAnnotsRel_refl _ _ _ _⟩⟩
            rw [hif2']; simp [StepResult.bind, hrv, hr', StepResult.map]
    | «then» base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have hifEq : o1.«if» = o2.«if» := by dsimp only [o1, o2]; rw [hf]; rfl
      have ho1 : o1.«then» = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.«then» = some s2 := by dsimp only [o2]; rw [hf]; rfl
      have helEq : o1.«else» = o2.«else» := by dsimp only [o1, o2]; rw [hf]; rfl
      unfold evalIfThenElseStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [hifEq] at h1
        cases hi : o2.«if» with
        | none => rw [hi] at h1; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
        | some ifS =>
          rw [hi] at h1; dsimp only at h1 ⊢
          rcases stepResult_bind_ok_fa h1 with ⟨ifR, hifR, hbr1⟩
          cases hrv : ifR.valid with
          | true =>
            simp only [hrv, ↓reduceIte] at hbr1
            rw [ho1] at hbr1; dsimp only at hbr1
            rcases stepResult_map_ok_fa hbr1 with ⟨r1, hr1, rfl⟩
            rcases hsub_same_fa reg n1 ctx hsub ["then"] v r1 hwf hr1 with ⟨nTh, r2, hr2, hr⟩
            have hifR' := evalFuel_mono_ok reg (Nat.le_max_left n1 nTh) _ ifS v hifR
            have hr2' := evalFuel_mono_ok reg (Nat.le_max_right n1 nTh) _ s2 v hr2
            refine ⟨max n1 nTh, (a1.addAnnots ifR.annotations).mergeOutcome r2, ?_, accInv_of_local ?_⟩
            · rw [hifR']; simp [StepResult.bind, hrv, ho2, hr2', StepResult.map]
            · unfold ObjAcc.mergeOutcome; rw [hr.1]
              cases hrv2 : r2.valid with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, localAnnotsRel_refl _ _ _ _⟩
              | true =>
                simp only [↓reduceIte]
                refine ⟨rfl, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv2)) fun hm xs hv => ?_⟩
                subst hv
                have hifN : schemaNoSpoofedUnknown ifS = true := by
                  have hp := hf_parts hm; rw [hf, objNoSpoofedUnknown_unfold] at hp
                  simp only [ObjFrame.plug, Bool.and_eq_true] at hp
                  have h := hp.1.1.1.1.1.1.1.1.1.1.1.1.2
                  have hieq : base.«if» = some ifS := by simpa [o2, hf, ObjFrame.plug] using hi
                  rw [hieq, optNSU.eq_def] at h; exact h
                have hshIf := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg ["if"] ifS) ifS xs ifR hifN hifR
                rw [enterSubschema_instanceLocation] at hshIf
                exact ⟨Value.wellFormed_arr_iff.mp (hwf hm), itemsPrefixOrEqv_append (hshA hm xs rfl) hshIf⟩
          | false =>
            simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hbr1
            rw [helEq] at hbr1
            refine ⟨n1, b1, ?_, accInv_of_local ⟨rfl, localAnnotsRel_refl _ _ _ _⟩⟩
            rw [hifR]; simp only [StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hbr1
    | «else» base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, hshA⟩
      have hifEq : o1.«if» = o2.«if» := by dsimp only [o1, o2]; rw [hf]; rfl
      have hthEq : o1.«then» = o2.«then» := by dsimp only [o1, o2]; rw [hf]; rfl
      have ho1 : o1.«else» = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.«else» = some s2 := by dsimp only [o2]; rw [hf]; rfl
      unfold evalIfThenElseStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [hifEq] at h1
        cases hi : o2.«if» with
        | none => rw [hi] at h1; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
        | some ifS =>
          rw [hi] at h1; dsimp only at h1 ⊢
          rcases stepResult_bind_ok_fa h1 with ⟨ifR, hifR, hbr1⟩
          cases hrv : ifR.valid with
          | true =>
            simp only [hrv, ↓reduceIte] at hbr1
            rw [hthEq] at hbr1
            refine ⟨n1, b1, ?_, accInv_of_local ⟨rfl, localAnnotsRel_refl _ _ _ _⟩⟩
            rw [hifR]; simp only [StepResult.bind, hrv, ↓reduceIte]; exact hbr1
          | false =>
            simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hbr1
            rw [ho1] at hbr1; dsimp only at hbr1
            rcases stepResult_map_ok_fa hbr1 with ⟨r1, hr1, rfl⟩
            rcases hsub_same_fa reg n1 ctx hsub ["else"] v r1 hwf hr1 with ⟨nEl, r2, hr2, hr⟩
            have hifR' := evalFuel_mono_ok reg (Nat.le_max_left n1 nEl) _ ifS v hifR
            have hr2' := evalFuel_mono_ok reg (Nat.le_max_right n1 nEl) _ s2 v hr2
            refine ⟨max n1 nEl, a1.mergeOutcome r2, ?_, accInv_of_local ?_⟩
            · rw [hifR']; simp [StepResult.bind, hrv, ho2, hr2', StepResult.map]
            · unfold ObjAcc.mergeOutcome; rw [hr.1]
              cases hrv2 : r2.valid with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, localAnnotsRel_refl _ _ _ _⟩
              | true =>
                simp only [↓reduceIte]
                exact ⟨rfl, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv2)) (fun hm xs hv =>
                  ⟨(by subst hv; exact Value.wellFormed_arr_iff.mp (hwf hm)), hshA hm xs hv⟩)⟩
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hifEq : o1.«if» = o2.«if» := by dsimp only [o1, o2]; rw [hf]; rfl
      have hthEq : o1.«then» = o2.«then» := by dsimp only [o1, o2]; rw [hf]; rfl
      have helEq : o1.«else» = o2.«else» := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalIfThenElseStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalIfThenElseStep at h1 ⊢; rw [hifEq, hthEq, helEq] at h1; exact h1
      have hns : exactMode = false → optNSU o2.«if» = true ∧ optNSU o2.«then» = true ∧ optNSU o2.«else» = true := by
        intro hm; have hp := hf_parts hm; rw [objNoSpoofedUnknown_unfold] at hp
        simp only [Bool.and_eq_true] at hp
        have e1 : o2.«if» = (f.plug (.bool true)).«if» := by dsimp only [o2]; rw [hf]; rfl
        have e2 : o2.«then» = (f.plug (.bool true)).«then» := by dsimp only [o2]; rw [hf]; rfl
        have e3 : o2.«else» = (f.plug (.bool true)).«else» := by dsimp only [o2]; rw [hf]; rfl
        rw [e1, e2, e3]
        exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.2⟩
      have hbeq : decide (7 ≤ f.holeStep) = decide (8 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalIfThenElseStep_same_lift reg n1 ctx o2 v hreg hwf
          (fun hm => (hns hm).1) (fun hm => (hns hm).2.1) (fun hm => (hns hm).2.2) hxy hx)
        (fun hm xs hv hsh => by
          subst hv; unfold evalIfThenElseStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases hi : o2.«if» with
            | none => rw [hi] at h1'; cases h1'; exact hsh
            | some ifS =>
              rw [hi] at h1'; rcases stepResult_bind_ok_fa h1' with ⟨ifR, hifR, hbr⟩
              split at hbr
              · have hifN : schemaNoSpoofedUnknown ifS = true := by have h := (hns hm).1; rw [hi, optNSU.eq_def] at h; exact h
                have hshIf := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg ["if"] ifS) ifS xs ifR hifN hifR
                rw [enterSubschema_instanceLocation] at hshIf
                have hsh' := itemsPrefixOrEqv_append hsh hshIf
                cases ht : o2.«then» with
                | none => rw [ht] at hbr; cases hbr; exact hsh'
                | some thenS =>
                  rw [ht] at hbr; rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · have htn : schemaNoSpoofedUnknown thenS = true := by have h := (hns hm).2.1; rw [ht, optNSU.eq_def] at h; exact h
                    have hshT := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg ["then"] thenS) thenS xs r htn hr
                    rw [enterSubschema_instanceLocation] at hshT
                    exact itemsPrefixOrEqv_append hsh' hshT
                  · exact hsh'
              · cases he : o2.«else» with
                | none => rw [he] at hbr; cases hbr; exact hsh
                | some elseS =>
                  rw [he] at hbr; rcases stepResult_map_ok_fa hbr with ⟨r, hr, rfl⟩
                  unfold ObjAcc.mergeOutcome; split
                  · have hel : schemaNoSpoofedUnknown elseS = true := by have h := (hns hm).2.2; rw [he, optNSU.eq_def] at h; exact h
                    have hshE := evalFuel_std_items_shape reg (hreg hm) n1 (ctx.enterSubschema reg ["else"] elseS) elseS xs r hel hr
                    rw [enterSubschema_instanceLocation] at hshE
                    exact itemsPrefixOrEqv_append hsh hshE
                  · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 8: dependentSchemas
private theorem evalObjBody_frame_step8 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (8 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalDependentSchemasStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalDependentSchemasStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (9 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 8 a1 a2 at ha
    change evalDependentSchemasStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalDependentSchemasStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 9 b1 b2
    cases hf : f with
    | dependentSchemas base pre key post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.dependentSchemas = some (pre ++ (key, s1) :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.dependentSchemas = some (pre ++ (key, s2) :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalDependentSchemasStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, an1, er1⟩, hfl1, rfl⟩
          rw [foldStep_append_fa] at hfl1
          rcases stepResult_bind_ok_fa hfl1 with ⟨⟨okP, anP, erP⟩, hpre1, htail1⟩
          simp only [foldStep] at htail1
          rcases stepResult_bind_ok_fa htail1 with ⟨mid1, hhole1, hpost1⟩
          have hmid : ∃ nH mid2,
              (if (Value.lookupField fs key).isSome then
                (evalFuel reg nH (ctx.enterSubschema reg ["dependentSchemas", key] s2) s2 (.obj fs)).map fun res =>
                  if res.valid then (okP, anP ++ res.annotations, erP) else (false, anP, erP ++ res.errors)
               else .ok (okP, anP, erP)) = .ok mid2 ∧
              mid1.1 = mid2.1 ∧
              LocalAnnotsRel exactMode ctx.instanceLocation (.obj fs) mid1.2.1 mid2.2.1 := by
            by_cases hlu : (Value.lookupField fs key).isSome = true
            · simp only [hlu, ↓reduceIte] at hhole1 ⊢
              rcases stepResult_map_ok_fa hhole1 with ⟨r1, hr1, rfl⟩
              rcases hsub_same_fa reg n1 ctx hsub ["dependentSchemas", key] (.obj fs) r1 (by rw [← hv]; exact hwf) hr1 with
                ⟨nH, r2, hr2, hr⟩
              refine ⟨nH, _, by rw [hr2]; rfl, ?_⟩
              rw [hr.1]; cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true]
              · exact ⟨trivial, localAnnotsRel_refl _ _ _ _⟩
              · exact ⟨trivial, localAnnotsRel_append_left (hr.2 (hr.1.trans hrv)) (fun _ _ h => by cases h)⟩
            · simp only [hlu, Bool.false_eq_true, ↓reduceIte] at hhole1 ⊢
              cases hhole1; exact ⟨0, _, rfl, rfl, localAnnotsRel_refl _ _ _ _⟩
          rcases hmid with ⟨nH, mid2, hhole2, hmOk, hmAn⟩
          have hpostL : ∀ (ps : List (String × Schema)) (sA sB sA' : Bool × List Annotation × List ValidationError),
              sA.1 = sB.1 → LocalAnnotsRel exactMode ctx.instanceLocation (.obj fs) sA.2.1 sB.2.1 →
              foldStep (fun (ok, an, er) (prop, sub) =>
                if (Value.lookupField fs prop).isSome then
                  (evalFuel reg n1 (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                    if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                else .ok (ok, an, er)) sA ps = .ok sA' →
              ∃ sB', foldStep (fun (ok, an, er) (prop, sub) =>
                if (Value.lookupField fs prop).isSome then
                  (evalFuel reg n1 (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                    if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
                else .ok (ok, an, er)) sB ps = .ok sB' ∧
                sA'.1 = sB'.1 ∧ LocalAnnotsRel exactMode ctx.instanceLocation (.obj fs) sA'.2.1 sB'.2.1 := by
            intro ps; induction ps with
            | nil => intro sA sB sA' h1' h2' hf'; cases hf'; exact ⟨sB, rfl, h1', h2'⟩
            | cons p rest ihr =>
              rcases p with ⟨prop, sub⟩
              intro ⟨okA, anA, erA⟩ ⟨okB, anB, erB⟩ sA' h1' h2' hf'
              simp only [foldStep] at hf' ⊢
              by_cases hlu : (Value.lookupField fs prop).isSome = true
              · simp only [hlu, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1, hm1, hr1⟩
                rcases stepResult_map_ok_fa hm1 with ⟨r, hr, rfl⟩
                rw [hr]; simp only [StepResult.map, StepResult.bind]
                cases hrv : r.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hr1 ⊢
                · exact ihr (false, anA, erA ++ r.errors) (false, anB, erB ++ r.errors) sA' rfl h2' hr1
                · exact ihr (okA, anA ++ r.annotations, erA) (okB, anB ++ r.annotations, erB) sA' h1'
                    (localAnnotsRel_append_right h2' (fun _ _ h => by cases h)) hr1
              · simp only [hlu, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr _ _ sA' h1' h2' hf'
          rcases hpostL post mid1 mid2 (ok1, an1, er1) hmOk hmAn hpost1 with ⟨⟨ok2, an2, er2⟩, hpost2, hokE, hanE⟩
          have hpre2 := stepMonoFA_foldStep
            (f := fun n (ok, an, er) (prop, sub) =>
              if (Value.lookupField fs prop).isSome then
                (evalFuel reg n (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                  if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
              else .ok (ok, an, er))
            (fun ⟨_, _, _⟩ ⟨prop, sub⟩ => by
              by_cases hlu : (Value.lookupField fs prop).isSome = true
              · simp only [hlu, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _)
              · simp only [hlu, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_const _)
            pre (true, [], []) (Nat.le_max_left n1 nH) hpre1
          have hhole2' : (if (Value.lookupField fs key).isSome then
              (evalFuel reg (max n1 nH) (ctx.enterSubschema reg ["dependentSchemas", key] s2) s2 (.obj fs)).map fun res =>
                if res.valid then (okP, anP ++ res.annotations, erP) else (false, anP, erP ++ res.errors)
             else .ok (okP, anP, erP)) = .ok mid2 := by
            by_cases hlu : (Value.lookupField fs key).isSome = true
            · simp only [hlu, ↓reduceIte] at hhole2 ⊢
              exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) (Nat.le_max_right n1 nH) hhole2
            · simp only [hlu, Bool.false_eq_true, ↓reduceIte] at hhole2 ⊢; exact hhole2
          have hpost2' := stepMonoFA_foldStep
            (f := fun n (ok, an, er) (prop, sub) =>
              if (Value.lookupField fs prop).isSome then
                (evalFuel reg n (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                  if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
              else .ok (ok, an, er))
            (fun ⟨_, _, _⟩ ⟨prop, sub⟩ => by
              by_cases hlu : (Value.lookupField fs prop).isSome = true
              · simp only [hlu, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _)
              · simp only [hlu, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_const _)
            post mid2 (Nat.le_max_left n1 nH) hpost2
          have hfl2 : foldStep (fun (ok, an, er) (prop, sub) =>
              if (Value.lookupField fs prop).isSome then
                (evalFuel reg (max n1 nH) (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
                  if res.valid then (ok, an ++ res.annotations, er) else (false, an, er ++ res.errors)
              else StepResult.ok (ok, an, er)) (true, [], []) (pre ++ (key, s2) :: post) = .ok (ok2, an2, er2) := by
            rw [foldStep_append_fa]; (try dsimp only at hpre2); erw [hpre2]
            simp only [StepResult.bind, foldStep, hhole2']
            (try dsimp only at hpost2'); exact hpost2'
          refine ⟨max n1 nH, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE hanE; subst hokE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            refine ⟨ha.1.1, fun k hk => ?_⟩
            simp only [↓reduceIte, ObjAcc.addAnnots, Annotation.isPropEvaluatedAt_append]
            have hha : Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k =
                       Annotation.isPropEvaluatedAt a2.annots ctx.instanceLocation k := by
              have h := ha.1.2; rw [hv] at h; exact h k hk
            rw [hha, hanE k hk]
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hdep : o1.dependentSchemas = o2.dependentSchemas := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalDependentSchemasStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalDependentSchemasStep at h1 ⊢; rw [hdep] at h1; exact h1
      have hbeq : decide (8 ≤ f.holeStep) = decide (9 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalDependentSchemasStep_same_lift reg n1 ctx o2 v hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalDependentSchemasStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.dependentSchemas <;> simp only [ho] at h1' <;> cases h1' <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 9: prefixItems
private theorem evalObjBody_frame_step9 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (9 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPrefixItemsStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalPrefixItemsStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (10 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 9 a1 a2 at ha
    change evalPrefixItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalPrefixItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 10 b1 b2
    cases hf : f with
    | prefixItems base pre post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.prefixItems = some (pre ++ s1 :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.prefixItems = some (pre ++ s2 :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalPrefixItemsStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | arr xs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, m1, an1, er1⟩, hfl1, rfl⟩
          rw [foldStepIdx_append_fa] at hfl1
          rcases stepResult_bind_ok_fa hfl1 with ⟨⟨okP, mP, anP, erP⟩, hpre1, htail1⟩
          simp only [foldStepIdx] at htail1
          rcases stepResult_bind_ok_fa htail1 with ⟨mid1, hhole1, hpost1⟩
          have hpre_ne : ∀ a ∈ anP, a.instanceLocation ≠ ctx.instanceLocation :=
            foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
              (fun ⟨_, _, an0, _⟩ i sub _ hst h1' => by
                cases hxi : xs[i]? with
                | none => rw [hxi] at h1'; cases h1'; exact hst
                | some item =>
                  rw [hxi] at h1'; rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩; dsimp only; split
                  · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                    · exact hst a h0
                    · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub item r hr a hr')
                  · exact hst)
              pre 0 (true, none, [], []) (okP, mP, anP, erP) (fun _ h => by cases h) hpre1
          have hmid : ∃ nH mid2,
              (match xs[0 + pre.length]? with
               | none => StepResult.ok (okP, mP, anP, erP)
               | some item =>
                 let subCtx := (ctx.enterSubschema reg ["prefixItems", toString (0 + pre.length)] s2).withInstanceLoc
                   (ctx.instanceLocation.pushIndex (0 + pre.length))
                 (evalFuel reg nH subCtx s2 item).map fun res =>
                   if res.valid then (okP, some (0 + pre.length), anP ++ res.annotations, erP)
                   else (false, some (0 + pre.length), anP, erP ++ res.errors)) = StepResult.ok mid2 ∧
              mid1.1 = mid2.1 ∧ mid1.2.1 = mid2.2.1 ∧
              (∀ a ∈ mid1.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
              (∀ a ∈ mid2.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            cases hxi : xs[0 + pre.length]? with
            | none => rw [hxi] at hhole1; cases hhole1; exact ⟨0, _, rfl, rfl, rfl, hpre_ne, hpre_ne⟩
            | some item =>
              rw [hxi] at hhole1; dsimp only at hhole1 ⊢
              rcases stepResult_map_ok_fa hhole1 with ⟨r1, hr1, rfl⟩
              have hwf_it : exactMode = false → item.WellFormed := fun hm =>
                Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm) item (List.mem_of_getElem? hxi)
              rcases hsub_at_fa reg n1 ctx hsub ["prefixItems", toString (0 + pre.length)]
                (ctx.instanceLocation.pushIndex (0 + pre.length)) item r1 hwf_it hr1 with ⟨nH, r2, hr2, hr⟩
              refine ⟨nH, _, by rw [hr2]; rfl, ?_⟩
              rw [hr.1]; cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true]
              · exact ⟨trivial, trivial, hpre_ne, hpre_ne⟩
              · refine ⟨trivial, trivial, fun a hm => ?_, fun a hm => ?_⟩
                · rcases List.mem_append.mp hm with h0 | hr'
                  · exact hpre_ne a h0
                  · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 item r1 hr1 a hr')
                · rcases List.mem_append.mp hm with h0 | hr'
                  · exact hpre_ne a h0
                  · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg nH _ s2 item r2 hr2 a hr')
          rcases hmid with ⟨nH, mid2, hhole2, hm1, hm2, hne1, hne2⟩
          have hpostL : ∀ (ps : List Schema) (idx : Nat) (sA sB sA' : Bool × Option Nat × List Annotation × List ValidationError),
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                match xs[i]? with
                | none => .ok (ok, mIdx, an, er)
                | some item =>
                  let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n1 subCtx sub item).map fun res =>
                    if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                idx sA ps = .ok sA' →
              ∃ sB', foldStepIdx (fun (ok, mIdx, an, er) i sub =>
                match xs[i]? with
                | none => .ok (ok, mIdx, an, er)
                | some item =>
                  let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n1 subCtx sub item).map fun res =>
                    if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
                idx sB ps = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ps; induction ps with
            | nil => intro _ sA sB sA' h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨sB, rfl, h1', h2', hn1, hn2⟩
            | cons sub rest ihr =>
              intro idx ⟨okA, mA, anA, erA⟩ ⟨okB, mB, anB, erB⟩ sA' h1' h2' hn1 hn2 hf'
              simp only [foldStepIdx] at hf' ⊢
              cases hxi : xs[idx]? with
              | none => simp only [hxi, StepResult.bind] at hf' ⊢; exact ihr (idx + 1) _ _ sA' h1' h2' hn1 hn2 hf'
              | some item =>
                simp only [hxi] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hr1'⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r, hr, rfl⟩
                rw [hr]; simp only [StepResult.map, StepResult.bind]
                cases hrv : r.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hr1' ⊢
                · exact ihr (idx + 1) (false, some idx, anA, erA ++ r.errors) (false, some idx, anB, erB ++ r.errors) sA' rfl rfl hn1 hn2 hr1'
                · have hrne : ∀ a ∈ r.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                    fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub item r hr a ha')
                  exact ihr (idx + 1) (okA, some idx, anA ++ r.annotations, erA) (okB, some idx, anB ++ r.annotations, erB) sA' h1' rfl
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hrne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hrne a h) hr1'
          rcases hpostL post (0 + pre.length + 1) mid1 mid2 (ok1, m1, an1, er1) hm1 hm2 hne1 hne2 hpost1 with
            ⟨⟨ok2, m2, an2, er2⟩, hpost2, hokE, hmE, hanNe1, hanNe2⟩
          have hpre2 := stepMonoFA_foldStepIdx
            (f := fun n (ok, mIdx, an, er) i sub =>
              match xs[i]? with
              | none => .ok (ok, mIdx, an, er)
              | some item =>
                (evalFuel reg n ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub item).map fun res =>
                  if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
            (fun ⟨_, _, _, _⟩ i sub => by cases xs[i]?; exact stepMonoFA_const _; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
            pre 0 (true, none, [], []) (Nat.le_max_left n1 nH) hpre1
          have hhole2' : (match xs[0 + pre.length]? with
              | none => StepResult.ok (okP, mP, anP, erP)
              | some item =>
                let subCtx := (ctx.enterSubschema reg ["prefixItems", toString (0 + pre.length)] s2).withInstanceLoc
                  (ctx.instanceLocation.pushIndex (0 + pre.length))
                (evalFuel reg (max n1 nH) subCtx s2 item).map fun res =>
                  if res.valid then (okP, some (0 + pre.length), anP ++ res.annotations, erP)
                  else (false, some (0 + pre.length), anP, erP ++ res.errors)) = StepResult.ok mid2 := by
            cases hxi : xs[0 + pre.length]? with
            | none => rw [hxi] at hhole2; exact hhole2
            | some item => rw [hxi] at hhole2; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) (Nat.le_max_right n1 nH) hhole2
          have hpost2' := stepMonoFA_foldStepIdx
            (f := fun n (ok, mIdx, an, er) i sub =>
              match xs[i]? with
              | none => .ok (ok, mIdx, an, er)
              | some item =>
                (evalFuel reg n ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub item).map fun res =>
                  if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
            (fun ⟨_, _, _, _⟩ i sub => by cases xs[i]?; exact stepMonoFA_const _; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
            post (0 + pre.length + 1) mid2 (Nat.le_max_left n1 nH) hpost2
          have hfl2 : foldStepIdx (fun (ok, mIdx, an, er) i sub =>
              match xs[i]? with
              | none => StepResult.ok (ok, mIdx, an, er)
              | some item =>
                let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                (evalFuel reg (max n1 nH) subCtx sub item).map fun res =>
                  if res.valid then (ok, some i, an ++ res.annotations, er) else (false, some i, an, er ++ res.errors))
              0 (true, none, [], []) (pre ++ s2 :: post) = .ok (ok2, m2, an2, er2) := by
            rw [foldStepIdx_append_fa]; (try dsimp only at hpre2); erw [hpre2]
            simp only [StepResult.bind, foldStepIdx, hhole2']
            (try dsimp only at hpost2'); exact hpost2'
          refine ⟨max n1 nH, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE hmE; subst hokE; subst hmE
          have hlen : (pre ++ s1 :: post).length = (pre ++ s2 :: post).length := by simp
          rw [hlen]
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            have ha1 := objAccLocalRel_addAnnots_ne (hv ▸ ha.1) hanNe1 hanNe2
            cases m1 with
            | none => exact ha1
            | some maxIdx =>
              refine objAccLocalRel_addAnnots_same ha1 fun hm ys hy => ?_
              injection hy with hxy; subst hxy
              have hpre := itemsPrefixOrEqv_prefixItems ctx.instanceLocation ctx.schemaLocation maxIdx
                (decide ((pre ++ s2 :: post).length ≥ xs.length)) xs
              by_cases hge : (pre ++ s2 :: post).length ≥ xs.length
              · simp only [hge, decide_true, ↓reduceIte] at hpre ⊢
                exact ⟨Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm), hpre⟩
              · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
                exact ⟨Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm), hpre⟩
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hpre : o1.prefixItems = o2.prefixItems := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalPrefixItemsStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalPrefixItemsStep at h1 ⊢; rw [hpre] at h1; exact h1
      have hbeq : decide (9 ≤ f.holeStep) = decide (10 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalPrefixItemsStep_same_lift reg n1 ctx o2 v hwf hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalPrefixItemsStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.prefixItems with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some ps =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨ok, mIdx, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                itemsPrefixOrEqv_of_ne (foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
                  (fun ⟨_, _, an0, _⟩ i sub _ hst h1'' => by
                    cases hxi : xs[i]? with
                    | none => rw [hxi] at h1''; cases h1''; exact hst
                    | some item =>
                      rw [hxi] at h1''; rcases stepResult_map_ok_fa h1'' with ⟨r, hr, rfl⟩; split
                      · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                        · exact hst a h0
                        · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub item r hr a hr')
                      · exact hst)
                  ps 0 (true, none, [], []) (ok, mIdx, an, er) (fun _ h => by cases h) hfl)
              dsimp only; split
              · cases mIdx with
                | none => exact itemsPrefixOrEqv_append hsh han
                | some maxIdx =>
                  have hp := itemsPrefixOrEqv_prefixItems ctx.instanceLocation ctx.schemaLocation maxIdx
                    (decide (ps.length ≥ xs.length)) xs
                  by_cases hge : ps.length ≥ xs.length
                  · simp only [hge, decide_true, ↓reduceIte] at hp ⊢
                    exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append hsh han) hp
                  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                    exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append hsh han) hp
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

private theorem evalItemsStep_plug_eq (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (f : ObjFrame) (s1 s2 : Schema) (v : Value) (a : ObjAcc)
    (hit : (f.plug s1).items = (f.plug s2).items) :
    evalItemsStep reg (evalFuel reg n) ctx (f.plug s1) v a =
    evalItemsStep reg (evalFuel reg n) ctx (f.plug s2) v a := by
  unfold evalItemsStep
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte]
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte, hit]
    cases (f.plug s2).items <;> cases v <;> try rfl
    dsimp only
    have hlen : (match (f.plug s1).prefixItems with | some ps => ps.length | none => 0) =
                (match (f.plug s2).prefixItems with | some ps => ps.length | none => 0) :=
      objFrame_plug_prefixItems_len f s1 s2
    cases h1 : (f.plug s1).prefixItems with
    | none =>
      cases h2 : (f.plug s2).prefixItems with
      | none => rfl
      | some ps2 =>
        exfalso; cases f <;> simp only [ObjFrame.plug] at h1 h2 <;> first | cases h1 | simp [h1] at h2
    | some ps1 =>
      cases h2 : (f.plug s2).prefixItems with
      | none =>
        exfalso; cases f <;> simp only [ObjFrame.plug] at h1 h2 <;> first | cases h2 | simp [h1] at h2
      | some ps2 =>
        simp only [h1, h2] at hlen ⊢; simp only [hlen]

-- Step 10: items
private theorem evalObjBody_frame_step10 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (10 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalItemsStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalItemsStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (11 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 10 a1 a2 at ha
    change evalItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 11 b1 b2
    cases hf : f with
    | items base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.items = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.items = some s2 := by dsimp only [o2]; rw [hf]; rfl
      have hpi : o1.prefixItems = o2.prefixItems := by dsimp only [o1, o2]; rw [hf]; rfl
      unfold evalItemsStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | arr xs =>
          simp only [hv] at h1 ⊢
          simp only [hpi] at h1
          let startIdx := match o2.prefixItems with | some ps => ps.length | none => 0
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, app1, an1, er1⟩, hfl1, rfl⟩
          have hwf_xs : exactMode = false → ∀ x ∈ xs, x.WellFormed := fun hm =>
            Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm)
          have hfold : ∀ (ys : List Value) (idx : Nat)
              (sA sB sA' : Bool × Bool × List Annotation × List ValidationError),
              (∀ y ∈ ys, exactMode = false → y.WellFormed) →
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStepIdx (fun (ok, app, an, er) i item =>
                if i < startIdx then .ok (ok, app, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["items"] s1).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n1 subCtx s1 item).map fun res =>
                    if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                idx sA ys = .ok sA' →
              ∃ n2 sB', foldStepIdx (fun (ok, app, an, er) i item =>
                if i < startIdx then .ok (ok, app, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["items"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n2 subCtx s2 item).map fun res =>
                    if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                idx sB ys = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ys; induction ys with
            | nil => intro _ sA sB sA' _ h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', h2', hn1, hn2⟩
            | cons item rest ihr =>
              intro idx ⟨okA, appA, anA, erA⟩ ⟨okB, appB, anB, erB⟩ sA' hwys h1' h2' hn1 hn2 hf'
              simp only [foldStepIdx] at hf' ⊢
              by_cases hlt : idx < startIdx
              · simp only [hlt, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr (idx + 1) _ _ sA' (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) h1' h2' hn1 hn2 hf'
              · simp only [hlt, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
                rcases hsub_at_fa reg n1 ctx hsub ["items"] (ctx.instanceLocation.pushIndex idx) item r1
                  (hwys item List.mem_cons_self) hr1 with ⟨nH, r2, hr2, hr⟩
                have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 item r1 hr1 a ha')
                have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nH _ s2 item r2 hr2 a ha')
                rw [hr.1] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1
                  rcases ihr (idx + 1) (okA, true, anA ++ r1.annotations, erA)
                    (okB, true, anB ++ r2.annotations, erB) sA'
                    (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) h1' rfl
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                  have hsB'' := stepMonoFA_foldStepIdx
                    (f := fun n (ok, app, an, er) i it =>
                      if i < startIdx then .ok (ok, app, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["items"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                        if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ i it => by by_cases h : i < startIdx; simp only [h, ↓reduceIte]; exact stepMonoFA_const _; simp only [h, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                    rest (idx + 1) (okB, true, anB ++ r2.annotations, erB) (Nat.le_max_right nH nR) hsB'
                  exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                  rcases ihr (idx + 1) (false, true, anA, erA ++ r1.errors)
                    (false, true, anB, erB ++ r2.errors) sA'
                    (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) rfl rfl hn1 hn2 hrest1 with
                    ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                  have hsB'' := stepMonoFA_foldStepIdx
                    (f := fun n (ok, app, an, er) i it =>
                      if i < startIdx then .ok (ok, app, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["items"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                        if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ i it => by by_cases h : i < startIdx; simp only [h, ↓reduceIte]; exact stepMonoFA_const _; simp only [h, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                    rest (idx + 1) (false, true, anB, erB ++ r2.errors) (Nat.le_max_right nH nR) hsB'
                  exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
          rcases hfold xs 0 (true, false, [], []) (true, false, [], []) (ok1, app1, an1, er1)
            (fun y hy hm => hwf_xs hm y hy) rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) hfl1 with
            ⟨n2, ⟨ok2, app2, an2, er2⟩, hfl2, hokE, happE, hanNe1, hanNe2⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE happE; subst hokE; subst happE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            have ha1 := objAccLocalRel_addAnnots_ne (hv ▸ ha.1) hanNe1 hanNe2
            cases app1 with
            | false => exact ha1
            | true =>
              exact objAccLocalRel_addAnnots_same ha1 (fun hm ys hy => by
                injection hy with hxy; subst hxy
                exact ⟨hwf_xs hm, itemsPrefixOrEqv_items_true ctx.instanceLocation ctx.schemaLocation xs⟩)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hit : o1.items = o2.items := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalItemsStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        rw [← evalItemsStep_plug_eq reg n1 ctx f s1 s2 v a1 hit]; exact h1
      have hbeq : decide (10 ≤ f.holeStep) = decide (11 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalItemsStep_same_lift reg n1 ctx o2 v hwf hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalItemsStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.items with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some itemsS =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs := by
                apply itemsPrefixOrEqv_of_ne
                cases hpi : o2.prefixItems with
                | none =>
                  rw [hpi] at hfl
                  exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
                    (fun ⟨_, _, an0, _⟩ i item _ hst h1'' => by
                      simp only [Nat.not_lt_zero, ↓reduceIte] at h1''
                      rcases stepResult_map_ok_fa h1'' with ⟨r, hr, rfl⟩; split
                      · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                        · exact hst a h0
                        · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ itemsS item r hr a hr')
                      · exact hst)
                    xs 0 (true, false, [], []) (ok, app, an, er) (fun _ h => by cases h) hfl
                | some ps =>
                  rw [hpi] at hfl
                  exact foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
                    (fun ⟨_, _, an0, _⟩ i item _ hst h1'' => by
                      by_cases hlt : i < ps.length
                      · simp only [hlt, ↓reduceIte, StepResult.ok.injEq] at h1''; subst h1''; exact hst
                      · simp only [hlt, ↓reduceIte] at h1''
                        rcases stepResult_map_ok_fa h1'' with ⟨r, hr, rfl⟩; split
                        · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                          · exact hst a h0
                          · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ itemsS item r hr a hr')
                        · exact hst)
                    xs 0 (true, false, [], []) (ok, app, an, er) (fun _ h => by cases h) hfl
              dsimp only; split
              · split
                · exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append hsh han)
                    (itemsPrefixOrEqv_items_true ctx.instanceLocation ctx.schemaLocation xs)
                · exact itemsPrefixOrEqv_append hsh han
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 11: contains
private theorem evalObjBody_frame_step11 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (11 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalContainsStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalContainsStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (12 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 11 a1 a2 at ha
    change evalContainsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalContainsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 12 b1 b2
    cases hf : f with
    | contains base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.contains = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.contains = some s2 := by dsimp only [o2]; rw [hf]; rfl
      have hmin : o1.minContains = o2.minContains := by dsimp only [o1, o2]; rw [hf]; rfl
      have hmax : o1.maxContains = o2.maxContains := by dsimp only [o1, o2]; rw [hf]; rfl
      unfold evalContainsStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | arr xs =>
          simp only [hv] at h1 ⊢
          rw [hmin, hmax] at h1
          rcases stepResult_map_ok_fa h1 with ⟨⟨idxs1, an1⟩, hfl1, rfl⟩
          have hwf_xs : exactMode = false → ∀ x ∈ xs, x.WellFormed := fun hm =>
            Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm)
          have hfold : ∀ (ys : List Value) (idx : Nat) (sA sB sA' : List Nat × List Annotation),
              (∀ y ∈ ys, exactMode = false → y.WellFormed) →
              sA.1 = sB.1 →
              (∀ a ∈ sA.2, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStepIdx (fun (idxs, an) i item =>
                let subCtx := (ctx.enterSubschema reg ["contains"] s1).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                (evalFuel reg n1 subCtx s1 item).map fun res =>
                  if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an))
                idx sA ys = .ok sA' →
              ∃ n2 sB', foldStepIdx (fun (idxs, an) i item =>
                let subCtx := (ctx.enterSubschema reg ["contains"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                (evalFuel reg n2 subCtx s2 item).map fun res =>
                  if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an))
                idx sB ys = .ok sB' ∧
                sA'.1 = sB'.1 ∧
                (∀ a ∈ sA'.2, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ys; induction ys with
            | nil => intro _ sA sB sA' _ h1' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', hn1, hn2⟩
            | cons item rest ihr =>
              intro idx ⟨idA, anA⟩ ⟨idB, anB⟩ sA' hwys h1' hn1 hn2 hf'
              dsimp only at h1' hn1 hn2
              simp only [foldStepIdx] at hf' ⊢
              rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
              rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
              rcases hsub_at_fa reg n1 ctx hsub ["contains"] (ctx.instanceLocation.pushIndex idx) item r1
                (hwys item List.mem_cons_self) hr1 with ⟨nH, r2, hr2, hr⟩
              have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 item r1 hr1 a ha')
              have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nH _ s2 item r2 hr2 a ha')
              rw [hr.1] at hrest1
              cases hrv : r2.valid with
              | true =>
                simp only [hrv, ↓reduceIte] at hrest1
                rcases ihr (idx + 1) (idA ++ [idx], anA ++ r1.annotations)
                  (idB ++ [idx], anB ++ r2.annotations) sA'
                  (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) (by dsimp only; rw [h1'])
                  (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                  (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                  hrest1 with ⟨nR, sB', hsB', ho1', hne1', hne2'⟩
                have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                have hsB'' := stepMonoFA_foldStepIdx
                  (f := fun n (idxs, an) i it =>
                    (evalFuel reg n ((ctx.enterSubschema reg ["contains"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                      if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an))
                  (fun ⟨_, _⟩ i it => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                  rest (idx + 1) (idB ++ [idx], anB ++ r2.annotations) (Nat.le_max_right nH nR) hsB'
                exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', hne1', hne2'⟩
              | false =>
                simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                rcases ihr (idx + 1) (idA, anA) (idB, anB) sA'
                  (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) h1' hn1 hn2 hrest1 with
                  ⟨nR, sB', hsB', ho1', hne1', hne2'⟩
                have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                have hsB'' := stepMonoFA_foldStepIdx
                  (f := fun n (idxs, an) i it =>
                    (evalFuel reg n ((ctx.enterSubschema reg ["contains"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                      if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an))
                  (fun ⟨_, _⟩ i it => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                  rest (idx + 1) (idB, anB) (Nat.le_max_right nH nR) hsB'
                exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', hne1', hne2'⟩
          rcases hfold xs 0 ([], []) ([], []) (idxs1, an1) (fun y hy hm => hwf_xs hm y hy) rfl
            (fun _ h => by cases h) (fun _ h => by cases h) hfl1 with ⟨n2, ⟨idxs2, an2⟩, hfl2, hidE, hanNe1, hanNe2⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hidE; subst hidE
          have ha1 := objAccLocalRel_addAnnots_ne (hv ▸ ha.1) hanNe1 hanNe2
          cases ctx.spec.vocabularies.validation <;> cases o2.maxContains <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> split
          all_goals first
            | (refine objAccLocalRel_addAnnots_same ha1 fun hm ys hy => ?_
               injection hy with hxy; subst hxy
               exact ⟨hwf_xs hm, contains_annots_shape reg n1 ctx s1 xs idxs1 an1 hfl1⟩)
            | exact objAccLocalRel_addError _ _ (by rw [← hv]; exact ha.1)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hcont : o1.contains = o2.contains := by dsimp only [o1, o2]; rw [hf]; rfl
      have hmin : o1.minContains = o2.minContains := by dsimp only [o1, o2]; rw [hf]; rfl
      have hmax : o1.maxContains = o2.maxContains := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalContainsStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalContainsStep at h1 ⊢; rw [hcont, hmin, hmax] at h1; exact h1
      have hbeq : decide (11 ≤ f.holeStep) = decide (12 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalContainsStep_same_lift reg n1 ctx o2 v hwf hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalContainsStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.contains with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some contS =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨idxs, an⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                itemsPrefixOrEqv_of_ne (foldStepIdx_inv (P := fun st => ∀ a ∈ st.2, a.instanceLocation ≠ ctx.instanceLocation)
                  (fun ⟨_, an0⟩ i item _ hst h1'' => by
                    rcases stepResult_map_ok_fa h1'' with ⟨r, hr, rfl⟩; split
                    · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                      · exact hst a h0
                      · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ contS item r hr a hr')
                    · exact hst)
                  xs 0 ([], []) (idxs, an) (fun _ h => by cases h) hfl)
              dsimp only
              cases ctx.spec.vocabularies.validation <;> cases o2.maxContains <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> split
              all_goals first
                | exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append hsh han)
                    (contains_annots_shape reg n1 ctx contS xs idxs an hfl)
                | exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 12: properties
private theorem evalObjBody_frame_step12 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (12 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPropertiesStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalPropertiesStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (13 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 12 a1 a2 at ha
    change evalPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 13 b1 b2
    cases hf : f with
    | properties base pre key post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.properties = some (pre ++ (key, s1) :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.properties = some (pre ++ (key, s2) :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalPropertiesStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
          rw [foldStep_append_fa] at hfl1
          rcases stepResult_bind_ok_fa hfl1 with ⟨⟨okP, ksP, anP, erP⟩, hpre1, htail1⟩
          simp only [foldStep] at htail1
          rcases stepResult_bind_ok_fa htail1 with ⟨mid1, hhole1, hpost1⟩
          have hpre_ne : ∀ a ∈ anP, a.instanceLocation ≠ ctx.instanceLocation :=
            foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
              (fun ⟨_, _, an0, _⟩ ⟨pk, sub⟩ _ hst h1' => by
                cases hlu : Value.lookupField fs pk with
                | none => rw [hlu] at h1'; cases h1'; exact hst
                | some val =>
                  rw [hlu] at h1'; rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩; dsimp only; split
                  · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                    · exact hst a h0
                    · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub val r hr a hr')
                  · exact hst)
              pre (true, [], [], []) (okP, ksP, anP, erP) (fun _ h => by cases h) hpre1
          have hmid : ∃ nH mid2,
              (match Value.lookupField fs key with
               | none => StepResult.ok (okP, ksP, anP, erP)
               | some val =>
                 let subCtx := (ctx.enterSubschema reg ["properties", key] s2).withInstanceLoc (ctx.instanceLocation.push key)
                 (evalFuel reg nH subCtx s2 val).map fun res =>
                   if res.valid then (okP, ksP ++ [key], anP ++ res.annotations, erP)
                   else (false, ksP ++ [key], anP, erP ++ res.errors)) = StepResult.ok mid2 ∧
              mid1.1 = mid2.1 ∧ mid1.2.1 = mid2.2.1 ∧
              (∀ a ∈ mid1.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
              (∀ a ∈ mid2.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            cases hlu : Value.lookupField fs key with
            | none => rw [hlu] at hhole1; cases hhole1; exact ⟨0, _, rfl, rfl, rfl, hpre_ne, hpre_ne⟩
            | some val =>
              rw [hlu] at hhole1; dsimp only at hhole1 ⊢
              rcases stepResult_map_ok_fa hhole1 with ⟨r1, hr1, rfl⟩
              have hwf_val : exactMode = false → val.WellFormed := fun hm =>
                ((Value.wellFormed_obj_iff (fs := fs)).mp (by rw [← hv]; exact hwf hm)).2
                  (key, val) (Value.mem_of_lookupField hlu)
              rcases hsub_at_fa reg n1 ctx hsub ["properties", key] (ctx.instanceLocation.push key) val r1 hwf_val hr1 with
                ⟨nH, r2, hr2, hr⟩
              refine ⟨nH, _, by rw [hr2]; rfl, ?_⟩
              rw [hr.1]; cases hrv : r2.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true]
              · exact ⟨trivial, trivial, hpre_ne, hpre_ne⟩
              · refine ⟨trivial, trivial, fun a hm => ?_, fun a hm => ?_⟩
                · rcases List.mem_append.mp hm with h0 | hr'
                  · exact hpre_ne a h0
                  · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 val r1 hr1 a hr')
                · rcases List.mem_append.mp hm with h0 | hr'
                  · exact hpre_ne a h0
                  · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg nH _ s2 val r2 hr2 a hr')
          rcases hmid with ⟨nH, mid2, hhole2, hm1, hm2, hne1, hne2⟩
          have hpostL : ∀ (ps : List (String × Schema))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun (ok, ks, an, er) (pk, sub) =>
                match Value.lookupField fs pk with
                | none => .ok (ok, ks, an, er)
                | some val =>
                  let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                  (evalFuel reg n1 subCtx sub val).map fun res =>
                    if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                sA ps = .ok sA' →
              ∃ sB', foldStep (fun (ok, ks, an, er) (pk, sub) =>
                match Value.lookupField fs pk with
                | none => .ok (ok, ks, an, er)
                | some val =>
                  let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                  (evalFuel reg n1 subCtx sub val).map fun res =>
                    if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
                sB ps = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ps; induction ps with
            | nil => intro sA sB sA' h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨pk, sub⟩
              intro ⟨okA, ksA, anA, erA⟩ ⟨okB, ksB, anB, erB⟩ sA' h1' h2' hn1 hn2 hf'
              dsimp only at h1' h2' hn1 hn2
              simp only [foldStep] at hf' ⊢
              cases hlu : Value.lookupField fs pk with
              | none => simp only [hlu, StepResult.bind] at hf' ⊢; exact ihr _ _ sA' h1' h2' hn1 hn2 hf'
              | some val =>
                simp only [hlu] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hr1'⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r, hr, rfl⟩
                rw [hr]; simp only [StepResult.map, StepResult.bind]
                cases hrv : r.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hr1' ⊢
                · exact ihr (false, ksA ++ [pk], anA, erA ++ r.errors) (false, ksB ++ [pk], anB, erB ++ r.errors) sA' rfl (by dsimp only; rw [h2']) hn1 hn2 hr1'
                · have hrne : ∀ a ∈ r.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                    fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub val r hr a ha')
                  exact ihr (okA, ksA ++ [pk], anA ++ r.annotations, erA) (okB, ksB ++ [pk], anB ++ r.annotations, erB) sA' h1' (by dsimp only; rw [h2'])
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hrne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hrne a h) hr1'
          rcases hpostL post mid1 mid2 (ok1, ks1, an1, er1) hm1 hm2 hne1 hne2 hpost1 with
            ⟨⟨ok2, ks2, an2, er2⟩, hpost2, hokE, hksE, hanNe1, hanNe2⟩
          have hpre2 := stepMonoFA_foldStep
            (f := fun n (ok, ks, an, er) (pk, sub) =>
              match Value.lookupField fs pk with
              | none => StepResult.ok (ok, ks, an, er)
              | some val =>
                (evalFuel reg n ((ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val).map fun res =>
                  if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
            (fun ⟨_, _, _, _⟩ ⟨pk, sub⟩ => by dsimp only; cases Value.lookupField fs pk; exact stepMonoFA_const _; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
            pre (true, [], [], []) (Nat.le_max_left n1 nH) hpre1
          have hhole2' : (match Value.lookupField fs key with
              | none => StepResult.ok (okP, ksP, anP, erP)
              | some val =>
                let subCtx := (ctx.enterSubschema reg ["properties", key] s2).withInstanceLoc (ctx.instanceLocation.push key)
                (evalFuel reg (max n1 nH) subCtx s2 val).map fun res =>
                  if res.valid then (okP, ksP ++ [key], anP ++ res.annotations, erP)
                  else (false, ksP ++ [key], anP, erP ++ res.errors)) = StepResult.ok mid2 := by
            cases hlu : Value.lookupField fs key with
            | none => rw [hlu] at hhole2; exact hhole2
            | some val => rw [hlu] at hhole2; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) (Nat.le_max_right n1 nH) hhole2
          have hpost2' := stepMonoFA_foldStep
            (f := fun n (ok, ks, an, er) (pk, sub) =>
              match Value.lookupField fs pk with
              | none => StepResult.ok (ok, ks, an, er)
              | some val =>
                (evalFuel reg n ((ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)) sub val).map fun res =>
                  if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
            (fun ⟨_, _, _, _⟩ ⟨pk, sub⟩ => by dsimp only; cases Value.lookupField fs pk; exact stepMonoFA_const _; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
            post mid2 (Nat.le_max_left n1 nH) hpost2
          have hfl2 : foldStep (fun (ok, ks, an, er) (pk, sub) =>
              match Value.lookupField fs pk with
              | none => StepResult.ok (ok, ks, an, er)
              | some val =>
                let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
                (evalFuel reg (max n1 nH) subCtx sub val).map fun res =>
                  if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er) else (false, ks ++ [pk], an, er ++ res.errors))
              (true, [], [], []) (pre ++ (key, s2) :: post) = .ok (ok2, ks2, an2, er2) := by
            rw [foldStep_append_fa]; (try dsimp only at hpre2); erw [hpre2]
            simp only [StepResult.bind, foldStep, hhole2']
            (try dsimp only at hpost2'); exact hpost2'
          refine ⟨max n1 nH, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE hksE; subst hokE; subst hksE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            exact objAccLocalRel_addAnnots_same
              (objAccLocalRel_addAnnots_ne (by rw [← hv]; exact ha.1) hanNe1 hanNe2)
              (fun _ _ h => by cases h)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hprop : o1.properties = o2.properties := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalPropertiesStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalPropertiesStep at h1 ⊢; rw [hprop] at h1; exact h1
      have hbeq : decide (12 ≤ f.holeStep) = decide (13 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalPropertiesStep_same_lift reg n1 ctx o2 v hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalPropertiesStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.properties <;> simp only [ho] at h1' <;> cases h1' <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 13: patternProperties
private theorem evalObjBody_frame_step13 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (13 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPatternPropertiesStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalPatternPropertiesStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (14 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 13 a1 a2 at ha
    change evalPatternPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalPatternPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 14 b1 b2
    cases hf : f with
    | patternProperties base pre pat post =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.patternProperties = some (pre ++ (pat, s1) :: post) := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.patternProperties = some (pre ++ (pat, s2) :: post) := by dsimp only [o2]; rw [hf]; rfl
      unfold evalPatternPropertiesStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
          rw [foldStep_append_fa] at hfl1
          rcases stepResult_bind_ok_fa hfl1 with ⟨⟨okP, ksP, anP, erP⟩, hpre1, htail1⟩
          simp only [foldStep] at htail1
          rcases stepResult_bind_ok_fa htail1 with ⟨mid1, hhole1, hpost1⟩
          have hpre_ne : ∀ a ∈ anP, a.instanceLocation ≠ ctx.instanceLocation :=
            foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
              (fun st ⟨p, sub⟩ st' hst hinner =>
                foldStep_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
                  (fun ⟨_, _, an0, _⟩ ⟨pk, val⟩ _ hst' h1' => by
                    split at h1'
                    · rcases stepResult_map_ok_fa h1' with ⟨r, hr, rfl⟩; dsimp only; split
                      · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                        · exact hst' a h0
                        · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub val r hr a hr')
                      · exact hst'
                    · cases h1'; exact hst')
                  fs st st' hst hinner)
              pre (true, [], [], []) (okP, ksP, anP, erP) (fun _ h => by cases h) hpre1
          have hwf_fs : exactMode = false → ∀ kv ∈ fs, kv.2.WellFormed := fun hm =>
            ((Value.wellFormed_obj_iff (fs := fs)).mp (by rw [← hv]; exact hwf hm)).2
          have hinner_hole : ∀ (entries : List (String × Value))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              (∀ kv ∈ entries, exactMode = false → kv.2.WellFormed) →
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                if Regex.test pat k then
                  let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] s1).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n1 subCtx s1 val).map fun res =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else .ok (ok1, ks1, an1, er1)) sA entries = .ok sA' →
              ∃ nH sB', foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                if Regex.test pat k then
                  let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] s2).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg nH subCtx s2 val).map fun res =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else .ok (ok1, ks1, an1, er1)) sB entries = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro entries; induction entries with
            | nil => intro sA sB sA' _ h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨k, val⟩
              intro ⟨okA, ksA, anA, erA⟩ ⟨okB, ksB, anB, erB⟩ sA' hwfs h1' h2' hn1 hn2 hf'
              dsimp only at h1' h2' hn1 hn2
              simp only [foldStep] at hf' ⊢
              by_cases hm : Regex.test pat k = true
              · simp only [hm, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
                rcases hsub_at_fa reg n1 ctx hsub ["patternProperties", pat] (ctx.instanceLocation.push k) val r1
                  (hwfs (k, val) List.mem_cons_self) hr1 with ⟨nK, r2, hr2, hr⟩
                have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 val r1 hr1 a ha')
                have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nK _ s2 val r2 hr2 a ha')
                rw [hr.1] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1
                  rcases ihr (okA, if ksA.contains k then ksA else ksA ++ [k], anA ++ r1.annotations, erA)
                    (okB, if ksB.contains k then ksB else ksB ++ [k], anB ++ r2.annotations, erB)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' (by dsimp only; rw [h2'])
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok1, ks1, an1, er1) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if Regex.test pat k' then
                        (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", pat] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                          let ks2 := if ks1.contains k' then ks1 else ks1 ++ [k']
                          if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                      else StepResult.ok (ok1, ks1, an1, er1))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by dsimp only; by_cases h : Regex.test pat k' = true; simp only [h, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _); simp only [h, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_const _)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                  rcases ihr (false, if ksA.contains k then ksA else ksA ++ [k], anA, erA ++ r1.errors)
                    (false, if ksB.contains k then ksB else ksB ++ [k], anB, erB ++ r2.errors)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) rfl (by dsimp only; rw [h2']) hn1 hn2
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok1, ks1, an1, er1) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if Regex.test pat k' then
                        (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", pat] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                          let ks2 := if ks1.contains k' then ks1 else ks1 ++ [k']
                          if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                      else StepResult.ok (ok1, ks1, an1, er1))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by dsimp only; by_cases h : Regex.test pat k' = true; simp only [h, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _); simp only [h, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_const _)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
              · simp only [hm, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr _ _ sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' h2' hn1 hn2 hf'
          rcases hinner_hole fs (okP, ksP, anP, erP) (okP, ksP, anP, erP) mid1
            (fun kv hkv hm => hwf_fs hm kv hkv) rfl rfl hpre_ne hpre_ne hhole1 with
            ⟨nH, mid2, hhole2, hm1, hm2, hne1, hne2⟩
          have hinner_same : ∀ (p : String) (sub : Schema) (entries : List (String × Value))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                if Regex.test p k then
                  let subCtx := (ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n1 subCtx sub val).map fun res =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else .ok (ok1, ks1, an1, er1)) sA entries = .ok sA' →
              ∃ sB', foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                if Regex.test p k then
                  let subCtx := (ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n1 subCtx sub val).map fun res =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else .ok (ok1, ks1, an1, er1)) sB entries = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro p sub entries; induction entries with
            | nil => intro sA sB sA' h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨k, val⟩
              intro ⟨okA, ksA, anA, erA⟩ ⟨okB, ksB, anB, erB⟩ sA' h1' h2' hn1 hn2 hf'
              dsimp only at h1' h2' hn1 hn2
              simp only [foldStep] at hf' ⊢
              by_cases hm : Regex.test p k = true
              · simp only [hm, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r, hr, rfl⟩
                rw [hr]; simp only [StepResult.map, StepResult.bind]
                cases hrv : r.valid <;> simp only [hrv, ↓reduceIte, Bool.false_eq_true] at hrest1 ⊢
                · exact ihr (false, if ksA.contains k then ksA else ksA ++ [k], anA, erA ++ r.errors)
                    (false, if ksB.contains k then ksB else ksB ++ [k], anB, erB ++ r.errors) sA' rfl (by dsimp only; rw [h2']) hn1 hn2 hrest1
                · have hrne : ∀ a ∈ r.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                    fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ sub val r hr a ha')
                  exact ihr (okA, if ksA.contains k then ksA else ksA ++ [k], anA ++ r.annotations, erA)
                    (okB, if ksB.contains k then ksB else ksB ++ [k], anB ++ r.annotations, erB) sA' h1' (by dsimp only; rw [h2'])
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hrne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hrne a h) hrest1
              · simp only [hm, Bool.false_eq_true, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr _ _ sA' h1' h2' hn1 hn2 hf'
          have hpostL : ∀ (ps : List (String × Schema))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun state (p, sub) =>
                foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                  if Regex.test p k then
                    let subCtx := (ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)
                    (evalFuel reg n1 subCtx sub val).map fun res =>
                      let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                      if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                  else .ok (ok1, ks1, an1, er1)) state fs) sA ps = .ok sA' →
              ∃ sB', foldStep (fun state (p, sub) =>
                foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                  if Regex.test p k then
                    let subCtx := (ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)
                    (evalFuel reg n1 subCtx sub val).map fun res =>
                      let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                      if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                  else .ok (ok1, ks1, an1, er1)) state fs) sB ps = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ps; induction ps with
            | nil => intro sA sB sA' h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨p, sub⟩
              intro sA sB sA' h1' h2' hn1 hn2 hf'
              simp only [foldStep] at hf' ⊢
              rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
              rcases hinner_same p sub fs sA sB m1' h1' h2' hn1 hn2 hm1' with ⟨m2', hm2', ha1, ha2, hb1, hb2⟩
              rw [hm2']; simp only [StepResult.bind]
              exact ihr m1' m2' sA' ha1 ha2 hb1 hb2 hrest1
          rcases hpostL post mid1 mid2 (ok1, ks1, an1, er1) hm1 hm2 hne1 hne2 hpost1 with
            ⟨⟨ok2, ks2, an2, er2⟩, hpost2, hokE, hksE, hanNe1, hanNe2⟩
          have hmonoInner : ∀ (p : String) (sub : Schema) (st : Bool × List String × List Annotation × List ValidationError),
              StepMonoFA (fun n => foldStep (fun ((ok1, ks1, an1, er1) : Bool × List String × List Annotation × List ValidationError) ((k, val) : String × Value) =>
                if Regex.test p k then
                  (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)) sub val).map fun (res : EvalOutcome) =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else StepResult.ok (ok1, ks1, an1, er1)) st fs) :=
            fun p sub st => stepMonoFA_foldStep
              (f := fun (n : Nat) ((ok1, ks1, an1, er1) : Bool × List String × List Annotation × List ValidationError) ((k, val) : String × Value) =>
                if Regex.test p k then
                  (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)) sub val).map fun (res : EvalOutcome) =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else StepResult.ok (ok1, ks1, an1, er1))
              (fun ⟨_, _, _, _⟩ ⟨k, val⟩ => by
                intro hle hok; dsimp only at hok ⊢
                by_cases h : Regex.test p k = true
                · simp only [h, ↓reduceIte] at hok ⊢
                  exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) hle hok
                · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢; exact hok)
              fs st
          let outerStep (n : Nat) (state : Bool × List String × List Annotation × List ValidationError) (ps : String × Schema) :=
            foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
              if Regex.test ps.1 k then
                (evalFuel reg n ((ctx.enterSubschema reg ["patternProperties", ps.1] ps.2).withInstanceLoc (ctx.instanceLocation.push k)) ps.2 val).map fun (res : EvalOutcome) =>
                  let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                  if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
              else StepResult.ok (ok1, ks1, an1, er1)) state fs
          have hpre2 := stepMonoFA_foldStep (f := outerStep) (fun st ⟨p, sub⟩ => hmonoInner p sub st) pre (true, [], [], []) (Nat.le_max_left n1 nH) hpre1
          have hhole2' := hmonoInner pat s2 (okP, ksP, anP, erP) (Nat.le_max_right n1 nH) hhole2
          have hpost2' := stepMonoFA_foldStep (f := outerStep) (fun st ⟨p, sub⟩ => hmonoInner p sub st) post mid2 (Nat.le_max_left n1 nH) hpost2
          have hfl2 : foldStep (fun state (p, sub) =>
              foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
                if Regex.test p k then
                  let subCtx := (ctx.enterSubschema reg ["patternProperties", p] sub).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg (max n1 nH) subCtx sub val).map fun res =>
                    let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
                    if res.valid then (ok1, ks2, an1 ++ res.annotations, er1) else (false, ks2, an1, er1 ++ res.errors)
                else StepResult.ok (ok1, ks1, an1, er1)) state fs)
              (true, [], [], []) (pre ++ (pat, s2) :: post) = .ok (ok2, ks2, an2, er2) := by
            rw [foldStep_append_fa]; (try dsimp only at hpre2); erw [hpre2]
            simp only [StepResult.bind, foldStep]; (try dsimp only at hhole2'); erw [hhole2']
            (try dsimp only at hpost2'); exact hpost2'
          refine ⟨max n1 nH, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE hksE; subst hokE; subst hksE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            exact objAccLocalRel_addAnnots_same
              (objAccLocalRel_addAnnots_ne (by rw [← hv]; exact ha.1) hanNe1 hanNe2)
              (fun _ _ h => by cases h)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hpp : o1.patternProperties = o2.patternProperties := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalPatternPropertiesStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalPatternPropertiesStep at h1 ⊢; rw [hpp] at h1; exact h1
      have hbeq : decide (13 ≤ f.holeStep) = decide (14 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalPatternPropertiesStep_same_lift reg n1 ctx o2 v hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalPatternPropertiesStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.patternProperties <;> simp only [ho] at h1' <;> cases h1' <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

private theorem evalAdditionalPropertiesStep_plug_eq (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (f : ObjFrame) (s1 s2 : Schema) (v : Value) (a : ObjAcc)
    (hadd : (f.plug s1).additionalProperties = (f.plug s2).additionalProperties) :
    evalAdditionalPropertiesStep reg (evalFuel reg n) ctx (f.plug s1) v a =
    evalAdditionalPropertiesStep reg (evalFuel reg n) ctx (f.plug s2) v a := by
  unfold evalAdditionalPropertiesStep
  by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
  · simp only [hvc, ↓reduceIte]
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte, hadd]
    cases (f.plug s2).additionalProperties <;> cases v <;> try rfl
    dsimp only
    have hcov := objFrame_plug_isCovered f s1 s2
    simp only [hcov]

-- Step 14: additionalProperties
private theorem evalObjBody_frame_step14 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (14 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalAdditionalPropertiesStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalAdditionalPropertiesStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (15 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 14 a1 a2 at ha
    change evalAdditionalPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalAdditionalPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 15 b1 b2
    cases hf : f with
    | additionalProperties base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢
      have h14 : decide (14 ≤ (ObjFrame.additionalProperties base).holeStep) = true := rfl
      have h15 : decide (15 ≤ (ObjFrame.additionalProperties base).holeStep) = false := rfl
      rw [h14] at ha; rw [h15]
      have ho1 : o1.additionalProperties = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.additionalProperties = some s2 := by dsimp only [o2]; rw [hf]; rfl
      have hpEq : o1.properties = o2.properties := by dsimp only [o1, o2]; rw [hf]; rfl
      have hppEq : o1.patternProperties = o2.patternProperties := by dsimp only [o1, o2]; rw [hf]; rfl
      unfold evalAdditionalPropertiesStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          simp only [hpEq, hppEq] at h1
          let isCov (k : String) : Bool :=
            (o2.properties.getD []).any (fun (pk, _) => pk == k) ||
            (o2.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k)
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
          have hwf_fs : exactMode = false → ∀ kv ∈ fs, kv.2.WellFormed := fun hm =>
            ((Value.wellFormed_obj_iff (fs := fs)).mp (by rw [← hv]; exact hwf hm)).2
          have hfold : ∀ (entries : List (String × Value))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              (∀ kv ∈ entries, exactMode = false → kv.2.WellFormed) →
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun (ok, ks, an, er) (k, val) =>
                if isCov k then .ok (ok, ks, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["additionalProperties"] s1).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n1 subCtx s1 val).map fun res =>
                    if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
                sA entries = .ok sA' →
              ∃ n2 sB', foldStep (fun (ok, ks, an, er) (k, val) =>
                if isCov k then .ok (ok, ks, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["additionalProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n2 subCtx s2 val).map fun res =>
                    if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
                sB entries = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro entries; induction entries with
            | nil => intro sA sB sA' _ h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨k, val⟩
              intro ⟨okA, ksA, anA, erA⟩ ⟨okB, ksB, anB, erB⟩ sA' hwfs h1' h2' hn1 hn2 hf'
              dsimp only at h1' h2' hn1 hn2
              simp only [foldStep] at hf' ⊢
              by_cases hc : isCov k = true
              · simp only [hc, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr _ _ sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' h2' hn1 hn2 hf'
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
                rcases hsub_at_fa reg n1 ctx hsub ["additionalProperties"] (ctx.instanceLocation.push k) val r1
                  (hwfs (k, val) List.mem_cons_self) hr1 with ⟨nK, r2, hr2, hr⟩
                have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 val r1 hr1 a ha')
                have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nK _ s2 val r2 hr2 a ha')
                rw [hr.1] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1
                  rcases ihr (okA, ksA ++ [k], anA ++ r1.annotations, erA) (okB, ksB ++ [k], anB ++ r2.annotations, erB)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' (by dsimp only; rw [h2'])
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok, ks, an, er) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if isCov k' then StepResult.ok (ok, ks, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["additionalProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                        if res.valid then (ok, ks ++ [k'], an ++ res.annotations, er) else (false, ks ++ [k'], an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by
                      intro hle hok; dsimp only at hok ⊢
                      by_cases h : isCov k' = true
                      · simp only [h, ↓reduceIte] at hok ⊢; exact hok
                      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                        exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) hle hok)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                  rcases ihr (false, ksA ++ [k], anA, erA ++ r1.errors) (false, ksB ++ [k], anB, erB ++ r2.errors)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) rfl (by dsimp only; rw [h2']) hn1 hn2
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok, ks, an, er) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if isCov k' then StepResult.ok (ok, ks, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["additionalProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                        if res.valid then (ok, ks ++ [k'], an ++ res.annotations, er) else (false, ks ++ [k'], an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by
                      intro hle hok; dsimp only at hok ⊢
                      by_cases h : isCov k' = true
                      · simp only [h, ↓reduceIte] at hok ⊢; exact hok
                      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                        exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) hle hok)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
          rcases hfold fs (true, [], [], []) (true, [], [], []) (ok1, ks1, an1, er1)
            (fun kv hkv hm => hwf_fs hm kv hkv) rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) hfl1 with
            ⟨n2, ⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanNe1, hanNe2⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE hksE; subst hokE; subst hksE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            exact objAccLocalRel_addAnnots_same
              (objAccLocalRel_addAnnots_ne (by rw [← hv]; exact ha.1) hanNe1 hanNe2)
              (fun _ _ h => by cases h)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _
    | propertyNames _ | unevaluatedItems _ | unevaluatedProperties _ =>
      have hadd : o1.additionalProperties = o2.additionalProperties := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalAdditionalPropertiesStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        rw [← evalAdditionalPropertiesStep_plug_eq reg n1 ctx f s1 s2 v a1 hadd]; exact h1
      have hbeq : decide (14 ≤ f.holeStep) = decide (15 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalAdditionalPropertiesStep_same_lift reg n1 ctx o2 o2 v rfl (fun _ => rfl) hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalAdditionalPropertiesStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.additionalProperties <;> simp only [ho] at h1' <;> cases h1' <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 15: propertyNames
private theorem evalObjBody_frame_step15 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (15 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalPropertyNamesStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalPropertyNamesStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (16 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 15 a1 a2 at ha
    change evalPropertyNamesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalPropertyNamesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 16 b1 b2
    cases hf : f with
    | propertyNames base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      have ho1 : o1.propertyNames = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.propertyNames = some s2 := by dsimp only [o2]; rw [hf]; rfl
      unfold evalPropertyNamesStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a2, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, er1⟩, hfl1, rfl⟩
          have hfold : ∀ (entries : List (String × Value)) (sA sB sA' : Bool × List ValidationError),
              sA.1 = sB.1 →
              foldStep (fun (ok, er) (k, _) =>
                (evalFuel reg n1 (ctx.enterSubschema reg ["propertyNames"] s1) s1 (.str k)).map fun res =>
                  if res.valid then (ok, er) else (false, er ++ res.errors)) sA entries = .ok sA' →
              ∃ n2 sB', foldStep (fun (ok, er) (k, _) =>
                (evalFuel reg n2 (ctx.enterSubschema reg ["propertyNames"] s2) s2 (.str k)).map fun res =>
                  if res.valid then (ok, er) else (false, er ++ res.errors)) sB entries = .ok sB' ∧
                sA'.1 = sB'.1 := by
            intro entries; induction entries with
            | nil => intro sA sB sA' h1' hf'; cases hf'; exact ⟨0, sB, rfl, h1'⟩
            | cons kv rest ihr =>
              rcases kv with ⟨k, _⟩
              intro ⟨okA, erA⟩ ⟨okB, erB⟩ sA' h1' hf'
              simp only [foldStep] at hf' ⊢
              rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
              rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
              rcases hsub_same_fa reg n1 ctx hsub ["propertyNames"] (.str k) r1 (fun _ => by rw [Value.WellFormed]; trivial) hr1 with
                ⟨nK, r2, hr2, hr⟩
              rw [hr.1] at hrest1
              cases hrv : r2.valid with
              | true =>
                simp only [hrv, ↓reduceIte] at hrest1
                rcases ihr (okA, erA) (okB, erB) sA' h1' hrest1 with ⟨nR, sB', hsB', ho1'⟩
                have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 (.str k) hr2
                have hsB'' := stepMonoFA_foldStep
                  (f := fun n (ok, er) (k', _) =>
                    (evalFuel reg n (ctx.enterSubschema reg ["propertyNames"] s2) s2 (.str k')).map fun res =>
                      if res.valid then (ok, er) else (false, er ++ res.errors))
                  (fun ⟨_, _⟩ ⟨k', _⟩ => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                  rest (okB, erB) (Nat.le_max_right nK nR) hsB'
                exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1'⟩
              | false =>
                simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                rcases ihr (false, erA ++ r1.errors) (false, erB ++ r2.errors) sA' rfl hrest1 with ⟨nR, sB', hsB', ho1'⟩
                have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 (.str k) hr2
                have hsB'' := stepMonoFA_foldStep
                  (f := fun n (ok, er) (k', _) =>
                    (evalFuel reg n (ctx.enterSubschema reg ["propertyNames"] s2) s2 (.str k')).map fun res =>
                      if res.valid then (ok, er) else (false, er ++ res.errors))
                  (fun ⟨_, _⟩ ⟨k', _⟩ => stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                  rest (false, erB ++ r2.errors) (Nat.le_max_right nK nR) hsB'
                exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1'⟩
          rcases hfold fs (true, []) (true, []) (ok1, er1) rfl hfl1 with ⟨n2, ⟨ok2, er2⟩, hfl2, hokE⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE; subst hokE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true => rw [← hv]; exact ha.1
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | unevaluatedItems _ | unevaluatedProperties _ =>
      have hpn : o1.propertyNames = o2.propertyNames := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalPropertyNamesStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalPropertyNamesStep at h1 ⊢; rw [hpn] at h1; exact h1
      have hbeq : decide (15 ≤ f.holeStep) = decide (16 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalPropertyNamesStep_same_lift reg n1 ctx o2 v hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalPropertyNamesStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.propertyNames <;> simp only [ho] at h1' <;> cases h1' <;> exact hsh)
        with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 16: unevaluatedItems
private theorem evalObjBody_frame_step16 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (16 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalUnevaluatedItemsStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalUnevaluatedItemsStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      AccInv (decide (17 ≤ f.holeStep)) exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 16 a1 a2 at ha
    change evalUnevaluatedItemsStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalUnevaluatedItemsStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧ Inv 17 b1 b2
    cases hf : f with
    | unevaluatedItems base =>
      dsimp only [Inv] at ha ⊢; rw [hf] at ha ⊢; dsimp only [ObjFrame.holeStep] at ha ⊢
      rcases ha.2 rfl with ⟨rfl, _⟩
      have ho1 : o1.unevaluatedItems = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.unevaluatedItems = some s2 := by dsimp only [o2]; rw [hf]; rfl
      unfold evalUnevaluatedItemsStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, accInv_to_false ha⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | obj _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, by rw [← hv]; exact accInv_to_false ha⟩
        | arr xs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, app1, an1, er1⟩, hfl1, rfl⟩
          have hwf_xs : exactMode = false → ∀ x ∈ xs, x.WellFormed := fun hm =>
            Value.wellFormed_arr_iff.mp (by rw [← hv]; exact hwf hm)
          have hfold : ∀ (ys : List Value) (idx : Nat)
              (sA sB sA' : Bool × Bool × List Annotation × List ValidationError),
              (∀ y ∈ ys, exactMode = false → y.WellFormed) →
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStepIdx (fun (ok, app, an, er) i item =>
                if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] s1).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n1 subCtx s1 item).map fun res =>
                    if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                idx sA ys = .ok sA' →
              ∃ n2 sB', foldStepIdx (fun (ok, app, an, er) i item =>
                if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                  (evalFuel reg n2 subCtx s2 item).map fun res =>
                    if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                idx sB ys = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro ys; induction ys with
            | nil => intro _ sA sB sA' _ h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', h2', hn1, hn2⟩
            | cons item rest ihr =>
              intro idx ⟨okA, appA, anA, erA⟩ ⟨okB, appB, anB, erB⟩ sA' hwys h1' h2' hn1 hn2 hf'
              simp only [foldStepIdx] at hf' ⊢
              by_cases hev : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation idx = true
              · simp only [hev, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr (idx + 1) _ _ sA' (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) h1' h2' hn1 hn2 hf'
              · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
                rcases hsub_at_fa reg n1 ctx hsub ["unevaluatedItems"] (ctx.instanceLocation.pushIndex idx) item r1
                  (hwys item List.mem_cons_self) hr1 with ⟨nH, r2, hr2, hr⟩
                have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 item r1 hr1 a ha')
                have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nH _ s2 item r2 hr2 a ha')
                rw [hr.1] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1
                  rcases ihr (idx + 1) (okA, true, anA ++ r1.annotations, erA)
                    (okB, true, anB ++ r2.annotations, erB) sA'
                    (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) h1' rfl
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                  have hsB'' := stepMonoFA_foldStepIdx
                    (f := fun n (ok, app, an, er) i it =>
                      if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then StepResult.ok (ok, app, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                        if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ i it => by by_cases h : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i = true; simp only [h, ↓reduceIte]; exact stepMonoFA_const _; simp only [h, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                    rest (idx + 1) (okB, true, anB ++ r2.annotations, erB) (Nat.le_max_right nH nR) hsB'
                  exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                  rcases ihr (idx + 1) (false, true, anA, erA ++ r1.errors)
                    (false, true, anB, erB ++ r2.errors) sA'
                    (fun y hy => hwys y (List.mem_cons_of_mem _ hy)) rfl rfl hn1 hn2 hrest1 with
                    ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nH nR) _ s2 item hr2
                  have hsB'' := stepMonoFA_foldStepIdx
                    (f := fun n (ok, app, an, er) i it =>
                      if Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i then StepResult.ok (ok, app, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedItems"] s2).withInstanceLoc (ctx.instanceLocation.pushIndex i)) s2 it).map fun res =>
                        if res.valid then (ok, true, an ++ res.annotations, er) else (false, true, an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ i it => by by_cases h : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i = true; simp only [h, ↓reduceIte]; exact stepMonoFA_const _; simp only [h, Bool.false_eq_true, ↓reduceIte]; exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _))
                    rest (idx + 1) (false, true, anB, erB ++ r2.errors) (Nat.le_max_right nH nR) hsB'
                  exact ⟨max nH nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
          rcases hfold xs 0 (true, false, [], []) (true, false, [], []) (ok1, app1, an1, er1)
            (fun y hy hm => hwf_xs hm y hy) rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) hfl1 with
            ⟨n2, ⟨ok2, app2, an2, er2⟩, hfl2, hokE, happE, hanNe1, hanNe2⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, accInv_of_local ?_⟩
          dsimp only at hokE happE; subst hokE; subst happE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            have ha1 := objAccLocalRel_addAnnots_ne (hv ▸ ha.1) hanNe1 hanNe2
            cases app1 with
            | false => exact ha1
            | true =>
              exact objAccLocalRel_addAnnots_same ha1 (fun hm ys hy => by
                injection hy with hxy; subst hxy
                exact ⟨hwf_xs hm, itemsPrefixOrEqv_unevaluatedItems_true ctx.instanceLocation ctx.schemaLocation xs⟩)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedProperties _ =>
      have hui : o1.unevaluatedItems = o2.unevaluatedItems := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalUnevaluatedItemsStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalUnevaluatedItemsStep at h1 ⊢; rw [hui] at h1; exact h1
      have hbeq : decide (16 ≤ f.holeStep) = decide (17 ≤ f.holeStep) := by rw [hf]; rfl
      dsimp only [Inv] at ha ⊢; rw [← hbeq]
      rcases accInv_step_same ha h1'
        (fun x y z hxy hx => evalUnevaluatedItemsStep_same_lift reg n1 ctx o2 v hwf hxy hx)
        (fun _ xs hv hsh => by
          subst hv; unfold evalUnevaluatedItemsStep at h1'; split at h1'
          · cases h1'; exact hsh
          · cases ho : o2.unevaluatedItems with
            | none => rw [ho] at h1'; cases h1'; exact hsh
            | some uiS =>
              rw [ho] at h1'; rcases stepResult_map_ok_fa h1' with ⟨⟨ok, app, an, er⟩, hfl, rfl⟩
              have han : ItemsPrefixOrEqv an ctx.instanceLocation xs :=
                itemsPrefixOrEqv_of_ne (foldStepIdx_inv (P := fun st => ∀ a ∈ st.2.2.1, a.instanceLocation ≠ ctx.instanceLocation)
                  (fun ⟨_, _, an0, _⟩ i item _ hst h1'' => by
                    by_cases hev : Annotation.isItemEvaluatedAt a1.annots ctx.instanceLocation i = true
                    · simp only [hev, ↓reduceIte, StepResult.ok.injEq] at h1''; subst h1''; exact hst
                    · simp only [hev, Bool.false_eq_true, ↓reduceIte] at h1''
                      rcases stepResult_map_ok_fa h1'' with ⟨r, hr, rfl⟩; split
                      · intro a hm; rcases List.mem_append.mp hm with h0 | hr'
                        · exact hst a h0
                        · exact ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ uiS item r hr a hr')
                      · exact hst)
                  xs 0 (true, false, [], []) (ok, app, an, er) (fun _ h => by cases h) hfl)
              dsimp only; split
              · split
                · exact itemsPrefixOrEqv_append (itemsPrefixOrEqv_append hsh han)
                    (itemsPrefixOrEqv_unevaluatedItems_true ctx.instanceLocation ctx.schemaLocation xs)
                · exact itemsPrefixOrEqv_append hsh han
              · exact hsh) with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

-- Step 17: unevaluatedProperties
private theorem evalObjBody_frame_step17 {exactMode : Bool} (reg : Registry) (n1 : Nat)
    (ctx : EvalCtx) (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    (a1 a2 b1 : ObjAcc)
    (ha : AccInv (decide (17 ≤ f.holeStep)) exactMode ctx.instanceLocation v a1 a2)
    (h1 : evalUnevaluatedPropertiesStep reg (evalFuel reg n1) ctx (f.plug s1) v a1 = .ok b1) :
    ∃ n2 b2, evalUnevaluatedPropertiesStep reg (evalFuel reg n2) ctx (f.plug s2) v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2 := by
    let o1 := f.plug s1
    let o2 := f.plug s2
    let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
    change Inv 17 a1 a2 at ha
    change evalUnevaluatedPropertiesStep reg (evalFuel reg n1) ctx o1 v a1 = .ok b1 at h1
    change ∃ n2 b2, evalUnevaluatedPropertiesStep reg (evalFuel reg n2) ctx o2 v a2 = .ok b2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v b1 b2
    cases hf : f with
    | unevaluatedProperties base =>
      dsimp only [Inv] at ha; rw [hf] at ha; dsimp only [ObjFrame.holeStep] at ha
      rcases ha.2 rfl with ⟨rfl, _⟩
      have ho1 : o1.unevaluatedProperties = some s1 := by dsimp only [o1]; rw [hf]; rfl
      have ho2 : o2.unevaluatedProperties = some s2 := by dsimp only [o2]; rw [hf]; rfl
      unfold evalUnevaluatedPropertiesStep at h1 ⊢
      by_cases hvc : (!ctx.spec.vocabularies.unevaluated) = true
      · simp only [hvc, ↓reduceIte] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, ha.1⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [ho1] at h1; rw [ho2]
        cases hv : v with
        | null | bool _ | num _ | str _ | arr _ =>
          simp only [hv] at h1 ⊢; cases h1; exact ⟨0, a1, rfl, by rw [← hv]; exact ha.1⟩
        | obj fs =>
          simp only [hv] at h1 ⊢
          rcases stepResult_map_ok_fa h1 with ⟨⟨ok1, ks1, an1, er1⟩, hfl1, rfl⟩
          have hwf_fs : exactMode = false → ∀ kv ∈ fs, kv.2.WellFormed := fun hm =>
            ((Value.wellFormed_obj_iff (fs := fs)).mp (by rw [← hv]; exact hwf hm)).2
          have hfold : ∀ (entries : List (String × Value))
              (sA sB sA' : Bool × List String × List Annotation × List ValidationError),
              (∀ kv ∈ entries, exactMode = false → kv.2.WellFormed) →
              sA.1 = sB.1 → sA.2.1 = sB.2.1 →
              (∀ a ∈ sA.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              (∀ a ∈ sB.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) →
              foldStep (fun (ok, ks, an, er) (k, val) =>
                if Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k then .ok (ok, ks, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] s1).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n1 subCtx s1 val).map fun res =>
                    if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
                sA entries = .ok sA' →
              ∃ n2 sB', foldStep (fun (ok, ks, an, er) (k, val) =>
                if Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k then .ok (ok, ks, an, er)
                else
                  let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k)
                  (evalFuel reg n2 subCtx s2 val).map fun res =>
                    if res.valid then (ok, ks ++ [k], an ++ res.annotations, er) else (false, ks ++ [k], an, er ++ res.errors))
                sB entries = .ok sB' ∧
                sA'.1 = sB'.1 ∧ sA'.2.1 = sB'.2.1 ∧
                (∀ a ∈ sA'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) ∧
                (∀ a ∈ sB'.2.2.1, a.instanceLocation ≠ ctx.instanceLocation) := by
            intro entries; induction entries with
            | nil => intro sA sB sA' _ h1' h2' hn1 hn2 hf'; cases hf'; exact ⟨0, sB, rfl, h1', h2', hn1, hn2⟩
            | cons kv rest ihr =>
              rcases kv with ⟨k, val⟩
              intro ⟨okA, ksA, anA, erA⟩ ⟨okB, ksB, anB, erB⟩ sA' hwfs h1' h2' hn1 hn2 hf'
              dsimp only at h1' h2' hn1 hn2
              simp only [foldStep] at hf' ⊢
              by_cases hev : Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k = true
              · simp only [hev, ↓reduceIte, StepResult.bind] at hf' ⊢
                exact ihr _ _ sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' h2' hn1 hn2 hf'
              · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hf' ⊢
                rcases stepResult_bind_ok_fa hf' with ⟨m1', hm1', hrest1⟩
                rcases stepResult_map_ok_fa hm1' with ⟨r1, hr1, rfl⟩
                rcases hsub_at_fa reg n1 ctx hsub ["unevaluatedProperties"] (ctx.instanceLocation.push k) val r1
                  (hwfs (k, val) List.mem_cons_self) hr1 with ⟨nK, r2, hr2, hr⟩
                have hr1ne : ∀ a ∈ r1.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg n1 _ s1 val r1 hr1 a ha')
                have hr2ne : ∀ a ∈ r2.annotations, a.instanceLocation ≠ ctx.instanceLocation :=
                  fun a ha' => ptrPrefix_push_ne (evalFuel_annots_prefix reg nK _ s2 val r2 hr2 a ha')
                rw [hr.1] at hrest1
                cases hrv : r2.valid with
                | true =>
                  simp only [hrv, ↓reduceIte] at hrest1
                  rcases ihr (okA, ksA ++ [k], anA ++ r1.annotations, erA) (okB, ksB ++ [k], anB ++ r2.annotations, erB)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) h1' (by dsimp only; rw [h2'])
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn1 a h; exact hr1ne a h)
                    (fun a ha' => by rcases List.mem_append.mp ha' with h | h; exact hn2 a h; exact hr2ne a h)
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok, ks, an, er) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k' then StepResult.ok (ok, ks, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                        if res.valid then (ok, ks ++ [k'], an ++ res.annotations, er) else (false, ks ++ [k'], an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by
                      intro hle hok; dsimp only at hok ⊢
                      by_cases h : Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k' = true
                      · simp only [h, ↓reduceIte] at hok ⊢; exact hok
                      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                        exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) hle hok)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
                | false =>
                  simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hrest1
                  rcases ihr (false, ksA ++ [k], anA, erA ++ r1.errors) (false, ksB ++ [k], anB, erB ++ r2.errors)
                    sA' (fun p hp => hwfs p (List.mem_cons_of_mem _ hp)) rfl (by dsimp only; rw [h2']) hn1 hn2
                    hrest1 with ⟨nR, sB', hsB', ho1', ho2', hne1', hne2'⟩
                  have hr2' := evalFuel_mono_ok reg (Nat.le_max_left nK nR) _ s2 val hr2
                  have hsB'' := stepMonoFA_foldStep
                    (f := fun (n : Nat) ((ok, ks, an, er) : Bool × List String × List Annotation × List ValidationError) ((k', v') : String × Value) =>
                      if Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k' then StepResult.ok (ok, ks, an, er)
                      else (evalFuel reg n ((ctx.enterSubschema reg ["unevaluatedProperties"] s2).withInstanceLoc (ctx.instanceLocation.push k')) s2 v').map fun (res : EvalOutcome) =>
                        if res.valid then (ok, ks ++ [k'], an ++ res.annotations, er) else (false, ks ++ [k'], an, er ++ res.errors))
                    (fun ⟨_, _, _, _⟩ ⟨k', v'⟩ => by
                      intro hle hok; dsimp only at hok ⊢
                      by_cases h : Annotation.isPropEvaluatedAt a1.annots ctx.instanceLocation k' = true
                      · simp only [h, ↓reduceIte] at hok ⊢; exact hok
                      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                        exact stepMonoFA_map _ (stepMonoFA_evalFuel reg _ _ _) hle hok)
                    rest _ (Nat.le_max_right nK nR) hsB'
                  exact ⟨max nK nR, sB', by simp only [hr2', StepResult.map, StepResult.bind, hrv, Bool.false_eq_true, ↓reduceIte]; exact hsB'', ho1', ho2', hne1', hne2'⟩
          rcases hfold fs (true, [], [], []) (true, [], [], []) (ok1, ks1, an1, er1)
            (fun kv hkv hm => hwf_fs hm kv hkv) rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) hfl1 with
            ⟨n2, ⟨ok2, ks2, an2, er2⟩, hfl2, hokE, hksE, hanNe1, hanNe2⟩
          refine ⟨n2, _, by (try dsimp only at hfl2); erw [hfl2]; rfl, ?_⟩
          dsimp only at hokE hksE; subst hokE; subst hksE
          cases ok1 with
          | false => exact objAccLocalRel_fail _ _ (by rw [← hv]; exact ha.1)
          | true =>
            exact objAccLocalRel_addAnnots_same
              (objAccLocalRel_addAnnots_ne (by rw [← hv]; exact ha.1) hanNe1 hanNe2)
              (fun _ _ h => by cases h)
    | allOf _ _ _ | anyOf _ _ _ | oneOf _ _ _ | «not» _ | «if» _ | «then» _ | «else» _
    | dependentSchemas _ _ _ _ | prefixItems _ _ _ | items _ | contains _
    | properties _ _ _ _ | patternProperties _ _ _ _ | additionalProperties _
    | propertyNames _ | unevaluatedItems _ =>
      have hup : o1.unevaluatedProperties = o2.unevaluatedProperties := by dsimp only [o1, o2]; rw [hf]; rfl
      have h1' : evalUnevaluatedPropertiesStep reg (evalFuel reg n1) ctx o2 v a1 = .ok b1 := by
        unfold evalUnevaluatedPropertiesStep at h1 ⊢; rw [hup] at h1; exact h1
      rcases evalUnevaluatedPropertiesStep_same_lift reg n1 ctx o2 v ha.1 h1' with ⟨b2, hb2, hrel⟩
      exact ⟨n1, b2, hb2, hrel⟩

/-- **Master 17-Keyword Single-Frame Congruence Lift (`evalObjBody_frame_lift`)**:
Unified over `exactMode : Bool`! For any `ObjFrame` `f`, replacing `s1` by `s2` (with
`LocalOutcomesAgree exactMode` on every value) lifts `evalObjBody` on `f.plug s1` to `f.plug s2`
preserving `ObjAccLocalRel exactMode`! -/
theorem evalObjBody_frame_lift {exactMode : Bool} (reg : Registry) (ctx : EvalCtx)
    (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w)
    {n1 : Nat} {acc1 : ObjAcc}
    (hbody1 : evalObjBody reg (evalFuel reg n1) ctx (f.plug s1) v = .ok acc1) :
    ∃ n2 acc2,
      evalObjBody reg (evalFuel reg n2) ctx (f.plug s2) v = .ok acc2 ∧
      ObjAccLocalRel exactMode ctx.instanceLocation v acc1 acc2 := by
  let o1 := f.plug s1
  let o2 := f.plug s2
  have hstrip : o1.stripSubschemas = o2.stripSubschemas := objFrame_plug_strip f s1 s2
  have hs1 := evalObjBody_frame_step1 (s1 := s1) (s2 := s2) reg n1 ctx f v hreg hwf
  have hs2 := evalObjBody_frame_step2 (s1 := s1) (s2 := s2) reg n1 ctx f v hreg hwf
  have hs3 := evalObjBody_frame_step3 reg n1 ctx f v hreg hfnsu hwf hsub
  have hs4 := evalObjBody_frame_step4 reg n1 ctx f v hreg hfnsu hwf hsub
  have hs5 := evalObjBody_frame_step5 reg n1 ctx f v hreg hfnsu hwf hsub
  have hs6 := evalObjBody_frame_step6 reg n1 ctx f v hwf hsub
  have hs7 := evalObjBody_frame_step7 reg n1 ctx f v hreg hfnsu hwf hsub
  have hs8 := evalObjBody_frame_step8 reg n1 ctx f v hwf hsub
  have hs9 := evalObjBody_frame_step9 reg n1 ctx f v hwf hsub
  have hs10 := evalObjBody_frame_step10 reg n1 ctx f v hwf hsub
  have hs11 := evalObjBody_frame_step11 reg n1 ctx f v hwf hsub
  have hs12 := evalObjBody_frame_step12 reg n1 ctx f v hwf hsub
  have hs13 := evalObjBody_frame_step13 reg n1 ctx f v hwf hsub
  have hs14 := evalObjBody_frame_step14 reg n1 ctx f v hwf hsub
  have hs15 := evalObjBody_frame_step15 reg n1 ctx f v hsub
  have hs16 := evalObjBody_frame_step16 reg n1 ctx f v hwf hsub
  have hs17 := evalObjBody_frame_step17 reg n1 ctx f v hwf hsub
  let Inv (k : Nat) := AccInv (decide (k ≤ f.holeStep)) exactMode ctx.instanceLocation v
  -- Compose all 17 steps via `bind_lift_fa`!
  have hvalEq : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o1 v =
                collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v := by
    dsimp only [o1, o2]; cases f <;> rfl
  have hm1 : ∀ a, StepMonoFA (fun n => evalRefStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalRefStep (fun h => evalRefStep_mono reg h) ctx o2 v
  have hm2 : ∀ a, StepMonoFA (fun n => evalDynamicRefStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalDynamicRefStep (fun h => evalDynamicRefStep_mono reg h) ctx o2 v
  have hm3 : ∀ a, StepMonoFA (fun n => evalAllOfStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalAllOfStep (fun h => evalAllOfStep_mono reg h) ctx o2 v
  have hm4 : ∀ a, StepMonoFA (fun n => evalAnyOfStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalAnyOfStep (fun h => evalAnyOfStep_mono reg h) ctx o2 v
  have hm5 : ∀ a, StepMonoFA (fun n => evalOneOfStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalOneOfStep (fun h => evalOneOfStep_mono reg h) ctx o2 v
  have hm6 : ∀ a, StepMonoFA (fun n => evalNotStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalNotStep (fun h => evalNotStep_mono reg h) ctx o2 v
  have hm7 : ∀ a, StepMonoFA (fun n => evalIfThenElseStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalIfThenElseStep (fun h => evalIfThenElseStep_mono reg h) ctx o2 v
  have hm8 : ∀ a, StepMonoFA (fun n => evalDependentSchemasStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalDependentSchemasStep (fun h => evalDependentSchemasStep_mono reg h) ctx o2 v
  have hm9 : ∀ a, StepMonoFA (fun n => evalPrefixItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalPrefixItemsStep (fun h => evalPrefixItemsStep_mono reg h) ctx o2 v
  have hm10 : ∀ a, StepMonoFA (fun n => evalItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalItemsStep (fun h => evalItemsStep_mono reg h) ctx o2 v
  have hm11 : ∀ a, StepMonoFA (fun n => evalContainsStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalContainsStep (fun h => evalContainsStep_mono reg h) ctx o2 v
  have hm12 : ∀ a, StepMonoFA (fun n => evalPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalPropertiesStep (fun h => evalPropertiesStep_mono reg h) ctx o2 v
  have hm13 : ∀ a, StepMonoFA (fun n => evalPatternPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalPatternPropertiesStep (fun h => evalPatternPropertiesStep_mono reg h) ctx o2 v
  have hm14 : ∀ a, StepMonoFA (fun n => evalAdditionalPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalAdditionalPropertiesStep (fun h => evalAdditionalPropertiesStep_mono reg h) ctx o2 v
  have hm15 : ∀ a, StepMonoFA (fun n => evalPropertyNamesStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalPropertyNamesStep (fun h => evalPropertyNamesStep_mono reg h) ctx o2 v
  have hm16 : ∀ a, StepMonoFA (fun n => evalUnevaluatedItemsStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalUnevaluatedItemsStep (fun h => evalUnevaluatedItemsStep_mono reg h) ctx o2 v
  have hm17 : ∀ a, StepMonoFA (fun n => evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx o2 v a) :=
    stepMonoFA_step reg evalUnevaluatedPropertiesStep (fun h => evalUnevaluatedPropertiesStep_mono reg h) ctx o2 v
  let initAcc : ObjAcc :=
    { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v).isEmpty,
      annots := [],
      errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o2 v }
  have hinit : Inv 1 initAcc initAcc := by
    have h1eq : decide (1 ≤ f.holeStep) = true := by cases f <;> rfl
    change AccInv (decide (1 ≤ f.holeStep)) _ _ _ _ _
    rw [h1eq]
    exact accInv_of_eq_shape (fun _ xs _ => itemsPrefixOrEqv_nil _ xs)
  unfold evalObjBody at hbody1 ⊢
  dsimp only at hbody1 ⊢
  rw [hvalEq] at hbody1
  refine bind_lift_fa (hm1 initAcc)
    (fun a1 => stepMonoFA_bind (hm2 a1) fun a2 => stepMonoFA_bind (hm3 a2) fun a3 =>
      stepMonoFA_bind (hm4 a3) fun a4 => stepMonoFA_bind (hm5 a4) fun a5 =>
      stepMonoFA_bind (hm6 a5) fun a6 => stepMonoFA_bind (hm7 a6) fun a7 =>
      stepMonoFA_bind (hm8 a7) fun a8 => stepMonoFA_bind (hm9 a8) fun a9 =>
      stepMonoFA_bind (hm10 a9) fun a10 => stepMonoFA_bind (hm11 a10) fun a11 =>
      stepMonoFA_bind (hm12 a11) fun a12 => stepMonoFA_bind (hm13 a12) fun a13 =>
      stepMonoFA_bind (hm14 a13) fun a14 => stepMonoFA_bind (hm15 a14) fun a15 =>
      stepMonoFA_bind (hm16 a15) fun a16 => hm17 a16)
    (fun b1 hb1 => hs1 initAcc initAcc b1 hinit hb1)
    (fun a1 a2 b1 hr1 hrest1 =>
      bind_lift_fa (hm2 a2)
        (fun x2 => stepMonoFA_bind (hm3 x2) fun x3 => stepMonoFA_bind (hm4 x3) fun x4 =>
          stepMonoFA_bind (hm5 x4) fun x5 => stepMonoFA_bind (hm6 x5) fun x6 =>
          stepMonoFA_bind (hm7 x6) fun x7 => stepMonoFA_bind (hm8 x7) fun x8 =>
          stepMonoFA_bind (hm9 x8) fun x9 => stepMonoFA_bind (hm10 x9) fun x10 =>
          stepMonoFA_bind (hm11 x10) fun x11 => stepMonoFA_bind (hm12 x11) fun x12 =>
          stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
          stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
        (fun x1 hx1 => hs2 a1 a2 x1 hr1 hx1)
        (fun a1 a2 b1 hr2 hrest2 =>
          bind_lift_fa (hm3 a2)
            (fun x3 => stepMonoFA_bind (hm4 x3) fun x4 => stepMonoFA_bind (hm5 x4) fun x5 =>
              stepMonoFA_bind (hm6 x5) fun x6 => stepMonoFA_bind (hm7 x6) fun x7 =>
              stepMonoFA_bind (hm8 x7) fun x8 => stepMonoFA_bind (hm9 x8) fun x9 =>
              stepMonoFA_bind (hm10 x9) fun x10 => stepMonoFA_bind (hm11 x10) fun x11 =>
              stepMonoFA_bind (hm12 x11) fun x12 => stepMonoFA_bind (hm13 x12) fun x13 =>
              stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
              stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
            (fun x1 hx1 => hs3 a1 a2 x1 hr2 hx1)
            (fun a1 a2 b1 hr3 hrest3 =>
              bind_lift_fa (hm4 a2)
                (fun x4 => stepMonoFA_bind (hm5 x4) fun x5 => stepMonoFA_bind (hm6 x5) fun x6 =>
                  stepMonoFA_bind (hm7 x6) fun x7 => stepMonoFA_bind (hm8 x7) fun x8 =>
                  stepMonoFA_bind (hm9 x8) fun x9 => stepMonoFA_bind (hm10 x9) fun x10 =>
                  stepMonoFA_bind (hm11 x10) fun x11 => stepMonoFA_bind (hm12 x11) fun x12 =>
                  stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
                  stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                (fun x1 hx1 => hs4 a1 a2 x1 hr3 hx1)
                (fun a1 a2 b1 hr4 hrest4 =>
                  bind_lift_fa (hm5 a2)
                    (fun x5 => stepMonoFA_bind (hm6 x5) fun x6 => stepMonoFA_bind (hm7 x6) fun x7 =>
                      stepMonoFA_bind (hm8 x7) fun x8 => stepMonoFA_bind (hm9 x8) fun x9 =>
                      stepMonoFA_bind (hm10 x9) fun x10 => stepMonoFA_bind (hm11 x10) fun x11 =>
                      stepMonoFA_bind (hm12 x11) fun x12 => stepMonoFA_bind (hm13 x12) fun x13 =>
                      stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                      stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                    (fun x1 hx1 => hs5 a1 a2 x1 hr4 hx1)
                    (fun a1 a2 b1 hr5 hrest5 =>
                      bind_lift_fa (hm6 a2)
                        (fun x6 => stepMonoFA_bind (hm7 x6) fun x7 => stepMonoFA_bind (hm8 x7) fun x8 =>
                          stepMonoFA_bind (hm9 x8) fun x9 => stepMonoFA_bind (hm10 x9) fun x10 =>
                          stepMonoFA_bind (hm11 x10) fun x11 => stepMonoFA_bind (hm12 x11) fun x12 =>
                          stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
                          stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                        (fun x1 hx1 => hs6 a1 a2 x1 hr5 hx1)
                        (fun a1 a2 b1 hr6 hrest6 =>
                          bind_lift_fa (hm7 a2)
                            (fun x7 => stepMonoFA_bind (hm8 x7) fun x8 => stepMonoFA_bind (hm9 x8) fun x9 =>
                              stepMonoFA_bind (hm10 x9) fun x10 => stepMonoFA_bind (hm11 x10) fun x11 =>
                              stepMonoFA_bind (hm12 x11) fun x12 => stepMonoFA_bind (hm13 x12) fun x13 =>
                              stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                              stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                            (fun x1 hx1 => hs7 a1 a2 x1 hr6 hx1)
                            (fun a1 a2 b1 hr7 hrest7 =>
                              bind_lift_fa (hm8 a2)
                                (fun x8 => stepMonoFA_bind (hm9 x8) fun x9 => stepMonoFA_bind (hm10 x9) fun x10 =>
                                  stepMonoFA_bind (hm11 x10) fun x11 => stepMonoFA_bind (hm12 x11) fun x12 =>
                                  stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
                                  stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                (fun x1 hx1 => hs8 a1 a2 x1 hr7 hx1)
                                (fun a1 a2 b1 hr8 hrest8 =>
                                  bind_lift_fa (hm9 a2)
                                    (fun x9 => stepMonoFA_bind (hm10 x9) fun x10 => stepMonoFA_bind (hm11 x10) fun x11 =>
                                      stepMonoFA_bind (hm12 x11) fun x12 => stepMonoFA_bind (hm13 x12) fun x13 =>
                                      stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                                      stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                    (fun x1 hx1 => hs9 a1 a2 x1 hr8 hx1)
                                    (fun a1 a2 b1 hr9 hrest9 =>
                                      bind_lift_fa (hm10 a2)
                                        (fun x10 => stepMonoFA_bind (hm11 x10) fun x11 => stepMonoFA_bind (hm12 x11) fun x12 =>
                                          stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
                                          stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                        (fun x1 hx1 => hs10 a1 a2 x1 hr9 hx1)
                                        (fun a1 a2 b1 hr10 hrest10 =>
                                          bind_lift_fa (hm11 a2)
                                            (fun x11 => stepMonoFA_bind (hm12 x11) fun x12 => stepMonoFA_bind (hm13 x12) fun x13 =>
                                              stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                                              stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                            (fun x1 hx1 => hs11 a1 a2 x1 hr10 hx1)
                                            (fun a1 a2 b1 hr11 hrest11 =>
                                              bind_lift_fa (hm12 a2)
                                                (fun x12 => stepMonoFA_bind (hm13 x12) fun x13 => stepMonoFA_bind (hm14 x13) fun x14 =>
                                                  stepMonoFA_bind (hm15 x14) fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                                (fun x1 hx1 => hs12 a1 a2 x1 hr11 hx1)
                                                (fun a1 a2 b1 hr12 hrest12 =>
                                                  bind_lift_fa (hm13 a2)
                                                    (fun x13 => stepMonoFA_bind (hm14 x13) fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                                                      stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                                    (fun x1 hx1 => hs13 a1 a2 x1 hr12 hx1)
                                                    (fun a1 a2 b1 hr13 hrest13 =>
                                                      bind_lift_fa (hm14 a2)
                                                        (fun x14 => stepMonoFA_bind (hm15 x14) fun x15 =>
                                                          stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                                        (fun x1 hx1 => hs14 a1 a2 x1 hr13 hx1)
                                                        (fun a1 a2 b1 hr14 hrest14 =>
                                                          bind_lift_fa (hm15 a2)
                                                            (fun x15 => stepMonoFA_bind (hm16 x15) fun x16 => hm17 x16)
                                                            (fun x1 hx1 => hs15 a1 a2 x1 hr14 hx1)
                                                            (fun a1 a2 b1 hr15 hrest15 =>
                                                              bind_lift_fa (hm16 a2) hm17
                                                                (fun x1 hx1 => hs16 a1 a2 x1 hr15 hx1)
                                                                (fun a1 a2 b1 hr16 hrest16 => hs17 a1 a2 b1 hr16 hrest16)
                                                                hrest15)
                                                            hrest14)
                                                        hrest13)
                                                    hrest12)
                                                hrest11)
                                            hrest10)
                                        hrest9)
                                    hrest8)
                                hrest7)
                            hrest6)
                        hrest5)
                    hrest4)
                hrest3)
            hrest2)
        hrest1)
    hbody1

private theorem localOutcomesAgree_frame {exactMode : Bool} (reg : Registry) (ctx : EvalCtx)
    (f : ObjFrame) {s1 s2 : Schema} (v : Value)
    (hreg : exactMode = false → RegistryNoSpoofedUnknown reg)
    (hfnsu : exactMode = false → f.noSpoofedUnknown = true)
    (hwf : exactMode = false → v.WellFormed)
    (hsub : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2 w) :
    LocalOutcomesAgree exactMode reg ctx (.obj (f.plug s1)) ctx (.obj (f.plug s2)) v := by
  have hone : ∀ {a b : Schema},
      (∀ w, (exactMode = false → w.WellFormed) →
        LocalOutcomesAgree exactMode reg
          ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] a) a
          ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] b) b w) →
      ∀ o1, EvaluatesTo reg ctx (.obj (f.plug a)) v o1 →
        ∃ o2, EvaluatesTo reg ctx (.obj (f.plug b)) v o2 ∧
          LocalOutcomeRel exactMode ctx.instanceLocation v o1 o2 := by
    intro a b hab o1 ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ k =>
      simp only [evalFuel, evalNode] at hn
      rcases stepResult_map_ok_fa hn with ⟨acc1, hbody1, rfl⟩
      rcases evalObjBody_frame_lift reg ctx f v hreg hfnsu hwf hab hbody1 with ⟨k2, acc2, hbody2, hrel⟩
      refine ⟨if acc2.valid then EvalOutcome.pass (acc2.annots ++ collectDirectAnnotations ctx (f.plug b) v)
              else EvalOutcome.fail acc2.errors, ⟨k2 + 1, ?_⟩, ?_⟩
      · simp only [evalFuel, evalNode, hbody2, StepResult.map]
      · have hdir : collectDirectAnnotations ctx (f.plug a) v = collectDirectAnnotations ctx (f.plug b) v := by
          cases f <;> rfl
        rw [hrel.1, hdir]
        cases acc2.valid with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
          exact ⟨rfl, fun h => by cases h⟩
        | true =>
          simp only [↓reduceIte, EvalOutcome.pass]
          refine ⟨rfl, fun _ => localAnnotsRel_append_right hrel.2 fun hm xs hv => ?_⟩
          subst hv
          have hclean : objUnknownClean (f.plug b) = true := by
            have h := hfnsu hm
            unfold ObjFrame.noSpoofedUnknown at h
            rw [schemaNoSpoofedUnknown.eq_def] at h; dsimp only at h
            rw [objNoSpoofedUnknown_unfold] at h
            simp only [Bool.and_eq_true] at h
            unfold objUnknownClean; rw [objFrame_plug_unknown f b]
            exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          exact ⟨Value.wellFormed_arr_iff.mp (hwf hm),
            itemsPrefixOrEqv_of_false (fun j _ => collectDirectAnnotations_item_false ctx (f.plug b) (.arr xs) hclean _ j)⟩
  have hsub_symm : ∀ w, (exactMode = false → w.WellFormed) →
      LocalOutcomesAgree exactMode reg
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2) s2
        ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1) s1 w := by
    intro w hw
    rcases hsub w hw with ⟨h12, h21⟩
    have hl1 : ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s1).instanceLocation =
               ((mkScopeCtx JsonPointer.empty ctx.baseUri ctx.spec ctx.dynamicScope).enterSubschema reg [] s2).instanceLocation := by
      rw [enterSubschema_instanceLocation, enterSubschema_instanceLocation]
    exact ⟨fun o2 ho2 => let ⟨o1, ho1, hr⟩ := h21 o2 ho2; ⟨o1, ho1, by rw [← hl1]; exact localOutcomeRel_symm hr⟩,
           fun o1 ho1 => let ⟨o2, ho2, hr⟩ := h12 o1 ho1; ⟨o2, ho2, by rw [← hl1]; exact localOutcomeRel_symm hr⟩⟩
  exact ⟨hone hsub, fun o2 ho2 =>
    let ⟨o1, ho1, hr⟩ := hone hsub_symm o2 ho2
    ⟨o1, ho1, localOutcomeRel_symm hr⟩⟩

private theorem enterSubschema_of_noRootId_fa (reg : Registry) (c : EvalCtx) (o : SchemaObj)
    (hnoId : (Schema.obj o).noRootId = true) :
    c.enterSubschema reg [] (.obj o) = c := by
  dsimp only [Schema.noRootId] at hnoId
  unfold EvalCtx.enterSubschema; dsimp only
  cases hid : o.id with
  | none => cases c; rfl
  | some idStr =>
    rw [hid] at hnoId
    simp only [hnoId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases c; rfl

private theorem enterSubschema_spec_of_nds_fa (reg : Registry) (c : EvalCtx) (o : SchemaObj)
    (hnd : (Schema.obj o).noRootId = true ∨ o.schemaUri = none) :
    (c.enterSubschema reg [] (.obj o)).spec = c.spec := by
  rcases hnd with hnoId | hscNone
  · rw [enterSubschema_of_noRootId_fa reg c o hnoId]
  · unfold EvalCtx.enterSubschema; dsimp only
    cases o.id with
    | none => rfl
    | some idStr =>
      dsimp only
      by_cases hemp : (Url.RFC3986.stripFragment idStr).isEmpty = true
      · simp [hemp]
      · simp [hemp, hscNone, Registry.resolveSpecification]

/-- **Congruence (Unrestricted, fixed scope)**: `LocalExactObsEquivIn` is preserved by all
`$id`-free 17-keyword contexts `C`. -/
theorem LocalExactObsEquivIn.congr_ctx {reg : Registry} {baseUri : String} {spec : Specification}
    {scope : DynamicScope} (C : SchemaCtx) (hnoId : C.noId = true) {s1 s2 : Schema}
    (h : LocalExactObsEquivIn reg baseUri spec scope s1 s2) :
    LocalExactObsEquivIn reg baseUri spec scope (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noId, Bool.and_eq_true] at hnoId
    have hid1 : (Schema.obj (f.plug (inner.plug s1))).noRootId = true := by
      rw [ObjFrame.plug_noRootId]; exact hnoId.1
    have hid2 : (Schema.obj (f.plug (inner.plug s2))).noRootId = true := by
      rw [ObjFrame.plug_noRootId]; exact hnoId.1
    intro v
    dsimp only [SchemaCtx.plug]
    rw [enterSubschema_of_noRootId_fa reg _ _ hid1, enterSubschema_of_noRootId_fa reg _ _ hid2]
    exact localOutcomesAgree_frame (exactMode := true) reg _ f v
      (fun hm => by cases hm) (fun hm => by cases hm) (fun hm => by cases hm)
      (fun w _ => ih hnoId.2 w)

/-- **Congruence (Unrestricted, dialect-scoped)**: `LocalExactObsEquiv` is preserved by all
dialect-preserving 17-keyword contexts `C` (including embedded `$id`!). -/
theorem LocalExactObsEquiv.congr_ctx {spec : Specification} (C : SchemaCtx)
    (hnd : C.noDialectSwitch = true) {s1 s2 : Schema}
    (h : LocalExactObsEquiv spec s1 s2) :
    LocalExactObsEquiv spec (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noDialectSwitch, ObjFrame.noDialectSwitch, Bool.and_eq_true,
      Bool.or_eq_true, Option.isNone_iff_eq_none] at hnd
    intro reg baseUri scope v
    dsimp only [SchemaCtx.plug]
    let c0 := mkScopeCtx JsonPointer.empty baseUri spec scope
    have heqCtx : c0.enterSubschema reg [] (.obj (f.plug (inner.plug s1))) =
                  c0.enterSubschema reg [] (.obj (f.plug (inner.plug s2))) := by
      unfold EvalCtx.enterSubschema; dsimp only
      rw [ObjFrame.plug_id, ObjFrame.plug_id, ObjFrame.plug_schemaUri, ObjFrame.plug_schemaUri]
    rw [heqCtx]
    let c' := c0.enterSubschema reg [] (.obj (f.plug (inner.plug s2)))
    have hspec : c'.spec = spec := by
      apply enterSubschema_spec_of_nds_fa
      rw [ObjFrame.plug_noRootId, ObjFrame.plug_schemaUri]
      exact hnd.1
    exact localOutcomesAgree_frame (exactMode := true) reg c' f v
      (fun hm => by cases hm) (fun hm => by cases hm) (fun hm => by cases hm)
      (fun w _ => hspec ▸ ih hnd.2 reg c'.baseUri c'.dynamicScope w)

/-- **Congruence (Standard, fixed scope)**: `LocalObsEquivIn` is preserved by all `$id`-free
standard (`NoSpoofedUnknown`) 17-keyword contexts `C` under any standard registry. -/
theorem LocalObsEquivIn.congr_ctx {reg : Registry} (hreg : RegistryNoSpoofedUnknown reg)
    {baseUri : String} {spec : Specification} {scope : DynamicScope}
    (C : SchemaCtx) (hnoId : C.noId = true) (hnsu : C.noSpoofedUnknown = true) {s1 s2 : Schema}
    (h : LocalObsEquivIn reg baseUri spec scope s1 s2) :
    LocalObsEquivIn reg baseUri spec scope (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noId, SchemaCtx.noSpoofedUnknown, Bool.and_eq_true] at hnoId hnsu
    have hid1 : (Schema.obj (f.plug (inner.plug s1))).noRootId = true := by
      rw [ObjFrame.plug_noRootId]; exact hnoId.1
    have hid2 : (Schema.obj (f.plug (inner.plug s2))).noRootId = true := by
      rw [ObjFrame.plug_noRootId]; exact hnoId.1
    intro v hwf
    dsimp only [SchemaCtx.plug]
    rw [enterSubschema_of_noRootId_fa reg _ _ hid1, enterSubschema_of_noRootId_fa reg _ _ hid2]
    exact localOutcomesAgree_frame (exactMode := false) reg _ f v
      (fun _ => hreg) (fun _ => hnsu.1) (fun _ => hwf)
      (fun w hwf_w => ih hnoId.2 hnsu.2 w (hwf_w rfl))

/-- **Congruence (Standard, dialect-scoped)**: `LocalObsEquiv` is preserved by all
dialect-preserving standard (`NoSpoofedUnknown`) 17-keyword contexts `C` (including embedded `$id`!). -/
theorem LocalObsEquiv.congr_ctx {spec : Specification} (C : SchemaCtx)
    (hnd : C.noDialectSwitch = true) (hnsu : C.noSpoofedUnknown = true) {s1 s2 : Schema}
    (h : LocalObsEquiv spec s1 s2) :
    LocalObsEquiv spec (C.plug s1) (C.plug s2) := by
  induction C with
  | hole => exact h
  | frame f inner ih =>
    simp only [SchemaCtx.noDialectSwitch, ObjFrame.noDialectSwitch, SchemaCtx.noSpoofedUnknown,
      Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at hnd hnsu
    intro reg hreg baseUri scope v hwf
    dsimp only [SchemaCtx.plug]
    let c0 := mkScopeCtx JsonPointer.empty baseUri spec scope
    have heqCtx : c0.enterSubschema reg [] (.obj (f.plug (inner.plug s1))) =
                  c0.enterSubschema reg [] (.obj (f.plug (inner.plug s2))) := by
      unfold EvalCtx.enterSubschema; dsimp only
      rw [ObjFrame.plug_id, ObjFrame.plug_id, ObjFrame.plug_schemaUri, ObjFrame.plug_schemaUri]
    rw [heqCtx]
    let c' := c0.enterSubschema reg [] (.obj (f.plug (inner.plug s2)))
    have hspec : c'.spec = spec := by
      apply enterSubschema_spec_of_nds_fa
      rw [ObjFrame.plug_noRootId, ObjFrame.plug_schemaUri]
      exact hnd.1
    exact localOutcomesAgree_frame (exactMode := false) reg c' f v
      (fun _ => hreg) (fun _ => hnsu.1) (fun _ => hwf)
      (fun w hwf_w => hspec ▸ ih hnd.2 hnsu.2 reg hreg c'.baseUri c'.dynamicScope w (hwf_w rfl))

/-- Forward direction (`→`): `LocalExactObsEquivIn` implies `UnrestrictedCtxEquivIn`. -/
theorem localExactObsEquivIn_imp_unrestrictedCtxEquivIn {reg : Registry} {baseUri : String}
    {spec : Specification} {scope : DynamicScope} {s1 s2 : Schema}
    (h : LocalExactObsEquivIn reg baseUri spec scope s1 s2) :
    UnrestrictedCtxEquivIn reg baseUri spec scope s1 s2 := by
  intro C hnoId v
  have hc := LocalExactObsEquivIn.congr_ctx C hnoId h v
  constructor
  · rintro ⟨o1, ho1, hv1⟩
    rcases hc.1 o1 ho1 with ⟨o2, ho2, hr⟩
    exact ⟨o2, ho2, hr.1.symm.trans hv1⟩
  · rintro ⟨o2, ho2, hv2⟩
    rcases hc.2 o2 ho2 with ⟨o1, ho1, hr⟩
    exact ⟨o1, ho1, hr.1.trans hv2⟩

/-- Forward direction (`→`): `LocalExactObsEquiv` implies `UnrestrictedCtxEquiv`. -/
theorem localExactObsEquiv_imp_unrestrictedCtxEquiv {spec : Specification} {s1 s2 : Schema}
    (h : LocalExactObsEquiv spec s1 s2) :
    UnrestrictedCtxEquiv spec s1 s2 := by
  intro reg baseUri scope C hnd v
  have hc := LocalExactObsEquiv.congr_ctx C hnd h reg baseUri scope v
  constructor
  · rintro ⟨o1, ho1, hv1⟩
    rcases hc.1 o1 ho1 with ⟨o2, ho2, hr⟩
    exact ⟨o2, ho2, hr.1.symm.trans hv1⟩
  · rintro ⟨o2, ho2, hv2⟩
    rcases hc.2 o2 ho2 with ⟨o1, ho1, hr⟩
    exact ⟨o1, ho1, hr.1.trans hv2⟩

/-- Forward direction (`→`): `LocalObsEquivIn` implies `StdCtxEquivIn`. -/
theorem localObsEquivIn_imp_stdCtxEquivIn {reg : Registry} (hreg : RegistryNoSpoofedUnknown reg)
    {baseUri : String} {spec : Specification} {scope : DynamicScope} {s1 s2 : Schema}
    (h : LocalObsEquivIn reg baseUri spec scope s1 s2) :
    StdCtxEquivIn reg baseUri spec scope s1 s2 := by
  intro C hnoId hnsu v hwf
  have hc := LocalObsEquivIn.congr_ctx hreg C hnoId hnsu h v hwf
  constructor
  · rintro ⟨o1, ho1, hv1⟩
    rcases hc.1 o1 ho1 with ⟨o2, ho2, hr⟩
    exact ⟨o2, ho2, hr.1.symm.trans hv1⟩
  · rintro ⟨o2, ho2, hv2⟩
    rcases hc.2 o2 ho2 with ⟨o1, ho1, hr⟩
    exact ⟨o1, ho1, hr.1.trans hv2⟩

/-- Forward direction (`→`): `LocalObsEquiv` implies `StdCtxEquiv`. -/
theorem localObsEquiv_imp_stdCtxEquiv {spec : Specification} {s1 s2 : Schema}
    (h : LocalObsEquiv spec s1 s2) :
    StdCtxEquiv spec s1 s2 := by
  intro reg hreg baseUri scope C hnd hnsu v hwf
  have hc := LocalObsEquiv.congr_ctx C hnd hnsu h reg hreg baseUri scope v hwf
  constructor
  · rintro ⟨o1, ho1, hv1⟩
    rcases hc.1 o1 ho1 with ⟨o2, ho2, hr⟩
    exact ⟨o2, ho2, hr.1.symm.trans hv1⟩
  · rintro ⟨o2, ho2, hv2⟩
    rcases hc.2 o2 ho2 with ⟨o1, ho1, hr⟩
    exact ⟨o1, ho1, hr.1.trans hv2⟩

/-! ### Part 5: Separating Contexts, Completeness (`←`), and Headline Full Abstraction (`↔`) -/

private theorem evaluatesTo_sameSemCtx_kws (reg : Registry) (c : EvalCtx) (kws : List String)
    (s : Schema) (v : Value) :
    (∀ o, EvaluatesTo reg (c.enterSubschema reg [] s) s v o →
      ∃ o', EvaluatesTo reg (c.enterSubschema reg kws s) s v o' ∧
        o'.valid = o.valid ∧ Annotation.AnnotsEvalEquiv o'.annotations o.annotations) ∧
    (∀ o', EvaluatesTo reg (c.enterSubschema reg kws s) s v o' →
      ∃ o, EvaluatesTo reg (c.enterSubschema reg [] s) s v o ∧
        o.valid = o'.valid ∧ Annotation.AnnotsEvalEquiv o.annotations o'.annotations) := by
  have hs : SameSemCtx (c.enterSubschema reg [] s) (c.enterSubschema reg kws s) :=
    sameSemCtx_enterSubschema_kws reg ⟨rfl, rfl, rfl, rfl⟩ [] kws s
  constructor
  · rintro o ⟨n, hn⟩
    rcases evalFuel_sameSemCtx reg n _ _ s v o hs hn with ⟨o', ho', hv, han⟩
    exact ⟨o', ⟨n, ho'⟩, hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩
  · rintro o' ⟨n, hn⟩
    rcases evalFuel_sameSemCtx reg n _ _ s v o' (sameSemCtx_symm hs) hn with ⟨o, ho, hv, han⟩
    exact ⟨o, ⟨n, ho⟩, hv.symm, Annotation.AnnotsEvalEquiv.symm han⟩

private theorem evalFuel_bool_true (reg : Registry) (n : Nat) (ctx : EvalCtx) (v : Value) :
    evalFuel reg (n + 1) ctx (.bool true) v = .ok (EvalOutcome.pass []) := rfl

private theorem evalFuel_bool_false (reg : Registry) (n : Nat) (ctx : EvalCtx) (v : Value) :
    ∃ e, evalFuel reg (n + 1) ctx (.bool false) v = .ok (EvalOutcome.fail [e]) :=
  ⟨_, rfl⟩

private theorem evalFuel_const_obj (reg : Registry) (n : Nat) (ctx : EvalCtx) (c v : Value)
    (hval : ctx.spec.vocabularies.validation = true) :
    ∃ r, evalFuel reg (n + 1) ctx (.obj { «const» := some c }) v = .ok r ∧
      r.valid = v.eqvB c ∧ r.annotations = [] := by
  have hce : (collectValidationErrors ctx.instanceLocation ctx.schemaLocation
      ctx.spec.vocabularies ({ «const» := some c } : SchemaObj) v).isEmpty = v.eqvB c := by
    rw [collectValidationErrors_isEmpty_iff]
    simp [evalValidationB, hval, optBool, checkConstB]
  have hbody : evalObjBody reg (evalFuel reg n) ctx ({ «const» := some c } : SchemaObj) v =
      .ok { valid := v.eqvB c, annots := [],
            errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation
              ctx.spec.vocabularies ({ «const» := some c } : SchemaObj) v } := by
    let o : SchemaObj := { «const» := some c }
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs6 : ∀ a, evalNotStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) ctx o v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    change evalObjBody reg (evalFuel reg n) ctx o v = _
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15,
      hs16, hs17, StepResult.bind]
    rfl
  have hdir : collectDirectAnnotations ctx ({ «const» := some c } : SchemaObj) v = [] := by
    cases v <;> simp [collectDirectAnnotations]
  refine ⟨if v.eqvB c then EvalOutcome.pass [] else EvalOutcome.fail
      (collectValidationErrors ctx.instanceLocation ctx.schemaLocation
        ctx.spec.vocabularies ({ «const» := some c } : SchemaObj) v), ?_, ?_, ?_⟩
  · rw [evalFuel, evalNode, hbody, hdir]
    simp only [List.append_nil, StepResult.map]
  · cases v.eqvB c <;> rfl
  · cases v.eqvB c <;> rfl

private theorem evalFuel_not_const_obj (reg : Registry) (n : Nat) (ctx : EvalCtx) (c v : Value)
    (happ : ctx.spec.vocabularies.applicator = true)
    (hval : ctx.spec.vocabularies.validation = true) :
    ∃ r, evalFuel reg (n + 2) ctx (.obj { «not» := some (.obj { «const» := some c }) }) v = .ok r ∧
      r.valid = !(v.eqvB c) ∧ r.annotations = [] := by
  let inner : Schema := .obj { «const» := some c }
  let outer : SchemaObj := { «not» := some inner }
  have hspec : (ctx.enterSubschema reg ["not"] inner).spec = ctx.spec := by
    simp [EvalCtx.enterSubschema, inner]
  rcases evalFuel_const_obj reg n (ctx.enterSubschema reg ["not"] inner) c v (hspec ▸ hval) with
    ⟨ri, hri, hriv, _⟩
  have hce : collectValidationErrors ctx.instanceLocation ctx.schemaLocation
      ctx.spec.vocabularies outer v = [] := by
    simp [collectValidationErrors, outer, optErr]
  have hnot : evalNotStep reg (evalFuel reg (n + 1)) ctx outer v
      { valid := true, annots := [], errors := [] } =
      .ok (if ri.valid then
        ({ valid := true, annots := [], errors := [] } : ObjAcc).addError
          { instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
            keyword := "not", message := "instance unexpectedly matched 'not' subschema" }
        else { valid := true, annots := [], errors := [] }) := by
    unfold evalNotStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, outer]
    dsimp only [inner]
    rw [hri]; rfl
  have hbody : evalObjBody reg (evalFuel reg (n + 1)) ctx outer v =
      .ok (if ri.valid then
        ({ valid := true, annots := [], errors := [] } : ObjAcc).addError
          { instanceLocation := ctx.instanceLocation, schemaLocation := ctx.schemaLocation,
            keyword := "not", message := "instance unexpectedly matched 'not' subschema" }
        else { valid := true, annots := [], errors := [] }) := by
    unfold evalObjBody
    dsimp only
    rw [hce]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalDynamicRefStep; split <;> rfl
    have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalAllOfStep; split <;> rfl
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalOneOfStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg (n + 1)) ctx outer v a = .ok a := fun a => by
      unfold evalUnevaluatedPropertiesStep; split <;> rfl
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hnot, hs7, hs8, hs9, hs10, hs11, hs12,
      hs13, hs14, hs15, hs16, hs17, StepResult.bind]
  have hdir : collectDirectAnnotations ctx outer v = [] := by
    cases v <;> simp [collectDirectAnnotations, outer]
  let notErr : ValidationError :=
    { instanceLocation := ctx.instanceLocation,
      schemaLocation := ctx.schemaLocation, keyword := "not",
      message := "instance unexpectedly matched 'not' subschema" }
  refine ⟨if ri.valid then EvalOutcome.fail [notErr] else EvalOutcome.pass [], ?_, ?_, ?_⟩
  · change evalFuel reg (n + 2) ctx (.obj outer) v = _
    rw [evalFuel, evalNode, hbody, hdir]
    cases ri.valid <;> rfl
  · rw [hriv]; cases v.eqvB c <;> rfl
  · cases ri.valid <;> rfl

private theorem lookupField_isSome_of_mem {fs : List (String × Value)} {k : String} {val : Value}
    (h : (k, val) ∈ fs) : (Value.lookupField fs k).isSome = true := by
  induction fs with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [Value.lookupField]
    cases h with
    | head => simp
    | tail _ hmem =>
      by_cases heq : (k' == k) = true
      · simp [heq]
      · simp [heq, ih hmem]

private theorem evaluatesItemAt_prefixItems_ofNat (loc : JsonPointer) (sloc : String) (m idx : Nat) :
    Annotation.evaluatesItemAt
      { instanceLocation := loc, schemaLocation := sloc, keyword := "prefixItems",
        value := .num (Decimal.ofNat m) } loc idx = decide (idx ≤ m) := by
  simp [Annotation.evaluatesItemAt, Decimal.ofNat, Decimal.isIntegerB, Decimal.isIntegerFields,
    Decimal.pow10]

private theorem listNSU_replicate_bool_true (n : Nat) :
    listNSU (List.replicate n (.bool true)) = true := by
  induction n with
  | zero => simp [listNSU]
  | succ k ih =>
    rw [List.replicate_succ, listNSU.eq_def]
    simp [schemaNoSpoofedUnknown, ih]

private theorem assocNSU_map_bool_true (xs : List (String × Value)) :
    assocNSU (xs.map fun p => (p.1, Schema.bool true)) = true := by
  induction xs with
  | nil => simp [assocNSU]
  | cons _ rest ih =>
    rw [List.map_cons, assocNSU.eq_def]
    simp [schemaNoSpoofedUnknown, ih]

private theorem foldStep_properties_bool_true (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (fs : List (String × Value)) (props : List (String × Value))
    (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError) :
    ∃ ks1,
      foldStep (fun (ok, ks, an, er) (pk, sub) =>
        match Value.lookupField fs pk with
        | none => .ok (ok, ks, an, er)
        | some val =>
          let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc (ctx.instanceLocation.push pk)
          (evalFuel reg (n + 1) subCtx sub val).map fun res =>
            if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er)
            else (false, ks ++ [pk], an, er ++ res.errors))
        (ok0, ks0, an0, er0) (props.map fun p => (p.1, Schema.bool true)) =
        .ok (ok0, ks1, an0, er0) ∧
      (∀ k, k ∈ ks1 ↔ k ∈ ks0 ∨ (∃ val, (k, val) ∈ props) ∧ (Value.lookupField fs k).isSome = true) := by
  induction props generalizing ks0 with
  | nil => exact ⟨ks0, rfl, by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨pk, pv⟩
    simp only [List.map_cons, foldStep]
    cases hlu : Value.lookupField fs pk with
    | none =>
      simp only [StepResult.bind]
      rcases ih ks0 with ⟨ks1, hf, hmem⟩
      refine ⟨ks1, hf, fun k => ?_⟩
      rw [hmem]; constructor
      · rintro (h0 | ⟨⟨v', hv'⟩, hsome⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨⟨v', List.mem_cons_of_mem _ hv'⟩, hsome⟩
      · rintro (h0 | ⟨⟨v', hv'⟩, hsome⟩)
        · exact Or.inl h0
        · cases hv' with
          | head => simp [hlu] at hsome
          | tail _ htl => exact Or.inr ⟨⟨v', htl⟩, hsome⟩
    | some val =>
      simp only [evalFuel_bool_true, EvalOutcome.pass, StepResult.map, ↓reduceIte,
        List.append_nil, StepResult.bind]
      rcases ih (ks0 ++ [pk]) with ⟨ks1, hf, hmem⟩
      refine ⟨ks1, hf, fun k => ?_⟩
      rw [hmem]; simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h0 | rfl) | ⟨⟨v', hv'⟩, hsome⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨⟨pv, List.mem_cons_self⟩, by simp [hlu]⟩
        · exact Or.inr ⟨⟨v', List.mem_cons_of_mem _ hv'⟩, hsome⟩
      · rintro (h0 | ⟨⟨v', hv'⟩, hsome⟩)
        · exact Or.inl (Or.inl h0)
        · cases hv' with
          | head => exact Or.inl (Or.inr rfl)
          | tail _ htl => exact Or.inr ⟨⟨v', htl⟩, hsome⟩

private theorem foldStepIdx_prefixItems_replicate_true (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (xs : List Value) (start count : Nat) (hbound : start + count ≤ xs.length)
    (ok0 : Bool) (m0 : Option Nat) (an0 : List Annotation) (er0 : List ValidationError) :
    foldStepIdx (fun (ok, mIdx, an, er) i sub =>
      match xs[i]? with
      | none => .ok (ok, mIdx, an, er)
      | some item =>
        let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)
        (evalFuel reg (n + 1) subCtx sub item).map fun res =>
          if res.valid then (ok, some i, an ++ res.annotations, er)
          else (false, some i, an, er ++ res.errors))
      start (ok0, m0, an0, er0) (List.replicate count (Schema.bool true)) =
      .ok (ok0, if count = 0 then m0 else some (start + count - 1), an0, er0) := by
  induction count generalizing start m0 with
  | zero => simp [List.replicate, foldStepIdx]
  | succ c ih =>
    simp only [List.replicate_succ, foldStepIdx]
    have hlt : start < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    simp only [evalFuel_bool_true, EvalOutcome.pass, StepResult.map, ↓reduceIte,
      List.append_nil, StepResult.bind]
    erw [ih (start + 1) (by omega) (some start)]
    cases c with
    | zero => simp
    | succ c' => simp [show start + 1 + (c' + 1) - 1 = start + (c' + 1 + 1) - 1 by omega]

private theorem foldStepIdx_contains_not_const (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (target : Value) (ys : List Value) (start : Nat) (idxs0 : List Nat) (an0 : List Annotation)
    (happ : ctx.spec.vocabularies.applicator = true)
    (hval : ctx.spec.vocabularies.validation = true) :
    ∃ idxs1,
      foldStepIdx (fun (idxs, an) i item =>
        let subCtx := (ctx.enterSubschema reg ["contains"]
          (.obj { «not» := some (.obj { «const» := some target }) })).withInstanceLoc (ctx.instanceLocation.pushIndex i)
        (evalFuel reg (n + 2) subCtx (.obj { «not» := some (.obj { «const» := some target }) }) item).map fun res =>
          if res.valid then (idxs ++ [i], an ++ res.annotations) else (idxs, an))
        start (idxs0, an0) ys = .ok (idxs1, an0) ∧
      (∀ j, j ∈ idxs1 ↔ j ∈ idxs0 ∨
        ∃ (d : Nat) (hd : d < ys.length), j = start + d ∧ ys[d].eqvB target = false) := by
  induction ys generalizing start idxs0 with
  | nil => exact ⟨idxs0, rfl, by simp⟩
  | cons y rest ih =>
    simp only [foldStepIdx]
    let subCtx := (ctx.enterSubschema reg ["contains"]
        (.obj { «not» := some (.obj { «const» := some target }) })).withInstanceLoc
        (ctx.instanceLocation.pushIndex start)
    have hsp : subCtx.spec = ctx.spec := by
      simp [subCtx, EvalCtx.withInstanceLoc, EvalCtx.enterSubschema]
    rcases evalFuel_not_const_obj reg n subCtx target y (hsp ▸ happ) (hsp ▸ hval) with ⟨r, hr, hrv, hran⟩
    change ∃ idxs1, ((evalFuel reg (n + 2) subCtx _ y).map _).bind _ = _ ∧ _
    rw [hr]; simp only [StepResult.map, StepResult.bind, hrv, hran, List.append_nil]
    cases heq : y.eqvB target with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases ih (start + 1) idxs0 with ⟨idxs1, hf, hmem⟩
      refine ⟨idxs1, hf, fun j => ?_⟩
      rw [hmem]; constructor
      · rintro (h0 | ⟨d, hd, rfl, hne⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨d + 1, by simp; omega, by omega, by simpa using hne⟩
      · rintro (h0 | ⟨d, hd, rfl, hne⟩)
        · exact Or.inl h0
        · cases d with
          | zero => simp [heq] at hne
          | succ d' => exact Or.inr ⟨d', by simp at hd; omega, by omega, by simpa using hne⟩
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rcases ih (start + 1) (idxs0 ++ [start]) with ⟨idxs1, hf, hmem⟩
      refine ⟨idxs1, hf, fun j => ?_⟩
      rw [hmem]; simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h0 | rfl) | ⟨d, hd, rfl, hne⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨0, by simp, by omega, by simpa using heq⟩
        · exact Or.inr ⟨d + 1, by simp; omega, by omega, by simpa using hne⟩
      · rintro (h0 | ⟨d, hd, rfl, hne⟩)
        · exact Or.inl (Or.inl h0)
        · cases d with
          | zero => exact Or.inl (Or.inr (by omega))
          | succ d' => exact Or.inr ⟨d', by simp at hd; omega, by omega, by simpa using hne⟩

private theorem foldStepIdx_unevalItems_false (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (priorAnnots : List Annotation) (ys : List Value) (start : Nat)
    (ok0 app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError) :
    ∃ ok1 app1 er1,
      foldStepIdx (fun (ok, app, an, er) i item =>
        if Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation i then .ok (ok, app, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] (.bool false)).withInstanceLoc (ctx.instanceLocation.pushIndex i)
          (evalFuel reg (n + 1) subCtx (.bool false) item).map fun res =>
            if res.valid then (ok, true, an ++ res.annotations, er)
            else (false, true, an, er ++ res.errors))
        start (ok0, app0, an0, er0) ys = .ok (ok1, app1, an0, er1) ∧
      (ok1 = true ↔ ok0 = true ∧ ∀ (d : Nat), d < ys.length →
        Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation (start + d) = true) := by
  induction ys generalizing start ok0 app0 er0 with
  | nil => exact ⟨ok0, app0, er0, rfl, by simp⟩
  | cons y rest ih =>
    simp only [foldStepIdx]
    cases hev : Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation start with
    | true =>
      simp only [↓reduceIte, StepResult.bind]
      rcases ih (start + 1) ok0 app0 er0 with ⟨ok1, app1, er1, hf, hok⟩
      refine ⟨ok1, app1, er1, hf, ?_⟩
      rw [hok]; constructor
      · rintro ⟨h0, hrest⟩; refine ⟨h0, fun d hd => ?_⟩
        cases d with
        | zero => simpa using hev
        | succ d' =>
          have := hrest d' (by simp at hd; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d'] using this
      · rintro ⟨h0, hall⟩; refine ⟨h0, fun d' hd' => ?_⟩
        have := hall (d' + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d'] using this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases evalFuel_bool_false reg n _ y with ⟨e, he⟩
      rw [he]; simp only [EvalOutcome.fail, StepResult.map, Bool.false_eq_true, ↓reduceIte, StepResult.bind]
      rcases ih (start + 1) false true (er0 ++ [e]) with ⟨ok1, app1, er1, hf, hok⟩
      refine ⟨ok1, app1, er1, hf, ?_⟩
      rw [hok]; simp only [Bool.false_eq_true, false_and, false_iff]
      rintro ⟨_, hall⟩
      have h0 := hall 0 (by simp)
      simp [hev] at h0

private theorem foldStep_unevalProps_false (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (priorAnnots : List Annotation) (entries : List (String × Value))
    (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError) :
    ∃ ok1 ks1 er1,
      foldStep (fun (ok, ks, an, er) (k, val) =>
        if Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation k then .ok (ok, ks, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] (.bool false)).withInstanceLoc (ctx.instanceLocation.push k)
          (evalFuel reg (n + 1) subCtx (.bool false) val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors))
        (ok0, ks0, an0, er0) entries = .ok (ok1, ks1, an0, er1) ∧
      (ok1 = true ↔ ok0 = true ∧ ∀ kv ∈ entries,
        Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation kv.1 = true) := by
  induction entries generalizing ok0 ks0 er0 with
  | nil => exact ⟨ok0, ks0, er0, rfl, by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    simp only [foldStep]
    cases hev : Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation k with
    | true =>
      simp only [↓reduceIte, StepResult.bind]
      rcases ih ok0 ks0 er0 with ⟨ok1, ks1, er1, hf, hok⟩
      refine ⟨ok1, ks1, er1, hf, ?_⟩
      rw [hok]; constructor
      · rintro ⟨h0, hrest⟩; refine ⟨h0, fun p hp => ?_⟩
        cases hp with
        | head => exact hev
        | tail _ htl => exact hrest p htl
      · rintro ⟨h0, hall⟩; exact ⟨h0, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases evalFuel_bool_false reg n _ val with ⟨e, he⟩
      rw [he]; simp only [EvalOutcome.fail, StepResult.map, Bool.false_eq_true, ↓reduceIte, StepResult.bind]
      rcases ih false (ks0 ++ [k]) (er0 ++ [e]) with ⟨ok1, ks1, er1, hf, hok⟩
      refine ⟨ok1, ks1, er1, hf, ?_⟩
      rw [hok]; simp only [Bool.false_eq_true, false_and, false_iff]
      rintro ⟨_, hall⟩
      have h0 := hall (k, val) List.mem_cons_self
      simp [hev] at h0

/-! #### Separating Context 1: `notCtx` (Separates `valid = false` from Divergence) -/

/-- Separating context `{"not": □}` — separates falsification (`valid = false`) from divergence,
yielding co-termination without any termination assumption. -/
def notCtx : SchemaCtx := .frame (.«not» {}) .hole

theorem notCtx_noId : notCtx.noId = true := rfl
theorem notCtx_noDialectSwitch : notCtx.noDialectSwitch = true := rfl
theorem notCtx_noSpoofedUnknown : notCtx.noSpoofedUnknown = true := rfl

theorem validates_notCtx_iff (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope) (happ : spec.vocabularies.applicator = true)
    (s : Schema) (v : Value) :
    Validates reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] (notCtx.plug s)) (notCtx.plug s) v ↔
      ∃ o, EvaluatesTo reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s) s v o ∧ o.valid = false := by
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  change Validates reg (c.enterSubschema reg [] (notCtx.plug s)) (notCtx.plug s) v ↔
    ∃ o, EvaluatesTo reg (c.enterSubschema reg [] s) s v o ∧ o.valid = false
  have hctx : c.enterSubschema reg [] (notCtx.plug s) = c :=
    enterSubschema_of_noRootId_fa reg c _ rfl
  rw [hctx]
  have hbody_eq : ∀ n,
      evalObjBody reg (evalFuel reg n) c ({ «not» := some s } : SchemaObj) v =
        (evalFuel reg n (c.enterSubschema reg ["not"] s) s v).map fun res =>
          if res.valid then
            ({ valid := true, annots := [], errors := [] } : ObjAcc).addError
              { instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
                keyword := "not", message := "instance unexpectedly matched 'not' subschema" }
          else { valid := true, annots := [], errors := [] } := by
    intro n
    let o : SchemaObj := { «not» := some s }
    have hce : collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies o v = [] := by
      simp [collectValidationErrors, o, optErr]
    have hnot : evalNotStep reg (evalFuel reg n) c o v { valid := true, annots := [], errors := [] } =
        (evalFuel reg n (c.enterSubschema reg ["not"] s) s v).map fun res =>
          if res.valid then
            ({ valid := true, annots := [], errors := [] } : ObjAcc).addError
              { instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
                keyword := "not", message := "instance unexpectedly matched 'not' subschema" }
          else { valid := true, annots := [], errors := [] } := by
      unfold evalNotStep; simp only [c, mkScopeCtx, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, o]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n) c o v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    change evalObjBody reg (evalFuel reg n) c o v = _
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hnot, StepResult.bind]
    cases evalFuel reg n (c.enterSubschema reg ["not"] s) s v with
    | err _ => rfl
    | outOfFuel => rfl
    | ok res =>
      simp only [StepResult.map, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17]
  constructor
  · rintro ⟨out, ⟨n, hn⟩, hvalid⟩
    cases n with
    | zero => cases hn
    | succ k =>
      simp only [notCtx, SchemaCtx.plug, ObjFrame.plug, evalFuel, evalNode, hbody_eq k] at hn
      rcases stepResult_map_ok_fa hn with ⟨acc, hacc, rfl⟩
      rcases stepResult_map_ok_fa hacc with ⟨r, hr, rfl⟩
      have hrf : r.valid = false := by
        cases hrv : r.valid with
        | false => rfl
        | true => simp [hrv, ObjAcc.addError, EvalOutcome.fail] at hvalid
      rcases (evaluatesTo_sameSemCtx_kws reg c ["not"] s v).2 r ⟨k, hr⟩ with ⟨o, ho, hvo, _⟩
      exact ⟨o, ho, hvo.trans hrf⟩
  · rintro ⟨o, ho, hof⟩
    rcases (evaluatesTo_sameSemCtx_kws reg c ["not"] s v).1 o ho with ⟨r, ⟨k, hk⟩, hvr, _⟩
    have hrf : r.valid = false := hvr.trans hof
    refine ⟨EvalOutcome.pass ([] ++ collectDirectAnnotations c ({ «not» := some s } : SchemaObj) v),
      ⟨k + 1, ?_⟩, rfl⟩
    simp only [notCtx, SchemaCtx.plug, ObjFrame.plug, evalFuel, evalNode, hbody_eq k, hk,
      StepResult.map, hrf, Bool.false_eq_true, ↓reduceIte]

/-! #### Separating Context 2: `sepPropCtx` (Separates Root Property Evaluation `isPropEvaluatedAt`) -/

/-- Standard separating context probing whether key `k` of object `fs` is marked evaluated by the
hole schema: marks every other key in `fs` via `properties`, then rejects any remaining
unevaluated key via `unevaluatedProperties: false`. -/
def sepPropCtx (fs : List (String × Value)) (k : String) : SchemaCtx :=
  .frame (.allOf
    { properties := some ((fs.filter fun p => p.1 != k).map fun p => (p.1, .bool true)),
      unevaluatedProperties := some (.bool false) }
    [] []) .hole

theorem sepPropCtx_noId (fs : List (String × Value)) (k : String) :
    (sepPropCtx fs k).noId = true := rfl

theorem sepPropCtx_noDialectSwitch (fs : List (String × Value)) (k : String) :
    (sepPropCtx fs k).noDialectSwitch = true := rfl

theorem sepPropCtx_noSpoofedUnknown (fs : List (String × Value)) (k : String) :
    (sepPropCtx fs k).noSpoofedUnknown = true := by
  simp [sepPropCtx, SchemaCtx.noSpoofedUnknown, ObjFrame.noSpoofedUnknown,
    schemaNoSpoofedUnknown.eq_def, objNoSpoofedUnknown_unfold, ObjFrame.plug,
    objUnknownClean, optListNSU, listNSU.eq_def, optNSU, optAssocNSU,
    assocNSU_map_bool_true]

theorem validates_sepPropCtx_iff (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope)
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (fs : List (String × Value)) (k : String) (hk : ∃ val, (k, val) ∈ fs)
    (s : Schema) (o : EvalOutcome)
    (heval : EvaluatesTo reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s) s (.obj fs) o)
    (hvalO : o.valid = true) :
    Validates reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] ((sepPropCtx fs k).plug s))
      ((sepPropCtx fs k).plug s) (.obj fs) ↔
      Annotation.isPropEvaluatedAt o.annotations JsonPointer.empty k = true := by
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  change Validates reg (c.enterSubschema reg [] ((sepPropCtx fs k).plug s)) ((sepPropCtx fs k).plug s) (.obj fs) ↔ _
  have hctx : c.enterSubschema reg [] ((sepPropCtx fs k).plug s) = c :=
    enterSubschema_of_noRootId_fa reg c _ rfl
  rw [hctx]
  rcases (evaluatesTo_sameSemCtx_kws reg c ["allOf", toString (0 : Nat)] s (.obj fs)).1 o heval with
    ⟨r0, ⟨n0, hn0⟩, hvr0, han0⟩
  have hr0v : r0.valid = true := hvr0.trans hvalO
  let otherFs := fs.filter fun p => p.1 != k
  let objS : SchemaObj :=
    { allOf := some [s],
      properties := some (otherFs.map fun p => (p.1, .bool true)),
      unevaluatedProperties := some (.bool false) }
  have hplug : (sepPropCtx fs k).plug s = .obj objS := rfl
  rw [hplug]
  -- Evaluate `objS` at fuel `n0 + 2`!
  have hn0' : evalFuel reg (n0 + 1) (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) s (.obj fs) = .ok r0 :=
    evalFuel_mono_ok reg (Nat.le_succ n0) _ _ _ hn0
  rcases foldStep_properties_bool_true reg n0 c fs otherFs true [] [] [] with ⟨ksP, hpropsF, hksP⟩
  let propAnnot : Annotation :=
    { instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
      keyword := "properties", value := .arr (ksP.map Value.str) }
  let ann12 : List Annotation := r0.annotations ++ [propAnnot]
  have hpropAnnot_eval : ∀ p, Annotation.evaluatesPropAt propAnnot JsonPointer.empty p = true ↔ p ∈ ksP := by
    intro p
    simp only [Annotation.evaluatesPropAt, propAnnot, c, mkScopeCtx, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨s', hs', rfl⟩, heq⟩; simp only [beq_iff_eq] at heq; exact heq ▸ hs'
    · intro hp; exact ⟨.str p, ⟨p, hp, rfl⟩, by simp⟩
  have hann12_iff : ∀ kv ∈ fs,
      Annotation.isPropEvaluatedAt ann12 JsonPointer.empty kv.1 = true ↔
        (kv.1 ≠ k ∨ Annotation.isPropEvaluatedAt o.annotations JsonPointer.empty k = true) := by
    intro kv hkv
    rw [show ann12 = r0.annotations ++ [propAnnot] from rfl,
        Annotation.isPropEvaluatedAt_append, Bool.or_eq_true]
    have hpa : Annotation.isPropEvaluatedAt [propAnnot] JsonPointer.empty kv.1 =
        Annotation.evaluatesPropAt propAnnot JsonPointer.empty kv.1 := by
      simp [Annotation.isPropEvaluatedAt]
    rw [hpa, han0.2 JsonPointer.empty kv.1, hpropAnnot_eval]
    by_cases hkeq : kv.1 = k
    · subst hkeq
      have hnot : kv.1 ∉ ksP := by
        rw [hksP]; rintro (h | ⟨⟨val', hval'⟩, _⟩)
        · cases h
        · simp [otherFs] at hval'
      simp [hnot]
    · have hmem : kv.1 ∈ ksP := by
        rw [hksP]; right
        refine ⟨⟨kv.2, ?_⟩, lookupField_isSome_of_mem hkv⟩
        simp only [otherFs, List.mem_filter, bne_iff_ne]
        exact ⟨hkv, hkeq⟩
      simp [hmem, hkeq]
  rcases foldStep_unevalProps_false reg n0 c ann12 fs true [] [] [] with ⟨okU, ksU, erU, hupF, hokU⟩
  have hbody : evalObjBody reg (evalFuel reg (n0 + 1)) c objS (.obj fs) =
      .ok (if okU then
        ({ valid := true, annots := ann12, errors := [] } : ObjAcc).addAnnots
          [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
             keyword := "unevaluatedProperties", value := .arr (ksU.map Value.str) }]
        else { valid := false, annots := ann12, errors := erU }) := by
    have hce : collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies objS (.obj fs) = [] := by
      simp [collectValidationErrors, objS, optErr]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hcap : c.spec.vocabularies.applicator = true := happ
    have hs3 : evalAllOfStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) { valid := true, annots := [], errors := [] } =
        .ok { valid := true, annots := r0.annotations, errors := [] } := by
      unfold evalAllOfStep
      simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS,
        foldStepIdx, hn0', StepResult.map, StepResult.bind, hr0v, List.nil_append, ObjAcc.addAnnots]
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs6 : ∀ a, evalNotStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : evalPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs)
        { valid := true, annots := r0.annotations, errors := [] } =
        .ok { valid := true, annots := ann12, errors := [] } := by
      unfold evalPropertiesStep
      simp only [c, mkScopeCtx, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [hpropsF]
      simp [StepResult.map, ObjAcc.addAnnots, ann12, propAnnot, c, mkScopeCtx]
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs) a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : evalUnevaluatedPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.obj fs)
        { valid := true, annots := ann12, errors := [] } =
        .ok (if okU then
          ({ valid := true, annots := ann12, errors := [] } : ObjAcc).addAnnots
            [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
               keyword := "unevaluatedProperties", value := .arr (ksU.map Value.str) }]
          else { valid := false, annots := ann12, errors := erU }) := by
      unfold evalUnevaluatedPropertiesStep
      simp only [c, mkScopeCtx, hunev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [hupF]
      simp [StepResult.map, ObjAcc.addAnnots]
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
      hs13, hs14, hs15, hs16, hs17, StepResult.bind]
  have hevalOuter : EvaluatesTo reg c (.obj objS) (.obj fs)
      (if okU then
        EvalOutcome.pass (((({ valid := true, annots := ann12, errors := [] } : ObjAcc).addAnnots
          [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
             keyword := "unevaluatedProperties", value := .arr (ksU.map Value.str) }]).annots) ++
          collectDirectAnnotations c objS (.obj fs))
       else EvalOutcome.fail erU) := by
    refine ⟨n0 + 2, ?_⟩
    rw [evalFuel, evalNode, hbody]
    cases okU <;> rfl
  have hvalid_iff : Validates reg c (.obj objS) (.obj fs) ↔ okU = true := by
    constructor
    · rintro ⟨out, hout, hv⟩
      have heq := evaluatesTo_det hout hevalOuter
      subst heq; cases okU <;> simp_all [EvalOutcome.pass, EvalOutcome.fail]
    · intro hok; refine ⟨_, hevalOuter, by simp [hok, EvalOutcome.pass]⟩
  rw [hvalid_iff, hokU]
  simp only [true_and, c, mkScopeCtx]
  constructor
  · intro hall
    rcases hk with ⟨val, hvalmem⟩
    have h := (hann12_iff (k, val) hvalmem).mp (hall (k, val) hvalmem)
    rcases h with hne | hev
    · exact absurd rfl hne
    · exact hev
  · intro hev kv hkv
    exact (hann12_iff kv hkv).mpr (Or.inr hev)

/-! #### Separating Context 3: `sepItemExactCtx` (Unrestricted Exact Array-Index Probe) -/

/-- Unrestricted separating context probing whether array index `i` of `xs` is marked evaluated by
the hole schema: adds a sibling schema spoofing `"contains": [j | j ≠ i]` via `SchemaObj.unknown`,
then rejects any remaining unevaluated index via `unevaluatedItems: false`. -/
def sepItemExactCtx (xs : List Value) (i : Nat) : SchemaCtx :=
  .frame (.allOf
    { unevaluatedItems := some (.bool false) }
    []
    [.obj { unknown := [("contains", .arr (((List.range xs.length).filter (· != i)).map fun j => .num (Decimal.ofNat j)))] }])
    .hole

theorem sepItemExactCtx_noId (xs : List Value) (i : Nat) :
    (sepItemExactCtx xs i).noId = true := rfl

theorem sepItemExactCtx_noDialectSwitch (xs : List Value) (i : Nat) :
    (sepItemExactCtx xs i).noDialectSwitch = true := rfl

theorem validates_sepItemExactCtx_iff (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope)
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (xs : List Value) (i : Nat) (hi : i < xs.length)
    (s : Schema) (o : EvalOutcome)
    (heval : EvaluatesTo reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s) s (.arr xs) o)
    (hvalO : o.valid = true) :
    Validates reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] ((sepItemExactCtx xs i).plug s))
      ((sepItemExactCtx xs i).plug s) (.arr xs) ↔
      Annotation.isItemEvaluatedAt o.annotations JsonPointer.empty i = true := by
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  change Validates reg (c.enterSubschema reg [] ((sepItemExactCtx xs i).plug s)) ((sepItemExactCtx xs i).plug s) (.arr xs) ↔ _
  have hctx : c.enterSubschema reg [] ((sepItemExactCtx xs i).plug s) = c :=
    enterSubschema_of_noRootId_fa reg c _ rfl
  rw [hctx]
  rcases (evaluatesTo_sameSemCtx_kws reg c ["allOf", toString (0 : Nat)] s (.arr xs)).1 o heval with
    ⟨r0, ⟨n0, hn0⟩, hvr0, han0⟩
  have hr0v : r0.valid = true := hvr0.trans hvalO
  let otherIdxs : List Nat := (List.range xs.length).filter (· != i)
  let spoofVal : Value := .arr (otherIdxs.map fun j => .num (Decimal.ofNat j))
  let spoofObj : SchemaObj := { unknown := [("contains", spoofVal)] }
  let objS : SchemaObj :=
    { allOf := some [s, .obj spoofObj],
      unevaluatedItems := some (.bool false) }
  have hplug : (sepItemExactCtx xs i).plug s = .obj objS := rfl
  rw [hplug]
  have hn0' : evalFuel reg (n0 + 1) (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) s (.arr xs) = .ok r0 :=
    evalFuel_mono_ok reg (Nat.le_succ n0) _ _ _ hn0
  -- Evaluate the spoof sibling at fuel `n0 + 1`!
  let cSpoof := c.enterSubschema reg ["allOf", toString (0 + 1)] (.obj spoofObj)
  let spoofAnnot : Annotation :=
    { instanceLocation := cSpoof.instanceLocation, schemaLocation := cSpoof.schemaLocation,
      keyword := "contains", value := spoofVal }
  have hspoofLoc : cSpoof.instanceLocation = JsonPointer.empty :=
    enterSubschema_instanceLocation c reg ["allOf", toString (0 + 1)] (.obj spoofObj)
  have hspoofEval : evalFuel reg (n0 + 1) cSpoof (.obj spoofObj) (.arr xs) =
      .ok (EvalOutcome.pass [spoofAnnot]) := by
    have hbodyS : evalObjBody reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) =
        .ok { valid := true, annots := [], errors := [] } := by
      have hce : collectValidationErrors cSpoof.instanceLocation cSpoof.schemaLocation
          cSpoof.spec.vocabularies spoofObj (.arr xs) = [] := by
        simp [collectValidationErrors, spoofObj, optErr]
      unfold evalObjBody; dsimp only; rw [hce]
      have hs1 : ∀ a, evalRefStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
      have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
      have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
      have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
      have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
      have hs6 : ∀ a, evalNotStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
      have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
      have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
      have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
      have hs10 : ∀ a, evalItemsStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
      have hs11 : ∀ a, evalContainsStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
      have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
      have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
      have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
      have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
      have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
      have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg n0) cSpoof spoofObj (.arr xs) a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
      simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
        hs13, hs14, hs15, hs16, hs17, StepResult.bind]
    have hdirS : collectDirectAnnotations cSpoof spoofObj (.arr xs) = [spoofAnnot] := by
      simp [collectDirectAnnotations, spoofObj, spoofAnnot]
    rw [evalFuel, evalNode, hbodyS, hdirS]
    rfl
  let ann3 : List Annotation := r0.annotations ++ [spoofAnnot]
  have hspoof_eval : ∀ j, j < xs.length →
      (Annotation.evaluatesItemAt spoofAnnot JsonPointer.empty j = true ↔ j ≠ i) := by
    intro j hj
    simp only [Annotation.evaluatesItemAt, spoofAnnot, hspoofLoc, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, spoofVal, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hbeq⟩
      rw [decimal_beqFast_ofNat_iff] at hbeq; subst hbeq
      simp [otherIdxs] at hm; exact hm.2
    · intro hne
      refine ⟨.num (Decimal.ofNat j), ⟨j, ?_, rfl⟩, (decimal_beqFast_ofNat_iff j j).mpr rfl⟩
      simp [otherIdxs, hj, hne]
  have hann3_iff : ∀ j, j < xs.length →
      (Annotation.isItemEvaluatedAt ann3 JsonPointer.empty j = true ↔
        (j ≠ i ∨ Annotation.isItemEvaluatedAt o.annotations JsonPointer.empty i = true)) := by
    intro j hj
    rw [show ann3 = r0.annotations ++ [spoofAnnot] from rfl,
        Annotation.isItemEvaluatedAt_append, Bool.or_eq_true]
    have hsa : Annotation.isItemEvaluatedAt [spoofAnnot] JsonPointer.empty j =
        Annotation.evaluatesItemAt spoofAnnot JsonPointer.empty j := by
      simp [Annotation.isItemEvaluatedAt]
    rw [hsa, han0.1 JsonPointer.empty j, hspoof_eval j hj]
    by_cases hjeq : j = i
    · subst hjeq; simp
    · simp [hjeq]
  rcases foldStepIdx_unevalItems_false reg n0 c ann3 xs 0 true false [] [] with
    ⟨okU, appU, erU, huiF, hokU⟩
  have hbody : evalObjBody reg (evalFuel reg (n0 + 1)) c objS (.arr xs) =
      .ok (if okU then
        if appU then
          ({ valid := true, annots := ann3, errors := [] } : ObjAcc).addAnnots
            [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
               keyword := "unevaluatedItems", value := .bool true }]
        else { valid := true, annots := ann3, errors := [] }
        else { valid := false, annots := ann3, errors := erU }) := by
    have hce : collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies objS (.arr xs) = [] := by
      simp [collectValidationErrors, objS, optErr]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hcap : c.spec.vocabularies.applicator = true := happ
    have hs3 : evalAllOfStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) { valid := true, annots := [], errors := [] } =
        .ok { valid := true, annots := ann3, errors := [] } := by
      unfold evalAllOfStep
      dsimp only [cSpoof] at hspoofEval
      simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS,
        foldStepIdx, hn0', hspoofEval, EvalOutcome.pass, StepResult.map,
        StepResult.bind, hr0v, List.nil_append, ObjAcc.addAnnots, ann3]
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs6 : ∀ a, evalNotStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : evalUnevaluatedItemsStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs)
        { valid := true, annots := ann3, errors := [] } =
        .ok (if okU then
          if appU then
            ({ valid := true, annots := ann3, errors := [] } : ObjAcc).addAnnots
              [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
                 keyword := "unevaluatedItems", value := .bool true }]
          else { valid := true, annots := ann3, errors := [] }
          else { valid := false, annots := ann3, errors := erU }) := by
      unfold evalUnevaluatedItemsStep
      simp only [c, mkScopeCtx, hunev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [huiF]
      simp [StepResult.map, ObjAcc.addAnnots]
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg (n0 + 1)) c objS (.arr xs) a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
      hs13, hs14, hs15, hs16, hs17, StepResult.bind]
  have hevalOuter : ∃ out, EvaluatesTo reg c (.obj objS) (.arr xs) out ∧ out.valid = okU := by
    refine ⟨_, ⟨n0 + 2, by rw [evalFuel, evalNode, hbody]; rfl⟩, ?_⟩
    cases okU <;> cases appU <;> rfl
  rcases hevalOuter with ⟨out, hout, houtv⟩
  have hvalid_iff : Validates reg c (.obj objS) (.arr xs) ↔ okU = true := by
    constructor
    · rintro ⟨out', hout', hv⟩
      have heq := evaluatesTo_det hout' hout; subst heq; exact houtv.symm.trans hv
    · intro hok; exact ⟨out, hout, houtv.trans hok⟩
  rw [hvalid_iff, hokU]
  simp only [true_and, Nat.zero_add, c, mkScopeCtx]
  constructor
  · intro hall
    rcases (hann3_iff i hi).mp (hall i hi) with hne | hev
    · exact absurd rfl hne
    · exact hev
  · intro hev j hj
    exact (hann3_iff j hj).mpr (Or.inr hev)

/-! #### Separating Context 4: `sepItemStdCtx` (Standard `CoversEqvSuffix` Array Probe) -/

/-- Standard (`NoSpoofedUnknown`) separating context probing `CoversEqvSuffix` at index `i` of
array `xs`: marks indices `< i` via `prefixItems`, marks indices with elements non-equivalent to
`xs[i]` via `contains: { not: { const: xs[i] } }` (with `minContains: 0`), then rejects any
remaining unevaluated index via `unevaluatedItems: false`. -/
def sepItemStdCtx (xs : List Value) (i : Nat) (hi : i < xs.length) : SchemaCtx :=
  .frame (.allOf
    { prefixItems := some (List.replicate i (.bool true)),
      contains := some (.obj { «not» := some (.obj { «const» := some xs[i] }) }),
      minContains := some 0,
      unevaluatedItems := some (.bool false) }
    [] []) .hole

theorem sepItemStdCtx_noId (xs : List Value) (i : Nat) (hi : i < xs.length) :
    (sepItemStdCtx xs i hi).noId = true := rfl

theorem sepItemStdCtx_noDialectSwitch (xs : List Value) (i : Nat) (hi : i < xs.length) :
    (sepItemStdCtx xs i hi).noDialectSwitch = true := rfl

theorem sepItemStdCtx_noSpoofedUnknown (xs : List Value) (i : Nat) (hi : i < xs.length) :
    (sepItemStdCtx xs i hi).noSpoofedUnknown = true := by
  simp only [sepItemStdCtx, SchemaCtx.noSpoofedUnknown, ObjFrame.noSpoofedUnknown,
    schemaNoSpoofedUnknown.eq_def, objNoSpoofedUnknown_unfold, ObjFrame.plug,
    objUnknownClean, optListNSU, optNSU, optAssocNSU,
    listNSU_replicate_bool_true, List.all_nil, List.nil_append, Bool.and_true]
  rfl

theorem validates_sepItemStdCtx_iff (reg : Registry) (baseUri : String) (spec : Specification)
    (scope : DynamicScope)
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (hval : spec.vocabularies.validation = true)
    (xs : List Value) (i : Nat) (hi : i < xs.length)
    (s : Schema) (o : EvalOutcome)
    (heval : EvaluatesTo reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s) s (.arr xs) o)
    (hvalO : o.valid = true) :
    Validates reg ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] ((sepItemStdCtx xs i hi).plug s))
      ((sepItemStdCtx xs i hi).plug s) (.arr xs) ↔
      CoversEqvSuffix o.annotations JsonPointer.empty xs i := by
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  change Validates reg (c.enterSubschema reg [] ((sepItemStdCtx xs i hi).plug s))
    ((sepItemStdCtx xs i hi).plug s) (.arr xs) ↔ _
  have hctx : c.enterSubschema reg [] ((sepItemStdCtx xs i hi).plug s) = c :=
    enterSubschema_of_noRootId_fa reg c _ rfl
  rw [hctx]
  rcases (evaluatesTo_sameSemCtx_kws reg c ["allOf", toString (0 : Nat)] s (.arr xs)).1 o heval with
    ⟨r0, ⟨n0, hn0⟩, hvr0, han0⟩
  have hr0v : r0.valid = true := hvr0.trans hvalO
  let target : Value := xs[i]
  let contS : Schema := .obj { «not» := some (.obj { «const» := some target }) }
  let objS : SchemaObj :=
    { allOf := some [s],
      prefixItems := some (List.replicate i (.bool true)),
      contains := some contS,
      minContains := some 0,
      unevaluatedItems := some (.bool false) }
  have hplug : (sepItemStdCtx xs i hi).plug s = .obj objS := rfl
  rw [hplug]
  -- Evaluate with fuel `n0 + 3` (`n0 + 2` for body, so `not (const target)` has fuel `n0 + 2 ≥ 2`)!
  have hn0' : evalFuel reg (n0 + 2) (c.enterSubschema reg ["allOf", toString (0 : Nat)] s) s (.arr xs) = .ok r0 :=
    evalFuel_mono_ok reg (by omega) _ _ _ hn0
  have hprefF := foldStepIdx_prefixItems_replicate_true reg (n0 + 1) c xs 0 i (by omega) true none [] []
  let prefAnnots : List Annotation :=
    if i = 0 then []
    else [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
            keyword := "prefixItems", value := .num (Decimal.ofNat (i - 1)) }]
  have hpref_eval : ∀ j,
      (Annotation.isItemEvaluatedAt prefAnnots JsonPointer.empty j = true ↔ j < i) := by
    intro j
    cases i with
    | zero => simp [prefAnnots, Annotation.isItemEvaluatedAt]
    | succ i' =>
      simp only [prefAnnots, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
        c, mkScopeCtx, evaluatesItemAt_prefixItems_ofNat, decide_eq_true_eq]
      omega
  rcases foldStepIdx_contains_not_const reg n0 c target xs 0 [] [] happ hval with
    ⟨idxsC, hcontF, hidxsC⟩
  let contAnnot : Annotation :=
    { instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
      keyword := "contains", value := .arr (idxsC.map fun j => .num (Decimal.ofNat j)) }
  have hcont_eval : ∀ (j : Nat) (hj : j < xs.length),
      (Annotation.evaluatesItemAt contAnnot JsonPointer.empty j = true ↔ ¬xs[j].eqv target) := by
    intro j hj
    simp only [Annotation.evaluatesItemAt, contAnnot, c, mkScopeCtx, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hbeq⟩
      rw [decimal_beqFast_ofNat_iff] at hbeq; subst hbeq
      rcases (hidxsC m).mp hm with hnil | ⟨d, hd, hjd, hneq⟩
      · cases hnil
      · simp only [Nat.zero_add] at hjd; subst hjd
        intro heqv
        have ht := (Value.eqvB_iff_eqv xs[m] target).mpr heqv
        rw [ht] at hneq; cases hneq
    · intro hne
      have hbf : xs[j].eqvB target = false := by
        cases h : xs[j].eqvB target
        · rfl
        · exact absurd ((Value.eqvB_iff_eqv xs[j] target).mp h) hne
      refine ⟨.num (Decimal.ofNat j), ⟨j, (hidxsC j).mpr (Or.inr ⟨j, hj, by omega, hbf⟩), rfl⟩,
        (decimal_beqFast_ofNat_iff j j).mpr rfl⟩
  let ann11 : List Annotation := (r0.annotations ++ prefAnnots) ++ [contAnnot]
  have hann11_iff : ∀ (j : Nat) (hj : j < xs.length),
      (Annotation.isItemEvaluatedAt ann11 JsonPointer.empty j = true ↔
        (i ≤ j → xs[j].eqv target → Annotation.isItemEvaluatedAt o.annotations JsonPointer.empty j = true)) := by
    intro j hj
    simp only [ann11, Annotation.isItemEvaluatedAt_append, Bool.or_eq_true]
    have hca : Annotation.isItemEvaluatedAt [contAnnot] JsonPointer.empty j =
        Annotation.evaluatesItemAt contAnnot JsonPointer.empty j := by
      simp [Annotation.isItemEvaluatedAt]
    rw [hca, han0.1 JsonPointer.empty j, hpref_eval j, hcont_eval j hj]
    constructor
    · rintro ((hev | hlt) | hne) hle heqv
      · exact hev
      · omega
      · exact absurd heqv hne
    · intro himp
      by_cases hlt : j < i
      · exact Or.inl (Or.inr hlt)
      · by_cases heqv : xs[j].eqv target
        · exact Or.inl (Or.inl (himp (by omega) heqv))
        · exact Or.inr heqv
  rcases foldStepIdx_unevalItems_false reg (n0 + 1) c ann11 xs 0 true false [] [] with
    ⟨okU, appU, erU, huiF, hokU⟩
  have hbody : evalObjBody reg (evalFuel reg (n0 + 2)) c objS (.arr xs) =
      .ok (if okU then
        if appU then
          ({ valid := true, annots := ann11, errors := [] } : ObjAcc).addAnnots
            [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
               keyword := "unevaluatedItems", value := .bool true }]
        else { valid := true, annots := ann11, errors := [] }
        else { valid := false, annots := ann11, errors := erU }) := by
    have hce : collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies objS (.arr xs) = [] := by
      simp [collectValidationErrors, objS, optErr]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hcap : c.spec.vocabularies.applicator = true := happ
    have hs3 : evalAllOfStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) { valid := true, annots := [], errors := [] } =
        .ok { valid := true, annots := r0.annotations, errors := [] } := by
      unfold evalAllOfStep
      simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS,
        foldStepIdx, hn0', StepResult.map, StepResult.bind, hr0v, List.nil_append, ObjAcc.addAnnots]
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs6 : ∀ a, evalNotStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : evalPrefixItemsStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs)
        { valid := true, annots := r0.annotations, errors := [] } =
        .ok { valid := true, annots := r0.annotations ++ prefAnnots, errors := [] } := by
      unfold evalPrefixItemsStep
      simp only [c, mkScopeCtx, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [hprefF]
      cases i with
      | zero => simp [StepResult.map, ObjAcc.addAnnots, prefAnnots]
      | succ i' =>
        simp [StepResult.map, ObjAcc.addAnnots, prefAnnots, hi, c, mkScopeCtx]
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : evalContainsStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs)
        { valid := true, annots := r0.annotations ++ prefAnnots, errors := [] } =
        .ok { valid := true, annots := ann11, errors := [] } := by
      unfold evalContainsStep
      simp only [c, mkScopeCtx, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [hcontF]
      simp [StepResult.map, hval, ObjAcc.addAnnots, ann11, contAnnot, c, mkScopeCtx]
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : evalUnevaluatedItemsStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs)
        { valid := true, annots := ann11, errors := [] } =
        .ok (if okU then
          if appU then
            ({ valid := true, annots := ann11, errors := [] } : ObjAcc).addAnnots
              [{ instanceLocation := c.instanceLocation, schemaLocation := c.schemaLocation,
                 keyword := "unevaluatedItems", value := .bool true }]
          else { valid := true, annots := ann11, errors := [] }
          else { valid := false, annots := ann11, errors := erU }) := by
      unfold evalUnevaluatedItemsStep
      simp only [c, mkScopeCtx, hunev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, objS]
      erw [huiF]
      simp [StepResult.map, ObjAcc.addAnnots]
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg (n0 + 2)) c objS (.arr xs) a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
      hs13, hs14, hs15, hs16, hs17, StepResult.bind]
  have hevalOuter : ∃ out, EvaluatesTo reg c (.obj objS) (.arr xs) out ∧ out.valid = okU := by
    refine ⟨_, ⟨n0 + 3, by rw [evalFuel, evalNode, hbody]; rfl⟩, ?_⟩
    cases okU <;> cases appU <;> rfl
  rcases hevalOuter with ⟨out, hout, houtv⟩
  have hvalid_iff : Validates reg c (.obj objS) (.arr xs) ↔ okU = true := by
    constructor
    · rintro ⟨out', hout', hv⟩
      have heq := evaluatesTo_det hout' hout; subst heq; exact houtv.symm.trans hv
    · intro hok; exact ⟨out, hout, houtv.trans hok⟩
  rw [hvalid_iff, hokU]
  simp only [true_and, Nat.zero_add, c, mkScopeCtx, CoversEqvSuffix]
  constructor
  · intro hall j hj _ hle heqv
    exact (hann11_iff j hj).mp (hall j hj) hle heqv
  · intro hcov j hj
    exact (hann11_iff j hj).mpr (fun hle heqv => hcov j hj hi hle heqv)

/-! #### Completeness (`←`) & Headline Full Abstraction (`↔`) Theorems -/

/-- Completeness (`←`) for Unrestricted contexts at a fixed scope. -/
theorem unrestrictedCtxEquivIn_imp_localExactObsEquivIn {reg : Registry} {baseUri : String}
    {spec : Specification} {scope : DynamicScope}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    {s1 s2 : Schema}
    (h : UnrestrictedCtxEquivIn reg baseUri spec scope s1 s2) :
    LocalExactObsEquivIn reg baseUri spec scope s1 s2 := by
  intro v
  dsimp only
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  have hone : ∀ {a b : Schema},
      (∀ (C : SchemaCtx), C.noId = true →
        (Validates reg (c.enterSubschema reg [] (C.plug a)) (C.plug a) v ↔
         Validates reg (c.enterSubschema reg [] (C.plug b)) (C.plug b) v)) →
      ∀ o1, EvaluatesTo reg (c.enterSubschema reg [] a) a v o1 →
        ∃ o2, EvaluatesTo reg (c.enterSubschema reg [] b) b v o2 ∧
          LocalOutcomeRel true (c.enterSubschema reg [] a).instanceLocation v o1 o2 := by
    intro a b hab o1 ho1
    have hlocA : (c.enterSubschema reg [] a).instanceLocation = JsonPointer.empty :=
      enterSubschema_instanceLocation c reg [] a
    cases hv1 : o1.valid with
    | false =>
      have hnot := (validates_notCtx_iff reg baseUri spec scope happ a v).mpr ⟨o1, ho1, hv1⟩
      have hnot2 := (hab notCtx notCtx_noId).mp hnot
      rcases (validates_notCtx_iff reg baseUri spec scope happ b v).mp hnot2 with ⟨o2, ho2, hv2⟩
      exact ⟨o2, ho2, hv1.trans hv2.symm, fun ht => by rw [hv1] at ht; cases ht⟩
    | true =>
      have hval1 : Validates reg (c.enterSubschema reg [] a) a v := ⟨o1, ho1, hv1⟩
      rcases (hab .hole rfl).mp hval1 with ⟨o2, ho2, hv2⟩
      refine ⟨o2, ho2, hv1.trans hv2.symm, fun _ => ?_⟩
      rw [hlocA]
      cases v with
      | null | bool _ | num _ | str _ => trivial
      | obj fs =>
        intro k hk
        have hsep := hab (sepPropCtx fs k) (sepPropCtx_noId fs k)
        rw [validates_sepPropCtx_iff reg baseUri spec scope happ hunev fs k hk a o1 ho1 hv1,
            validates_sepPropCtx_iff reg baseUri spec scope happ hunev fs k hk b o2 ho2 hv2] at hsep
        exact Bool.eq_iff_iff.mpr hsep
      | arr xs =>
        intro i hi
        have hsep := hab (sepItemExactCtx xs i) (sepItemExactCtx_noId xs i)
        rw [validates_sepItemExactCtx_iff reg baseUri spec scope happ hunev xs i hi a o1 ho1 hv1,
            validates_sepItemExactCtx_iff reg baseUri spec scope happ hunev xs i hi b o2 ho2 hv2] at hsep
        exact Bool.eq_iff_iff.mpr hsep
  have h12 := hone (fun C hC => by have hv := h C hC v; dsimp only at hv; exact hv)
  have h21 := hone (fun C hC => by have hv := h C hC v; dsimp only at hv; exact hv.symm)
  have hlocEq : (c.enterSubschema reg [] s1).instanceLocation =
                (c.enterSubschema reg [] s2).instanceLocation := by
    rw [enterSubschema_instanceLocation, enterSubschema_instanceLocation]
  exact ⟨h12, fun o2 ho2 =>
    let ⟨o1, ho1, hr⟩ := h21 o2 ho2
    ⟨o1, ho1, by rw [hlocEq]; exact localOutcomeRel_symm hr⟩⟩

/-- **Headline Full Abstraction Theorem 1 (Unrestricted, Fixed Scope)**:
For any specification enabling the applicator and unevaluated vocabularies, contextual equivalence
over all `$id`-free 17-keyword contexts coincides *exactly* with `LocalExactObsEquivIn`. -/
theorem localExactObsEquivIn_iff_unrestrictedCtxEquivIn {reg : Registry} {baseUri : String}
    {spec : Specification} {scope : DynamicScope}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    {s1 s2 : Schema} :
    LocalExactObsEquivIn reg baseUri spec scope s1 s2 ↔
    UnrestrictedCtxEquivIn reg baseUri spec scope s1 s2 :=
  ⟨localExactObsEquivIn_imp_unrestrictedCtxEquivIn,
   unrestrictedCtxEquivIn_imp_localExactObsEquivIn happ hunev⟩

/-- **Headline Full Abstraction Theorem 2 (Unrestricted, Dialect-Scoped)**:
Across all registries, base URIs, dynamic scopes, and dialect-preserving 17-keyword contexts
(including embedded `$id`!), contextual equivalence coincides *exactly* with `LocalExactObsEquiv`. -/
theorem localExactObsEquiv_iff_unrestrictedCtxEquiv {spec : Specification}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    {s1 s2 : Schema} :
    LocalExactObsEquiv spec s1 s2 ↔ UnrestrictedCtxEquiv spec s1 s2 := by
  constructor
  · exact localExactObsEquiv_imp_unrestrictedCtxEquiv
  · intro h reg baseUri scope
    apply unrestrictedCtxEquivIn_imp_localExactObsEquivIn happ hunev
    intro C hnoId v
    exact h reg baseUri scope C (SchemaCtx.noDialectSwitch_of_noId C hnoId) v

/-- Completeness (`←`) for Standard (`NoSpoofedUnknown`) contexts at a fixed scope. -/
theorem stdCtxEquivIn_imp_localObsEquivIn {reg : Registry} {baseUri : String}
    {spec : Specification} {scope : DynamicScope}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (hval : spec.vocabularies.validation = true)
    {s1 s2 : Schema}
    (h : StdCtxEquivIn reg baseUri spec scope s1 s2) :
    LocalObsEquivIn reg baseUri spec scope s1 s2 := by
  intro v hwf
  dsimp only
  let c := mkScopeCtx JsonPointer.empty baseUri spec scope
  have hone : ∀ {a b : Schema},
      (∀ (C : SchemaCtx), C.noId = true → C.noSpoofedUnknown = true →
        (Validates reg (c.enterSubschema reg [] (C.plug a)) (C.plug a) v ↔
         Validates reg (c.enterSubschema reg [] (C.plug b)) (C.plug b) v)) →
      ∀ o1, EvaluatesTo reg (c.enterSubschema reg [] a) a v o1 →
        ∃ o2, EvaluatesTo reg (c.enterSubschema reg [] b) b v o2 ∧
          LocalOutcomeRel false (c.enterSubschema reg [] a).instanceLocation v o1 o2 := by
    intro a b hab o1 ho1
    have hlocA : (c.enterSubschema reg [] a).instanceLocation = JsonPointer.empty :=
      enterSubschema_instanceLocation c reg [] a
    cases hv1 : o1.valid with
    | false =>
      have hnot := (validates_notCtx_iff reg baseUri spec scope happ a v).mpr ⟨o1, ho1, hv1⟩
      have hnot2 := (hab notCtx notCtx_noId notCtx_noSpoofedUnknown).mp hnot
      rcases (validates_notCtx_iff reg baseUri spec scope happ b v).mp hnot2 with ⟨o2, ho2, hv2⟩
      exact ⟨o2, ho2, hv1.trans hv2.symm, fun ht => by rw [hv1] at ht; cases ht⟩
    | true =>
      have hval1 : Validates reg (c.enterSubschema reg [] a) a v := ⟨o1, ho1, hv1⟩
      rcases (hab .hole rfl rfl).mp hval1 with ⟨o2, ho2, hv2⟩
      refine ⟨o2, ho2, hv1.trans hv2.symm, fun _ => ?_⟩
      rw [hlocA]
      cases v with
      | null | bool _ | num _ | str _ => trivial
      | obj fs =>
        intro k hk
        have hsep := hab (sepPropCtx fs k) (sepPropCtx_noId fs k) (sepPropCtx_noSpoofedUnknown fs k)
        rw [validates_sepPropCtx_iff reg baseUri spec scope happ hunev fs k hk a o1 ho1 hv1,
            validates_sepPropCtx_iff reg baseUri spec scope happ hunev fs k hk b o2 ho2 hv2] at hsep
        exact Bool.eq_iff_iff.mpr hsep
      | arr xs =>
        intro i hi
        have hsep := hab (sepItemStdCtx xs i hi) (sepItemStdCtx_noId xs i hi)
          (sepItemStdCtx_noSpoofedUnknown xs i hi)
        rw [validates_sepItemStdCtx_iff reg baseUri spec scope happ hunev hval xs i hi a o1 ho1 hv1,
            validates_sepItemStdCtx_iff reg baseUri spec scope happ hunev hval xs i hi b o2 ho2 hv2] at hsep
        exact hsep
  have h12 := hone (fun C hC hN => by have hv := h C hC hN v hwf; dsimp only at hv; exact hv)
  have h21 := hone (fun C hC hN => by have hv := h C hC hN v hwf; dsimp only at hv; exact hv.symm)
  have hlocEq : (c.enterSubschema reg [] s1).instanceLocation =
                (c.enterSubschema reg [] s2).instanceLocation := by
    rw [enterSubschema_instanceLocation, enterSubschema_instanceLocation]
  exact ⟨h12, fun o2 ho2 =>
    let ⟨o1, ho1, hr⟩ := h21 o2 ho2
    ⟨o1, ho1, by rw [hlocEq]; exact localOutcomeRel_symm hr⟩⟩

/-- **Headline Full Abstraction Theorem 3 (Standard JSON Schema, Fixed Scope)**:
For any standard (`RegistryNoSpoofedUnknown`) registry and specification with applicator,
unevaluated, and validation vocabularies, contextual equivalence over all `$id`-free standard
17-keyword contexts and well-formed JSON values coincides *exactly* with `LocalObsEquivIn`. -/
theorem localObsEquivIn_iff_stdCtxEquivIn {reg : Registry} (hreg : RegistryNoSpoofedUnknown reg)
    {baseUri : String} {spec : Specification} {scope : DynamicScope}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (hval : spec.vocabularies.validation = true)
    {s1 s2 : Schema} :
    LocalObsEquivIn reg baseUri spec scope s1 s2 ↔
    StdCtxEquivIn reg baseUri spec scope s1 s2 :=
  ⟨localObsEquivIn_imp_stdCtxEquivIn hreg,
   stdCtxEquivIn_imp_localObsEquivIn happ hunev hval⟩

/-- **Headline Full Abstraction Theorem 4 (Standard JSON Schema, Dialect-Scoped)**:
Across all standard registries, base URIs, dynamic scopes, dialect-preserving standard 17-keyword
contexts (including embedded `$id`!), and well-formed JSON values, contextual equivalence coincides
*exactly* with `LocalObsEquiv`. -/
theorem localObsEquiv_iff_stdCtxEquiv {spec : Specification}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (hval : spec.vocabularies.validation = true)
    {s1 s2 : Schema} :
    LocalObsEquiv spec s1 s2 ↔ StdCtxEquiv spec s1 s2 := by
  constructor
  · exact localObsEquiv_imp_stdCtxEquiv
  · intro h reg hreg baseUri scope
    apply stdCtxEquivIn_imp_localObsEquivIn happ hunev hval
    intro C hnoId hnsu v hwf
    exact h reg hreg baseUri scope C (SchemaCtx.noDialectSwitch_of_noId C hnoId) hnsu v hwf

/-- Draft 2020-12 unrestricted full abstraction corollary. -/
theorem draft202012_unrestricted_full_abstraction {s1 s2 : Schema} :
    LocalExactObsEquiv Specification.draft202012 s1 s2 ↔
    UnrestrictedCtxEquiv Specification.draft202012 s1 s2 :=
  localExactObsEquiv_iff_unrestrictedCtxEquiv rfl rfl

/-- Draft 2020-12 standard JSON Schema full abstraction corollary. -/
theorem draft202012_std_full_abstraction {s1 s2 : Schema} :
    LocalObsEquiv Specification.draft202012 s1 s2 ↔
    StdCtxEquiv Specification.draft202012 s1 s2 :=
  localObsEquiv_iff_stdCtxEquiv rfl rfl rfl

/-- JSON Schema v1 unrestricted full abstraction corollary. -/
theorem v1_unrestricted_full_abstraction {s1 s2 : Schema} :
    LocalExactObsEquiv Specification.v1 s1 s2 ↔
    UnrestrictedCtxEquiv Specification.v1 s1 s2 :=
  localExactObsEquiv_iff_unrestrictedCtxEquiv rfl rfl

/-- JSON Schema v1 standard JSON Schema full abstraction corollary. -/
theorem v1_std_full_abstraction {s1 s2 : Schema} :
    LocalObsEquiv Specification.v1 s1 s2 ↔
    StdCtxEquiv Specification.v1 s1 s2 :=
  localObsEquiv_iff_stdCtxEquiv rfl rfl rfl

/-! ### Part 6: Formal Strictness Hierarchy
`SchemaAnnotEquiv ⊊ LocalExactObsEquiv = UnrestrictedCtxEquiv ⊊ LocalObsEquiv = StdCtxEquiv ⊊ ValidEquiv` -/

/-- Plain validation equivalence (well-formed instances, standard registries). -/
def ValidEquiv (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ (reg : Registry), RegistryNoSpoofedUnknown reg →
    ∀ (baseUri : String) (scope : DynamicScope) (v : Value), v.WellFormed →
      let c := mkScopeCtx JsonPointer.empty baseUri spec scope
      Validates reg (c.enterSubschema reg [] s1) s1 v ↔
      Validates reg (c.enterSubschema reg [] s2) s2 v

/-- Inclusion 1: `SchemaAnnotEquiv → LocalExactObsEquiv`. -/
theorem schemaAnnotEquiv_imp_localExactObsEquiv {spec : Specification} {s1 s2 : Schema}
    (h : SchemaAnnotEquiv spec s1 s2) : LocalExactObsEquiv spec s1 s2 := by
  intro reg baseUri scope v
  rcases h reg baseUri scope JsonPointer.empty v with ⟨h12, h21⟩
  have hconv : ∀ loc o1 o2, OutcomeEquiv o1 o2 → LocalOutcomeRel true loc v o1 o2 := by
    intro loc o1 o2 ⟨hv, han⟩
    refine ⟨hv, fun _ => ?_⟩
    cases v with
    | null | bool _ | num _ | str _ => trivial
    | obj fs => intro k _; exact han.2 loc k
    | arr xs => intro i _; exact han.1 loc i
  exact ⟨fun o1 ho1 => let ⟨o2, ho2, he⟩ := h12 o1 ho1; ⟨o2, ho2, hconv _ _ _ he⟩,
         fun o2 ho2 => let ⟨o1, ho1, he⟩ := h21 o2 ho2; ⟨o1, ho1, hconv _ _ _ he⟩⟩

/-- Inclusion 2: `LocalExactObsEquiv → LocalObsEquiv`. -/
theorem localExactObsEquiv_imp_localObsEquiv {spec : Specification} {s1 s2 : Schema}
    (h : LocalExactObsEquiv spec s1 s2) : LocalObsEquiv spec s1 s2 := by
  intro reg _ baseUri scope v _
  rcases h reg baseUri scope v with ⟨h12, h21⟩
  have hconv : ∀ loc o1 o2, LocalOutcomeRel true loc v o1 o2 → LocalOutcomeRel false loc v o1 o2 := by
    intro loc o1 o2 ⟨hv, han⟩
    refine ⟨hv, fun hv1 => ?_⟩
    have ha := han hv1
    cases v with
    | null | bool _ | num _ | str _ => trivial
    | obj fs => exact ha
    | arr xs =>
      intro i _
      constructor <;> intro hcov j hj hle heqv
      · rw [← ha j hj]; exact hcov j hj hle heqv
      · rw [ha j hj]; exact hcov j hj hle heqv
  exact ⟨fun o1 ho1 => let ⟨o2, ho2, he⟩ := h12 o1 ho1; ⟨o2, ho2, hconv _ _ _ he⟩,
         fun o2 ho2 => let ⟨o1, ho1, he⟩ := h21 o2 ho2; ⟨o1, ho1, hconv _ _ _ he⟩⟩

/-- Inclusion 3: `StdCtxEquiv → ValidEquiv`. -/
theorem stdCtxEquiv_imp_validEquiv {spec : Specification} {s1 s2 : Schema}
    (h : StdCtxEquiv spec s1 s2) : ValidEquiv spec s1 s2 :=
  fun reg hreg baseUri scope v hwf => h reg hreg baseUri scope .hole rfl rfl v hwf

/-! #### Strict Separation 1: `SchemaAnnotEquiv ⊊ UnrestrictedCtxEquiv` -/

/-- Helper: `{ properties: { k: true } }` always passes on any value in fuel 2, and marks `k`
evaluated at `ctx.instanceLocation` whenever `applicator = true` and `k` is present in `v`. -/
private theorem evalFuel_prop_true (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (k : String) (v : Value) :
    ∃ r, evalFuel reg (n + 2) ctx (.obj { properties := some [(k, .bool true)] }) v = .ok r ∧
      r.valid = true ∧
      (ctx.spec.vocabularies.applicator = true → ∀ fs, v = .obj fs →
        (Value.lookupField fs k).isSome = true →
        Annotation.isPropEvaluatedAt r.annotations ctx.instanceLocation k = true) := by
  let o : SchemaObj := { properties := some [(k, .bool true)] }
  have hce : collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v = [] := by
    simp [collectValidationErrors, o, optErr]
  have hs1 : ∀ a, evalRefStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
  have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
  have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
  have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
  have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
  have hs6 : ∀ a, evalNotStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
  have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
  have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
  have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
  have hs10 : ∀ a, evalItemsStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
  have hs11 : ∀ a, evalContainsStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
  have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
  have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
  have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
  have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
  have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg (n + 1)) ctx o v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
  have hs12 : ∃ an12, evalPropertiesStep reg (evalFuel reg (n + 1)) ctx o v
      { valid := true, annots := [], errors := [] } = .ok { valid := true, annots := an12, errors := [] } ∧
      (ctx.spec.vocabularies.applicator = true → ∀ fs, v = .obj fs →
        (Value.lookupField fs k).isSome = true →
        Annotation.isPropEvaluatedAt an12 ctx.instanceLocation k = true) := by
    unfold evalPropertiesStep
    by_cases hvc : (!ctx.spec.vocabularies.applicator) = true
    · simp only [hvc, ↓reduceIte]
      exact ⟨[], rfl, fun happ => by simp [happ] at hvc⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte, o]
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        exact ⟨[], rfl, fun _ _ h => by cases h⟩
      | obj fs =>
        simp only [foldStep]
        cases hlu : Value.lookupField fs k with
        | none => exact ⟨_, rfl, fun _ fs' heq hsome => by injection heq with hfe; subst hfe; simp [hlu] at hsome⟩
        | some val =>
          simp only [evalFuel_bool_true, EvalOutcome.pass, StepResult.map, ↓reduceIte,
            List.append_nil, StepResult.bind, ObjAcc.addAnnots]
          refine ⟨_, rfl, fun _ _ _ _ => ?_⟩
          simp [Annotation.isPropEvaluatedAt, Annotation.evaluatesPropAt]
  rcases hs12 with ⟨an12, h12, h12ev⟩
  have hbody : evalObjBody reg (evalFuel reg (n + 1)) ctx o v =
      .ok { valid := true, annots := an12, errors := [] } := by
    unfold evalObjBody; dsimp only; rw [hce]
    simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, h12,
      hs13, hs14, hs15, hs16, hs17, StepResult.bind]
  refine ⟨EvalOutcome.pass (an12 ++ collectDirectAnnotations ctx o v),
    by change evalFuel reg (n + 2) ctx (.obj o) v = _; rw [evalFuel, evalNode, hbody]; rfl, rfl,
    fun happ fs hv hsome => ?_⟩
  simp only [EvalOutcome.pass, Annotation.isPropEvaluatedAt_append, Bool.or_eq_true]
  exact Or.inl (h12ev happ fs hv hsome)

/-- Helper: `{ not: { not: { properties: { k: true } } } }` always passes on any value in fuel 4
with empty annotations. -/
private theorem evalFuel_not_not_prop_true (reg : Registry) (n : Nat) (ctx : EvalCtx)
    (k : String) (v : Value) :
    evalFuel reg (n + 4) ctx
      (.obj { «not» := some (.obj { «not» := some (.obj { properties := some [(k, .bool true)] }) }) }) v =
      .ok (EvalOutcome.pass []) := by
  let inner : Schema := .obj { properties := some [(k, .bool true)] }
  let mid : SchemaObj := { «not» := some inner }
  have hnot_eval : ∀ (m : Nat) (c' : EvalCtx) (sub : Schema) (r : EvalOutcome),
      evalFuel reg m (c'.enterSubschema reg ["not"] sub) sub v = .ok r →
      evalFuel reg (m + 1) c' (.obj { «not» := some sub }) v =
        .ok (if (!c'.spec.vocabularies.applicator) || !r.valid then EvalOutcome.pass []
             else EvalOutcome.fail
               [{ instanceLocation := c'.instanceLocation,
                  schemaLocation := c'.schemaLocation, keyword := "not",
                  message := "instance unexpectedly matched 'not' subschema" }]) := by
    intro m c' sub r hr
    let no : SchemaObj := { «not» := some sub }
    let notErr : ValidationError :=
      { instanceLocation := c'.instanceLocation,
        schemaLocation := c'.schemaLocation, keyword := "not",
        message := "instance unexpectedly matched 'not' subschema" }
    have hce : collectValidationErrors c'.instanceLocation c'.schemaLocation c'.spec.vocabularies no v = [] := by
      simp [collectValidationErrors, no, optErr]
    have hdir : collectDirectAnnotations c' no v = [] := by
      cases v <;> simp [collectDirectAnnotations, no]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalPrefixItemsStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg m) c' no v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    have hbody : evalObjBody reg (evalFuel reg m) c' no v =
        .ok (if (!c'.spec.vocabularies.applicator) || !r.valid
             then { valid := true, annots := [], errors := [] }
             else { valid := false, annots := [], errors := [notErr] }) := by
      unfold evalObjBody; dsimp only; rw [hce]
      have h6 : evalNotStep reg (evalFuel reg m) c' no v { valid := true, annots := [], errors := [] } =
          .ok (if (!c'.spec.vocabularies.applicator) || !r.valid
               then { valid := true, annots := [], errors := [] }
               else { valid := false, annots := [], errors := [notErr] }) := by
        unfold evalNotStep
        by_cases hvc : (!c'.spec.vocabularies.applicator) = true
        · simp [hvc]
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte, no, hr, StepResult.map, Bool.false_or]
          cases r.valid <;> rfl
      simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, h6, hs7, hs8, hs9, hs10, hs11, hs12,
        hs13, hs14, hs15, hs16, hs17, StepResult.bind]
    change evalFuel reg (m + 1) c' (.obj no) v = _
    rw [evalFuel, evalNode, hbody, hdir]
    cases (!c'.spec.vocabularies.applicator) || !r.valid <;> rfl
  rcases evalFuel_prop_true reg n ((ctx.enterSubschema reg ["not"] (.obj mid)).enterSubschema reg ["not"] inner) k v with
    ⟨ri, hri, hriv, _⟩
  have hmid := hnot_eval (n + 2) (ctx.enterSubschema reg ["not"] (.obj mid)) inner ri hri
  have houter := hnot_eval (n + 3) ctx (.obj mid) _ hmid
  have hsp : (ctx.enterSubschema reg ["not"] (.obj mid)).spec = ctx.spec := by
    simp [EvalCtx.enterSubschema, mid]
  rw [houter, hriv, hsp]
  cases ctx.spec.vocabularies.applicator <;> rfl

/-- Helper: evaluate `{ properties: { "a": sub } }` on any value when `sub` passes on any child value. -/
private theorem evalFuel_propA_sub (reg : Registry) (c : EvalCtx)
    (happ : c.spec.vocabularies.applicator = true) (sub : Schema) (v : Value)
    (hsub : ∀ val, ∃ n r,
      evalFuel reg n ((c.enterSubschema reg ["properties", "a"] sub).withInstanceLoc (c.instanceLocation.push "a")) sub val = .ok r ∧
      r.valid = true ∧ (∀ a ∈ r.annotations, a.instanceLocation ≠ c.instanceLocation)) :
    ∃ o, EvaluatesTo reg c (.obj { properties := some [("a", sub)] }) v o ∧
      o.valid = true ∧
      (∀ p, Annotation.isPropEvaluatedAt o.annotations c.instanceLocation p =
        match v with
        | .obj fs => (Value.lookupField fs "a").isSome && (p == "a")
        | _ => false) ∧
      (∀ i, Annotation.isItemEvaluatedAt o.annotations c.instanceLocation i = false) ∧
      (∀ fs val, v = .obj fs → Value.lookupField fs "a" = some val →
        ∃ n r,
          evalFuel reg n ((c.enterSubschema reg ["properties", "a"] sub).withInstanceLoc (c.instanceLocation.push "a")) sub val = .ok r ∧
          ∀ p, Annotation.isPropEvaluatedAt o.annotations (c.instanceLocation.push "a") p =
            Annotation.isPropEvaluatedAt r.annotations (c.instanceLocation.push "a") p) := by
  let obj : SchemaObj := { properties := some [("a", sub)] }
  have hce : collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies obj v = [] := by
    simp [collectValidationErrors, obj, optErr]
  have hdir : collectDirectAnnotations c obj v = [] := by
    cases v <;> simp [collectDirectAnnotations, obj]
  have hsteps : ∀ (m : Nat),
      (∀ a, evalRefStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalDynamicRefStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalAllOfStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalAnyOfStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalOneOfStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalNotStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalIfThenElseStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalDependentSchemasStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalPrefixItemsStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalItemsStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalContainsStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalPatternPropertiesStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalAdditionalPropertiesStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalPropertyNamesStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalUnevaluatedItemsStep reg (evalFuel reg m) c obj v a = .ok a) ∧
      (∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg m) c obj v a = .ok a) := fun m =>
    ⟨fun _ => by unfold evalRefStep; split <;> rfl,
     fun _ => by unfold evalDynamicRefStep; split <;> rfl,
     fun _ => by unfold evalAllOfStep; split <;> rfl,
     fun _ => by unfold evalAnyOfStep; split <;> rfl,
     fun _ => by unfold evalOneOfStep; split <;> rfl,
     fun _ => by unfold evalNotStep; split <;> rfl,
     fun _ => by unfold evalIfThenElseStep; split <;> rfl,
     fun _ => by unfold evalDependentSchemasStep; split <;> rfl,
     fun _ => by unfold evalPrefixItemsStep; split <;> rfl,
     fun _ => by unfold evalItemsStep; split <;> rfl,
     fun _ => by unfold evalContainsStep; split <;> rfl,
     fun _ => by unfold evalPatternPropertiesStep; split <;> rfl,
     fun _ => by unfold evalAdditionalPropertiesStep; split <;> rfl,
     fun _ => by unfold evalPropertyNamesStep; split <;> rfl,
     fun _ => by unfold evalUnevaluatedItemsStep; split <;> rfl,
     fun _ => by unfold evalUnevaluatedPropertiesStep; split <;> rfl⟩
  by_cases hobj : ¬∃ fs, v = .obj fs
  · have hne : ∀ fs, v ≠ .obj fs := fun fs h => hobj ⟨fs, h⟩
    rcases hsteps 0 with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs13, hs14, hs15, hs16, hs17⟩
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg 0) c obj v a = .ok a := fun a => by
      unfold evalPropertiesStep
      cases v with
      | obj fs => exact absurd rfl (hne fs)
      | null | bool _ | num _ | str _ | arr _ => split <;> rfl
    have hbody : evalObjBody reg (evalFuel reg 0) c obj v = .ok { valid := true, annots := [], errors := [] } := by
      unfold evalObjBody; dsimp only; rw [hce]
      simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
        hs12, hs13, hs14, hs15, hs16, hs17, StepResult.bind]
    have hmatch : ∀ p, (match v with | .obj fs => (Value.lookupField fs "a").isSome && (p == "a") | _ => false) = false := by
      intro p
      cases v with
      | obj fs => exact absurd rfl (hne fs)
      | null | bool _ | num _ | str _ | arr _ => rfl
    refine ⟨EvalOutcome.pass [], ⟨1, ?_⟩, rfl, fun p => (hmatch p).symm, fun _ => rfl,
      fun fs _ h _ => absurd h (hne fs)⟩
    change evalFuel reg 1 c (.obj obj) v = _
    rw [evalFuel, evalNode, hbody, hdir]; rfl
  rcases Classical.not_not.mp hobj with ⟨fs, rfl⟩
  cases hlu : Value.lookupField fs "a" with
    | none =>
      rcases hsteps 0 with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs13, hs14, hs15, hs16, hs17⟩
      let pa : Annotation :=
        { instanceLocation := c.instanceLocation,
          schemaLocation := c.schemaLocation, keyword := "properties", value := .arr [] }
      have hs12 : evalPropertiesStep reg (evalFuel reg 0) c obj (.obj fs)
          { valid := true, annots := [], errors := [] } =
          .ok { valid := true, annots := [pa], errors := [] } := by
        unfold evalPropertiesStep
        simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, obj,
          foldStep, hlu, StepResult.bind, StepResult.map, ObjAcc.addAnnots, List.nil_append, pa]
        rfl
      have hbody : evalObjBody reg (evalFuel reg 0) c obj (.obj fs) =
          .ok { valid := true, annots := [pa], errors := [] } := by
        unfold evalObjBody; dsimp only; rw [hce]
        simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
          hs12, hs13, hs14, hs15, hs16, hs17, StepResult.bind]
      refine ⟨EvalOutcome.pass [pa], ⟨1, ?_⟩, rfl, fun p => ?_, fun i => ?_,
        fun fs' _ heq hl' => by injection heq with hfe; subst hfe; rw [hlu] at hl'; cases hl'⟩
      · change evalFuel reg 1 c (.obj obj) (.obj fs) = _
        rw [evalFuel, evalNode, hbody, hdir]; rfl
      · simp [EvalOutcome.pass, Annotation.isPropEvaluatedAt, Annotation.evaluatesPropAt, pa, hlu]
      · simp [EvalOutcome.pass, Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt, pa]
    | some val =>
      rcases hsub val with ⟨n, r, hr, hrv, hrne⟩
      rcases hsteps n with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs13, hs14, hs15, hs16, hs17⟩
      let pa : Annotation :=
        { instanceLocation := c.instanceLocation,
          schemaLocation := c.schemaLocation, keyword := "properties", value := .arr [.str "a"] }
      have hs12 : evalPropertiesStep reg (evalFuel reg n) c obj (.obj fs)
          { valid := true, annots := [], errors := [] } =
          .ok { valid := true, annots := r.annotations ++ [pa], errors := [] } := by
        unfold evalPropertiesStep
        simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, obj,
          foldStep, hlu, hr, StepResult.map, StepResult.bind, hrv, List.nil_append, ObjAcc.addAnnots, pa]
        rfl
      have hbody : evalObjBody reg (evalFuel reg n) c obj (.obj fs) =
          .ok { valid := true, annots := r.annotations ++ [pa], errors := [] } := by
        unfold evalObjBody; dsimp only; rw [hce]
        simp only [List.isEmpty_nil, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
          hs12, hs13, hs14, hs15, hs16, hs17, StepResult.bind]
      refine ⟨EvalOutcome.pass (r.annotations ++ [pa]), ⟨n + 1, ?_⟩, rfl, fun p => ?_, fun i => ?_,
        fun fs' val' heq hl' => ?_⟩
      · change evalFuel reg (n + 1) c (.obj obj) (.obj fs) = _
        rw [evalFuel, evalNode, hbody, hdir]
        simp only [StepResult.map, ↓reduceIte, List.append_nil]
      · simp only [EvalOutcome.pass, Annotation.isPropEvaluatedAt_append]
        have hne_false : Annotation.isPropEvaluatedAt r.annotations c.instanceLocation p = false := by
          unfold Annotation.isPropEvaluatedAt
          rw [List.any_eq_false]
          intro a ha
          have hne : (a.instanceLocation != c.instanceLocation) = true := bne_iff_ne.mpr (hrne a ha)
          simp [Annotation.evaluatesPropAt, hne]
        rw [hne_false, Bool.false_or]
        by_cases hp : p = "a"
        · subst hp; simp [Annotation.isPropEvaluatedAt, Annotation.evaluatesPropAt, pa, hlu]
        · have hne1 : ("a" == p) = false := beq_false_of_ne (Ne.symm hp)
          have hne2 : (p == "a") = false := beq_false_of_ne hp
          simp [Annotation.isPropEvaluatedAt, Annotation.evaluatesPropAt, pa, hne1, hne2]
      · simp only [EvalOutcome.pass, Annotation.isItemEvaluatedAt_append]
        have hne_false : Annotation.isItemEvaluatedAt r.annotations c.instanceLocation i = false := by
          unfold Annotation.isItemEvaluatedAt
          rw [List.any_eq_false]
          intro a ha
          have hne : (a.instanceLocation != c.instanceLocation) = true := bne_iff_ne.mpr (hrne a ha)
          simp [Annotation.evaluatesItemAt, hne]
        rw [hne_false, Bool.false_or]
        simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt, pa]
      · injection heq with hfe; subst hfe
        rw [hlu] at hl'; injection hl' with hve; subst hve
        refine ⟨n, r, hr, fun p => ?_⟩
        simp only [EvalOutcome.pass, Annotation.isPropEvaluatedAt_append]
        have hpa_ne : c.instanceLocation ≠ c.instanceLocation.push "a" := by
          intro heq
          have hlen := congrArg (fun ptr : JsonPointer => ptr.tokens.length) heq
          simp [JsonPointer.push] at hlen
        have hpa_false : Annotation.isPropEvaluatedAt [pa] (c.instanceLocation.push "a") p = false := by
          simp [Annotation.isPropEvaluatedAt, Annotation.evaluatesPropAt, pa, hpa_ne]
        rw [hpa_false, Bool.or_false]

/-- **Strictness Theorem 1 (`SchemaAnnotEquiv ⊊ UnrestrictedCtxEquiv`)**:
There exist Draft 2020-12 schemas that are contextually equivalent in *every* unrestricted
17-keyword context (`UnrestrictedCtxEquiv`, and hence `LocalExactObsEquiv`), yet strictly
distinguished by `SchemaAnnotEquiv` (because descendant annotations at `/a` are unobservable to
all enclosing contexts). -/
theorem schemaAnnotEquiv_strictly_finer_unrestricted :
    ∃ s1 s2 : Schema,
      UnrestrictedCtxEquiv Specification.draft202012 s1 s2 ∧
      ¬ SchemaAnnotEquiv Specification.draft202012 s1 s2 := by
  let a1 : Schema := .obj { properties := some [("b", .bool true)] }
  let a2 : Schema := .obj { «not» := some (.obj { «not» := some a1 }) }
  let s1 : Schema := .obj { properties := some [("a", a1)] }
  let s2 : Schema := .obj { properties := some [("a", a2)] }
  have ha1_sub : ∀ (reg : Registry) (c : EvalCtx) (val : Value),
      ∃ n r,
        evalFuel reg n ((c.enterSubschema reg ["properties", "a"] a1).withInstanceLoc (c.instanceLocation.push "a")) a1 val = .ok r ∧
        r.valid = true ∧ (∀ a ∈ r.annotations, a.instanceLocation ≠ c.instanceLocation) := by
    intro reg c val
    rcases evalFuel_prop_true reg 0
      ((c.enterSubschema reg ["properties", "a"] a1).withInstanceLoc (c.instanceLocation.push "a")) "b" val with
      ⟨r, hr, hrv, _⟩
    refine ⟨2, r, hr, hrv, fun a ha => ?_⟩
    have hpre := evalFuel_annots_prefix reg 2 _ a1 val r hr a ha
    exact ptrPrefix_push_ne hpre
  have ha2_sub : ∀ (reg : Registry) (c : EvalCtx) (val : Value),
      ∃ n r,
        evalFuel reg n ((c.enterSubschema reg ["properties", "a"] a2).withInstanceLoc (c.instanceLocation.push "a")) a2 val = .ok r ∧
        r.valid = true ∧ (∀ a ∈ r.annotations, a.instanceLocation ≠ c.instanceLocation) := by
    intro reg c val
    exact ⟨4, EvalOutcome.pass [], evalFuel_not_not_prop_true reg 0 _ "b" val, rfl, fun _ h => by cases h⟩
  refine ⟨s1, s2, ?_, ?_⟩
  · apply localExactObsEquiv_imp_unrestrictedCtxEquiv
    intro reg baseUri scope v
    dsimp only
    let c := mkScopeCtx JsonPointer.empty baseUri Specification.draft202012 scope
    have hc1 : c.enterSubschema reg [] s1 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    have hc2 : c.enterSubschema reg [] s2 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    rw [hc1, hc2]
    rcases evalFuel_propA_sub reg c rfl a1 v (ha1_sub reg c) with ⟨o1, ho1, hv1, hp1, hi1, _⟩
    rcases evalFuel_propA_sub reg c rfl a2 v (ha2_sub reg c) with ⟨o2, ho2, hv2, hp2, hi2, _⟩
    have hrel : LocalOutcomeRel true c.instanceLocation v o1 o2 := by
      refine ⟨hv1.trans hv2.symm, fun _ => ?_⟩
      cases v with
      | null | bool _ | num _ | str _ => trivial
      | arr xs => intro i _; exact (hi1 i).trans (hi2 i).symm
      | obj fs => intro k _; exact (hp1 k).trans (hp2 k).symm
    exact ⟨fun o1' ho1' => ⟨o2, ho2, evaluatesTo_det ho1' ho1 ▸ hrel⟩,
           fun o2' ho2' => ⟨o1, ho1, evaluatesTo_det ho2' ho2 ▸ hrel⟩⟩
  · -- Refute `SchemaAnnotEquiv` on `v = {"a": {"b": null}}` at descendant pointer `/a`!
    intro hannot
    let fsB : List (String × Value) := [("b", .null)]
    let fsA : List (String × Value) := [("a", .obj fsB)]
    let v : Value := .obj fsA
    let scope := DynamicScope.singleton "" Specification.draft202012
    let c := mkScopeCtx JsonPointer.empty "" Specification.draft202012 scope
    have hagree := hannot Registry.empty "" scope JsonPointer.empty v
    dsimp only at hagree
    have hc1 : c.enterSubschema Registry.empty [] s1 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    have hc2 : c.enterSubschema Registry.empty [] s2 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    rw [hc1, hc2] at hagree
    rcases evalFuel_propA_sub Registry.empty c rfl a1 v (ha1_sub Registry.empty c) with
      ⟨o1, ho1, _, _, _, hdesc1⟩
    rcases evalFuel_propA_sub Registry.empty c rfl a2 v (ha2_sub Registry.empty c) with
      ⟨o2, ho2, _, _, _, hdesc2⟩
    rcases hdesc1 fsA (.obj fsB) rfl rfl with ⟨n1, r1, hr1, hrel1⟩
    rcases hdesc2 fsA (.obj fsB) rfl rfl with ⟨n2, r2, hr2, hrel2⟩
    let cA1 := (c.enterSubschema Registry.empty ["properties", "a"] a1).withInstanceLoc (c.instanceLocation.push "a")
    have hcA1_app : cA1.spec.vocabularies.applicator = true := by
      simp [cA1, EvalCtx.withInstanceLoc, EvalCtx.enterSubschema, a1, c, mkScopeCtx,
        Specification.draft202012, Vocabularies.draft202012Default]
    rcases evalFuel_prop_true Registry.empty 0 cA1 "b" (.obj fsB) with ⟨r1', hr1', _, hr1'ev⟩
    have heq1 : r1 = r1' := evaluatesTo_det ⟨n1, hr1⟩ ⟨2, hr1'⟩
    subst heq1
    have hb1 : Annotation.isPropEvaluatedAt o1.annotations (JsonPointer.empty.push "a") "b" = true := by
      rw [show JsonPointer.empty.push "a" = c.instanceLocation.push "a" from rfl, hrel1 "b"]
      exact hr1'ev hcA1_app fsB rfl rfl
    have heq2 : r2 = EvalOutcome.pass [] :=
      evaluatesTo_det ⟨n2, hr2⟩ ⟨4, evalFuel_not_not_prop_true Registry.empty 0 _ "b" (.obj fsB)⟩
    subst heq2
    have hb2 : Annotation.isPropEvaluatedAt o2.annotations (JsonPointer.empty.push "a") "b" = false := by
      rw [show JsonPointer.empty.push "a" = c.instanceLocation.push "a" from rfl, hrel2 "b"]
      rfl
    rcases hagree.1 o1 ho1 with ⟨o2', ho2', _, han⟩
    have heq := evaluatesTo_det ho2' ho2
    subst heq
    have hbad := han.2 (JsonPointer.empty.push "a") "b"
    rw [hb1, hb2] at hbad; cases hbad

/-! #### Strict Separation 2: `UnrestrictedCtxEquiv ⊊ StdCtxEquiv` -/

/-- **Strictness Theorem 2 (`UnrestrictedCtxEquiv ⊊ StdCtxEquiv`)**:
There exist Draft 2020-12 schemas that are contextually equivalent in *every* standard JSON Schema
context (`StdCtxEquiv`, and hence `LocalObsEquiv`), yet strictly separated by an unrestricted
context using spoofed `"contains"` via `SchemaObj.unknown` (`¬ UnrestrictedCtxEquiv`).
Concretely, `{"const": [1, 1], "prefixItems": [true]}` vs `{"const": [1, 1]}`. -/
theorem unrestrictedCtxEquiv_strictly_finer_std :
    ∃ s1 s2 : Schema,
      StdCtxEquiv Specification.draft202012 s1 s2 ∧
      ¬ UnrestrictedCtxEquiv Specification.draft202012 s1 s2 := by
  let arr11 : Value := .arr [.num (Decimal.ofNat 1), .num (Decimal.ofNat 1)]
  let o1Obj : SchemaObj := { «const» := some arr11, prefixItems := some [.bool true] }
  let o2Obj : SchemaObj := { «const» := some arr11 }
  let s1 : Schema := .obj o1Obj
  let s2 : Schema := .obj o2Obj
  have he1_all : ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope) (v : Value),
      let c := mkScopeCtx JsonPointer.empty baseUri Specification.draft202012 scope
      ∃ r1, evalFuel reg 2 c s1 v = .ok r1 ∧ r1.valid = v.eqvB arr11 ∧
        (r1.valid = true → ∀ i, Annotation.isItemEvaluatedAt r1.annotations JsonPointer.empty i =
          match v with | .arr (_ :: _) => decide (i = 0) | _ => false) := by
    intro reg baseUri scope v c
    have hce : (collectValidationErrors c.instanceLocation c.schemaLocation
        c.spec.vocabularies o1Obj v).isEmpty = v.eqvB arr11 := by
      rw [collectValidationErrors_isEmpty_iff]
      simp [evalValidationB, c, mkScopeCtx, Specification.draft202012, Vocabularies.draft202012Default,
        o1Obj, optBool, checkConstB]
    have hdir : collectDirectAnnotations c o1Obj v = [] := by
      cases v <;> simp [collectDirectAnnotations, o1Obj]
    have hs1 : ∀ a, evalRefStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalRefStep; split <;> rfl
    have hs2 : ∀ a, evalDynamicRefStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalDynamicRefStep; split <;> rfl
    have hs3 : ∀ a, evalAllOfStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalAllOfStep; split <;> rfl
    have hs4 : ∀ a, evalAnyOfStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalAnyOfStep; split <;> rfl
    have hs5 : ∀ a, evalOneOfStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalOneOfStep; split <;> rfl
    have hs6 : ∀ a, evalNotStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalNotStep; split <;> rfl
    have hs7 : ∀ a, evalIfThenElseStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalIfThenElseStep; split <;> rfl
    have hs8 : ∀ a, evalDependentSchemasStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalDependentSchemasStep; split <;> rfl
    have hs10 : ∀ a, evalItemsStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalItemsStep; split <;> rfl
    have hs11 : ∀ a, evalContainsStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalContainsStep; split <;> rfl
    have hs12 : ∀ a, evalPropertiesStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalPropertiesStep; split <;> rfl
    have hs13 : ∀ a, evalPatternPropertiesStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalPatternPropertiesStep; split <;> rfl
    have hs14 : ∀ a, evalAdditionalPropertiesStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalAdditionalPropertiesStep; split <;> rfl
    have hs15 : ∀ a, evalPropertyNamesStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalPropertyNamesStep; split <;> rfl
    have hs16 : ∀ a, evalUnevaluatedItemsStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalUnevaluatedItemsStep; split <;> rfl
    have hs17 : ∀ a, evalUnevaluatedPropertiesStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by unfold evalUnevaluatedPropertiesStep; split <;> rfl
    by_cases harr : ¬∃ xs, v = .arr xs
    · have hne : ∀ xs, v ≠ .arr xs := fun xs h => harr ⟨xs, h⟩
      have hfalse : v.eqvB arr11 = false := by
        cases h : v.eqvB arr11
        · rfl
        · have he := (Value.eqvB_iff_eqv v arr11).mp h
          cases hv : v with
          | arr xs => exact absurd hv (hne xs)
          | null | bool _ | num _ | str _ | obj _ =>
            rw [hv, Value.eqv.eq_def] at he; exact he.elim
      have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg 1) c o1Obj v a = .ok a := fun a => by
        unfold evalPrefixItemsStep
        cases v with
        | arr xs => exact absurd rfl (hne xs)
        | null | bool _ | num _ | str _ | obj _ => split <;> rfl
      have hbody : evalObjBody reg (evalFuel reg 1) c o1Obj v =
          .ok { valid := false, annots := [],
                errors := collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies o1Obj v } := by
        unfold evalObjBody; dsimp only; rw [hce, hfalse]
        simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
          hs15, hs16, hs17, StepResult.bind]
      refine ⟨EvalOutcome.fail (collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies o1Obj v),
        ?_, hfalse.symm, fun h => by cases h⟩
      change evalFuel reg 2 c (.obj o1Obj) v = _
      rw [evalFuel, evalNode, hbody]; rfl
    rcases Classical.not_not.mp harr with ⟨xs, rfl⟩
    cases xs with
      | nil =>
        have hfalse : (Value.arr []).eqvB arr11 = false := by
          cases h : (Value.arr []).eqvB arr11
          · rfl
          · have he := (Value.eqvB_iff_eqv (.arr []) arr11).mp h
            rw [Value.eqv.eq_def] at he
            simp [arr11] at he
        have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg 1) c o1Obj (.arr []) a = .ok a := fun a => by
          unfold evalPrefixItemsStep
          simp only [c, mkScopeCtx, Specification.draft202012, Vocabularies.draft202012Default,
            o1Obj, foldStepIdx, List.getElem?_nil, StepResult.bind, StepResult.map, ObjAcc.addAnnots,
            List.append_nil]
          rfl
        have hbody : evalObjBody reg (evalFuel reg 1) c o1Obj (.arr []) =
            .ok { valid := false, annots := [],
                  errors := collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies o1Obj (.arr []) } := by
          unfold evalObjBody; dsimp only; rw [hce, hfalse]
          simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
            hs15, hs16, hs17, StepResult.bind]
        refine ⟨EvalOutcome.fail (collectValidationErrors c.instanceLocation c.schemaLocation c.spec.vocabularies o1Obj (.arr [])),
          ?_, hfalse.symm, fun h => by cases h⟩
        change evalFuel reg 2 c (.obj o1Obj) (.arr []) = _
        rw [evalFuel, evalNode, hbody]; rfl
      | cons x0 rest =>
        let pa : Annotation :=
          { instanceLocation := c.instanceLocation,
            schemaLocation := c.schemaLocation, keyword := "prefixItems",
            value := if rest.length = 0 then .bool true else .num (Decimal.ofNat 0) }
        have hs9 : ∀ a, evalPrefixItemsStep reg (evalFuel reg 1) c o1Obj (.arr (x0 :: rest)) a =
            .ok (a.addAnnots [pa]) := fun a => by
          unfold evalPrefixItemsStep
          simp only [c, mkScopeCtx, Specification.draft202012, Vocabularies.draft202012Default,
            ↓reduceIte, o1Obj, foldStepIdx, List.getElem?_cons_zero, evalFuel_bool_true,
            EvalOutcome.pass, StepResult.map, StepResult.bind, List.append_nil, ObjAcc.addAnnots, pa]
          cases rest <;> rfl
        have hbody : evalObjBody reg (evalFuel reg 1) c o1Obj (.arr (x0 :: rest)) =
            .ok { valid := (Value.arr (x0 :: rest)).eqvB arr11, annots := [pa],
                  errors := collectValidationErrors c.instanceLocation c.schemaLocation
                    c.spec.vocabularies o1Obj (.arr (x0 :: rest)) } := by
          unfold evalObjBody; dsimp only; rw [hce]
          simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
            hs15, hs16, hs17, StepResult.bind, ObjAcc.addAnnots, List.nil_append]
        cases heqB : (Value.arr (x0 :: rest)).eqvB arr11 with
        | false =>
          refine ⟨EvalOutcome.fail (collectValidationErrors c.instanceLocation c.schemaLocation
            c.spec.vocabularies o1Obj (.arr (x0 :: rest))), ?_, rfl, fun h => by cases h⟩
          change evalFuel reg 2 c (.obj o1Obj) (.arr (x0 :: rest)) = _
          rw [evalFuel, evalNode, hbody, heqB]; rfl
        | true =>
          have hrestLen : rest.length = 1 := by
            have he := (Value.eqvB_iff_eqv (.arr (x0 :: rest)) arr11).mp heqB
            rw [Value.eqv.eq_def] at he
            simp only [arr11, List.length_cons, List.length_nil] at he
            omega
          refine ⟨EvalOutcome.pass [pa], ?_, rfl, fun _ i => ?_⟩
          · change evalFuel reg 2 c (.obj o1Obj) (.arr (x0 :: rest)) = _
            rw [evalFuel, evalNode, hbody, heqB, hdir]; rfl
          · simp [EvalOutcome.pass, Annotation.isItemEvaluatedAt, pa, hrestLen,
              c, mkScopeCtx, evaluatesItemAt_prefixItems_ofNat]
  refine ⟨s1, s2, ?_, ?_⟩
  · -- Prove `StdCtxEquiv` via `LocalObsEquiv`!
    apply localObsEquiv_imp_stdCtxEquiv
    intro reg _ baseUri scope v _
    dsimp only
    let c := mkScopeCtx JsonPointer.empty baseUri Specification.draft202012 scope
    have hc1 : c.enterSubschema reg [] s1 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    have hc2 : c.enterSubschema reg [] s2 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    rw [hc1, hc2]
    rcases evalFuel_const_obj reg 1 c arr11 v rfl with ⟨r2, hr2, hr2v, hr2a⟩
    rcases he1_all reg baseUri scope v with ⟨r1, hr1, hr1v, hr1a⟩
    have hrel : LocalOutcomeRel false c.instanceLocation v r1 r2 := by
      refine ⟨hr1v.trans hr2v.symm, fun hv1 => ?_⟩
      have heqvArr : v.eqv arr11 := (Value.eqvB_iff_eqv v arr11).mp (hr1v.symm.trans hv1)
      cases v with
      | null | bool _ | num _ | str _ | obj _ =>
        simp [Value.eqv.eq_def, arr11] at heqvArr
      | arr xs =>
        rw [Value.eqv.eq_def] at heqvArr
        rcases heqvArr with ⟨hlen, hget⟩
        simp only [List.length_cons, List.length_nil] at hlen
        match xs, hlen with
        | [x0, x1], _ =>
          have hx0 : x0.eqv (.num (Decimal.ofNat 1)) := hget 0 (by omega) (by simp)
          have hx1 : x1.eqv (.num (Decimal.ofNat 1)) := hget 1 (by omega) (by simp)
          have hx01 : x0.eqv x1 := Value.eqv_trans hx0 (Value.eqv_symm hx1)
          intro i hi
          have heqv1 : [x0, x1][1].eqv [x0, x1][i] := by
            cases i with
            | zero => exact Value.eqv_symm hx01
            | succ i' =>
              have hi0 : i' = 0 := by simp at hi; omega
              subst hi0; exact Value.eqv_refl x1
          constructor <;> intro hcov
          · exfalso
            have h1 := hcov 1 (by simp) hi (by simp at hi; omega) heqv1
            dsimp only [c, mkScopeCtx] at h1
            rw [hr1a hv1 1] at h1; cases h1
          · exfalso
            have h1 := hcov 1 (by simp) hi (by simp at hi; omega) heqv1
            dsimp only [c, mkScopeCtx] at h1
            rw [hr2a] at h1; cases h1
    exact ⟨fun o1' ho1' => ⟨r2, ⟨2, hr2⟩, evaluatesTo_det ho1' ⟨2, hr1⟩ ▸ hrel⟩,
           fun o2' ho2' => ⟨r1, ⟨2, hr1⟩, evaluatesTo_det ho2' ⟨2, hr2⟩ ▸ hrel⟩⟩
  · -- Refute `UnrestrictedCtxEquiv` using `arr11` at index 0!
    intro hunr
    let scope := DynamicScope.singleton "" Specification.draft202012
    have hloc := (draft202012_unrestricted_full_abstraction.mpr hunr)
      Registry.empty "" scope arr11
    dsimp only at hloc
    let c := mkScopeCtx JsonPointer.empty "" Specification.draft202012 scope
    have hc1 : c.enterSubschema Registry.empty [] s1 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    have hc2 : c.enterSubschema Registry.empty [] s2 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    rw [hc1, hc2] at hloc
    have heqvSelf : arr11.eqvB arr11 = true := (Value.eqvB_iff_eqv arr11 arr11).mpr (Value.eqv_refl arr11)
    rcases he1_all Registry.empty "" scope arr11 with ⟨o1, ho1, hv1, hi1⟩
    rcases evalFuel_const_obj Registry.empty 1 c arr11 arr11 rfl with ⟨o2, ho2, _, ha2⟩
    have hv1t : o1.valid = true := hv1.trans heqvSelf
    have h01 : Annotation.isItemEvaluatedAt o1.annotations JsonPointer.empty 0 = true := by
      rw [hi1 hv1t 0]; rfl
    have h02 : Annotation.isItemEvaluatedAt o2.annotations JsonPointer.empty 0 = false := by
      rw [ha2]; rfl
    rcases hloc.1 o1 ⟨2, ho1⟩ with ⟨o2', ho2', _, han⟩
    have heq := evaluatesTo_det ho2' ⟨2, ho2⟩
    subst heq
    have hbad := han hv1t 0 (by simp)
    dsimp only [c, mkScopeCtx] at hbad
    rw [h01, h02] at hbad; cases hbad

/-! #### Strict Separation 3: `StdCtxEquiv ⊊ ValidEquiv` -/

/-- **Strictness Theorem 3 (`StdCtxEquiv ⊊ ValidEquiv`)**:
There exist Draft 2020-12 schemas that validate the exact same JSON values (`ValidEquiv`), yet
are strictly separated by a standard `unevaluatedProperties` context (`¬ StdCtxEquiv`).
Concretely, `{"properties": {"a": true}}` vs `{"not": {"not": {"properties": {"a": true}}}}`. -/
theorem stdCtxEquiv_strictly_finer_validEquiv :
    ∃ s1 s2 : Schema,
      ValidEquiv Specification.draft202012 s1 s2 ∧
      ¬ StdCtxEquiv Specification.draft202012 s1 s2 := by
  let s1 : Schema := .obj { properties := some [("a", .bool true)] }
  let s2 : Schema := .obj { «not» := some (.obj { «not» := some s1 }) }
  refine ⟨s1, s2, ?_, ?_⟩
  · intro reg _ baseUri scope v _
    dsimp only
    let c := mkScopeCtx JsonPointer.empty baseUri Specification.draft202012 scope
    have hc1 : c.enterSubschema reg [] s1 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    have hc2 : c.enterSubschema reg [] s2 = c := enterSubschema_of_noRootId_fa reg c _ rfl
    rw [hc1, hc2]
    rcases evalFuel_prop_true reg 0 c "a" v with ⟨r1, hr1, hr1v, _⟩
    have hr2 := evalFuel_not_not_prop_true reg 0 c "a" v
    exact ⟨fun _ => ⟨EvalOutcome.pass [], ⟨4, hr2⟩, rfl⟩,
           fun _ => ⟨r1, ⟨2, hr1⟩, hr1v⟩⟩
  · intro hstd
    let fsA : List (String × Value) := [("a", .null)]
    let scope := DynamicScope.singleton "" Specification.draft202012
    have hloc := (draft202012_std_full_abstraction.mpr hstd)
      Registry.empty registryNoSpoofedUnknown_empty "" scope
      (.obj fsA) (by rw [Value.wellFormed_obj_iff]; exact ⟨by simp [fsA, Value.UniqueKeys], by simp [fsA, Value.WellFormed]⟩)
    dsimp only at hloc
    let c := mkScopeCtx JsonPointer.empty "" Specification.draft202012 scope
    have hc1 : c.enterSubschema Registry.empty [] s1 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    have hc2 : c.enterSubschema Registry.empty [] s2 = c := enterSubschema_of_noRootId_fa _ _ _ rfl
    rw [hc1, hc2] at hloc
    rcases evalFuel_prop_true Registry.empty 0 c "a" (.obj fsA) with ⟨o1, ho1, hv1, hp1ev⟩
    have ho2 := evalFuel_not_not_prop_true Registry.empty 0 c "a" (.obj fsA)
    have hp1 : Annotation.isPropEvaluatedAt o1.annotations JsonPointer.empty "a" = true :=
      hp1ev rfl fsA rfl rfl
    have hp2 : Annotation.isPropEvaluatedAt (EvalOutcome.pass []).annotations JsonPointer.empty "a" = false := rfl
    rcases hloc.1 o1 ⟨2, ho1⟩ with ⟨o2', ho2', _, han⟩
    have heq := evaluatesTo_det ho2' ⟨4, ho2⟩
    subst heq
    have hbad := han hv1 "a" ⟨.null, List.mem_cons_self⟩
    dsimp only [c, mkScopeCtx] at hbad
    rw [hp1, hp2] at hbad; cases hbad

end Jsonschema.Spec
