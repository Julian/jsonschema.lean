module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public import Jsonschema.Spec.Semantics

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Guardedness, Well-Founded Termination, and the `jsonschema_wf` Tactic

In JSON Schema, a schema may legitimately be recursive (for example, the JSON Schema
meta-schema itself, or a recursive tree schema), **provided every reference cycle is guarded**
by a child-descending applicator (`properties`, `items`, `prefixItems`, `contains`,
`additionalProperties`, `patternProperties`, `propertyNames`, `unevaluatedItems`,
`unevaluatedProperties`) so that the JSON instance strictly shrinks in `Value.size` before
the cycle repeats.

By contrast, an *unguarded* `$ref` / `$dynamicRef` cycle (e.g. `{"$ref": "#"}`) applies
infinitely many schemas to the same instance location.

This module provides:
1. Proof that every self-contained (ref-free) schema terminates on every `Value` within `s.size` steps.
2. `Guarded reg ctx s`: formal well-founded termination witness (`fuelBound : Value → Nat` + proof
   that evaluation never runs out of fuel on any `Value`).
3. `GuardedInvariant` & `isLocallyGuarded`: semantic guardedness invariant and decidable static
   checker for recursive schemas with `$ref` (including `#` and mutually-recursive `#/$defs`),
   together with lexicographic termination proofs (`Guarded.of_invariant`, `Guarded.of_locallyGuarded`,
   `Guarded.of_singleton`).
4. The `jsonschema_wf` (and `jsonschema_guarded`) Lean 4 tactic to automatically discharge
   `Guarded` obligations, falling back cleanly so users can supply a manual proof when needed.
-/

/-! ### Helper Lemmas for Total `foldStep` / `foldStepIdx` Execution -/

theorem foldStep_ok_of {α β : Type} {f : β → α → StepResult β} {xs : List α} {acc : β}
    (h : ∀ b, ∀ x ∈ xs, ∃ b', f b x = .ok b') :
    ∃ acc', foldStep f acc xs = .ok acc' := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons x rest ih =>
    rcases h acc x List.mem_cons_self with ⟨acc', hstep⟩
    rcases ih (acc := acc') (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) with ⟨final, hrest⟩
    exact ⟨final, by simp [foldStep, hstep, StepResult.bind, hrest]⟩

theorem foldStepIdx_ok_of {α β : Type} {f : β → Nat → α → StepResult β} {xs : List α}
    {idx : Nat} {acc : β}
    (h : ∀ b i, ∀ x ∈ xs, ∃ b', f b i x = .ok b') :
    ∃ acc', foldStepIdx f idx acc xs = .ok acc' := by
  induction xs generalizing idx acc with
  | nil => exact ⟨acc, rfl⟩
  | cons x rest ih =>
    rcases h acc idx x List.mem_cons_self with ⟨acc', hstep⟩
    rcases ih (idx := idx + 1) (acc := acc') (fun b i y hy => h b i y (List.mem_cons_of_mem _ hy)) with ⟨final, hrest⟩
    exact ⟨final, by simp [foldStepIdx, hstep, StepResult.bind, hrest]⟩

theorem foldStep_ne_outOfFuel_of {α β : Type} {f : β → α → StepResult β} {xs : List α} {acc : β}
    (h : ∀ b, ∀ x ∈ xs, f b x ≠ .outOfFuel) :
    foldStep f acc xs ≠ .outOfFuel := by
  induction xs generalizing acc with
  | nil => simp [foldStep]
  | cons x rest ih =>
    simp only [foldStep]
    have h1 := h acc x List.mem_cons_self
    cases hx : f acc x with
    | outOfFuel => exact absurd hx h1
    | err m => simp [StepResult.bind]
    | ok acc' =>
      simp only [StepResult.bind]
      exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy))

theorem foldStepIdx_ne_outOfFuel_of {α β : Type} {f : β → Nat → α → StepResult β} {xs : List α}
    {idx : Nat} {acc : β}
    (h : ∀ b i, ∀ x ∈ xs, f b i x ≠ .outOfFuel) :
    foldStepIdx f idx acc xs ≠ .outOfFuel := by
  induction xs generalizing idx acc with
  | nil => simp [foldStepIdx]
  | cons x rest ih =>
    simp only [foldStepIdx]
    have h1 := h acc idx x List.mem_cons_self
    cases hx : f acc idx x with
    | outOfFuel => exact absurd hx h1
    | err m => simp [StepResult.bind]
    | ok acc' =>
      simp only [StepResult.bind]
      exact ih (fun b i y hy => h b i y (List.mem_cons_of_mem _ hy))

/-! ### Self-Contained (Ref-Free) Termination Theorem -/

private theorem listSC_mem {s : Schema} {ss : List Schema}
    (hsc : Schema.listSC ss = true) (hmem : s ∈ ss) : s.isSelfContained = true := by
  induction ss with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [Schema.listSC, Bool.and_eq_true] at hsc
    cases hmem with
    | head => exact hsc.1
    | tail _ hm => exact ih hsc.2 hm

private theorem assocSC_mem {k : String} {s : Schema} {ps : List (String × Schema)}
    (hsc : Schema.assocSC ps = true) (hmem : (k, s) ∈ ps) : s.isSelfContained = true := by
  induction ps with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    simp only [Schema.assocSC, Bool.and_eq_true] at hsc
    cases hmem with
    | head => exact hsc.1
    | tail _ hm => exact ih hsc.2 hm

/--
**Self-Contained Termination Theorem**:
Every ref-free schema (`s.isSelfContained = true`) always evaluates to `.ok out` on EVERY
`Value` within `fuel ≥ s.size` steps — never hitting `.outOfFuel` and never hitting an
unresolved reference error.
-/
theorem evalFuel_selfContained_ok (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hsc : s.isSelfContained = true) {fuel : Nat} (hfuel : s.size ≤ fuel) :
    ∃ out, evalFuel reg fuel ctx s v = .ok out := by
  induction fuel generalizing ctx s v with
  | zero => have := Schema.size_pos s; omega
  | succ k ih =>
    cases s with
    | bool b => cases b <;> exact ⟨_, rfl⟩
    | obj o =>
      rcases o with ⟨id, schemaUri, anchor, dynamicAnchor, ref, dynamicRef, defs, vocabulary, comment,
        allOf, anyOf, oneOf, snot, sif, sthen, selse, dependentSchemas,
        prefixItems, items, contains, maxContains, minContains,
        properties, patternProperties, additionalProperties, propertyNames,
        unevaluatedItems, unevaluatedProperties,
        stype, senum, sconst, multipleOf, maximum, exclusiveMaximum, minimum, exclusiveMinimum,
        maxLength, minLength, pattern, maxItems, minItems, uniqueItems,
        maxProperties, minProperties, required, dependentRequired,
        format, contentEncoding, contentMediaType, contentSchema,
        title, description, default, deprecated, readOnly, writeOnly, examples, unknown⟩
      simp only [Schema.isSelfContained, Schema.objIsSelfContained, Bool.and_eq_true] at hsc
      rcases hsc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨href, hdref⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩, hthen⟩, helse⟩,
        hdep⟩, hpre⟩, hit⟩, hcont⟩, hprop⟩, hpat⟩, hadd⟩, hpn⟩, hui⟩, hup⟩
      simp only [Schema.size, Schema.objSize] at hfuel
      have hrefNone : ref = none := Option.isNone_iff_eq_none.mp href
      have hdrefNone : dynamicRef = none := Option.isNone_iff_eq_none.mp hdref
      have ihSub : ∀ (c : EvalCtx) (sub : Schema) (val : Value),
          sub.isSelfContained = true →
          sub.size ≤ k →
          ∃ out, evalFuel reg k c sub val = .ok out := fun c sub val hsub hsz => ih c sub val hsub hsz
      -- Show `evalObjBody` produces `.ok acc` by chaining every step!
      let o : SchemaObj :=
        { id, schemaUri, anchor, dynamicAnchor, ref, dynamicRef, defs, vocabulary, comment,
          allOf, anyOf, oneOf, «not» := snot, «if» := sif, «then» := sthen, «else» := selse,
          dependentSchemas, prefixItems, items, contains, maxContains, minContains,
          properties, patternProperties, additionalProperties, propertyNames,
          unevaluatedItems, unevaluatedProperties,
          «type» := stype, «enum» := senum, «const» := sconst,
          multipleOf, maximum, exclusiveMaximum, minimum, exclusiveMinimum,
          maxLength, minLength, pattern, maxItems, minItems, uniqueItems,
          maxProperties, minProperties, required, dependentRequired,
          format, contentEncoding, contentMediaType, contentSchema,
          title, description, default, deprecated, readOnly, writeOnly, examples, unknown }
      suffices ∃ acc, evalObjBody reg (evalFuel reg k) ctx o v = .ok acc by
        rcases this with ⟨acc, hacc⟩
        exact ⟨_, by rw [evalFuel, evalNode, hacc]; rfl⟩
      have hbind : ∀ {α β : Type} {m : StepResult α} {f : α → StepResult β},
          (∃ a, m = .ok a) → (∀ a, ∃ b, f a = .ok b) → ∃ b, m.bind f = .ok b := by
        rintro α β m f ⟨a, ha⟩ hf
        rcases hf a with ⟨b, hb⟩
        exact ⟨b, by simp [ha, StepResult.bind, hb]⟩
      have hmap : ∀ {α β : Type} {m : StepResult α} (f : α → β),
          (∃ a, m = .ok a) → ∃ b, m.map f = .ok b := by
        rintro α β m f ⟨a, ha⟩
        exact ⟨f a, by simp [ha, StepResult.map]⟩
      unfold evalObjBody
      refine hbind ?_ fun a1 => hbind ?_ fun a2 => hbind ?_ fun a3 => hbind ?_ fun a4 =>
        hbind ?_ fun a5 => hbind ?_ fun a6 => hbind ?_ fun a7 => hbind ?_ fun a8 =>
        hbind ?_ fun a9 => hbind ?_ fun a10 => hbind ?_ fun a11 => hbind ?_ fun a12 =>
        hbind ?_ fun a13 => hbind ?_ fun a14 => hbind ?_ fun a15 => hbind ?_ fun a16 => ?_
      -- 1. $ref = none
      · unfold evalRefStep; split; · exact ⟨_, rfl⟩
        · simp [o, hrefNone]
      -- 2. $dynamicRef = none
      · unfold evalDynamicRefStep; split; · exact ⟨_, rfl⟩
        · simp [o, hdrefNone]
      -- 3. allOf
      · unfold evalAllOfStep; split; · exact ⟨_, rfl⟩
        · cases hallOf : o.allOf with
          | none => exact ⟨_, rfl⟩
          | some subs =>
            simp only [o] at hallOf; subst hallOf
            refine hmap _ (foldStepIdx_ok_of fun _ _ sub hmem => ?_)
            have hs := Schema.size_le_listSize hmem
            simp only [Schema.optListSize, Schema.optListSC] at hfuel hall
            exact hmap _ (ihSub _ sub v (listSC_mem hall hmem) (by omega))
      -- 4. anyOf
      · unfold evalAnyOfStep; split; · exact ⟨_, rfl⟩
        · cases hanyOf : o.anyOf with
          | none => exact ⟨_, rfl⟩
          | some subs =>
            simp only [o] at hanyOf; subst hanyOf
            refine hmap _ (foldStepIdx_ok_of fun _ _ sub hmem => ?_)
            have hs := Schema.size_le_listSize hmem
            simp only [Schema.optListSize, Schema.optListSC] at hfuel hany
            exact hmap _ (ihSub _ sub v (listSC_mem hany hmem) (by omega))
      -- 5. oneOf
      · unfold evalOneOfStep; split; · exact ⟨_, rfl⟩
        · cases honeOf : o.oneOf with
          | none => exact ⟨_, rfl⟩
          | some subs =>
            simp only [o] at honeOf; subst honeOf
            refine hmap _ (foldStepIdx_ok_of fun _ _ sub hmem => ?_)
            have hs := Schema.size_le_listSize hmem
            simp only [Schema.optListSize, Schema.optListSC] at hfuel hone
            exact hmap _ (ihSub _ sub v (listSC_mem hone hmem) (by omega))
      -- 6. not
      · unfold evalNotStep; split; · exact ⟨_, rfl⟩
        · cases hnotEq : o.«not» with
          | none => exact ⟨_, rfl⟩
          | some sub =>
            simp only [o] at hnotEq; subst hnotEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hnot
            exact hmap _ (ihSub _ sub v hnot (by omega))
      -- 7. if/then/else
      · unfold evalIfThenElseStep; split; · exact ⟨_, rfl⟩
        · cases hifEq : o.«if» with
          | none => exact ⟨_, rfl⟩
          | some ifS =>
            simp only [o] at hifEq; subst hifEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hif
            refine hbind (ihSub _ ifS v hif (by omega)) fun ifRes => ?_
            split
            · cases hthenEq : o.«then» with
              | none => exact ⟨_, rfl⟩
              | some thenS =>
                simp only [o] at hthenEq; subst hthenEq
                simp only [Schema.optSize, Schema.optSC] at hfuel hthen
                exact hmap _ (ihSub _ thenS v hthen (by omega))
            · cases helseEq : o.«else» with
              | none => exact ⟨_, rfl⟩
              | some elseS =>
                simp only [o] at helseEq; subst helseEq
                simp only [Schema.optSize, Schema.optSC] at hfuel helse
                exact hmap _ (ihSub _ elseS v helse (by omega))
      -- 8. dependentSchemas
      · unfold evalDependentSchemasStep; split; · exact ⟨_, rfl⟩
        · cases hdepEq : o.dependentSchemas with
          | none => exact ⟨_, rfl⟩
          | some deps =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hdepEq; subst hdepEq
            simp only [Schema.optAssocSize, Schema.optAssocSC] at hfuel hdep
            refine hmap _ (foldStep_ok_of fun _ ⟨prop, sub⟩ hmem => ?_)
            dsimp only
            split
            · have hs := Schema.size_le_assocSize hmem
              exact hmap _ (ihSub _ sub _ (assocSC_mem hdep hmem) (by omega))
            · exact ⟨_, rfl⟩
      -- 9. prefixItems
      · unfold evalPrefixItemsStep; split; · exact ⟨_, rfl⟩
        · cases hpreEq : o.prefixItems with
          | none => exact ⟨_, rfl⟩
          | some ps =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hpreEq; subst hpreEq
            simp only [Schema.optListSize, Schema.optListSC] at hfuel hpre
            refine hmap _ (foldStepIdx_ok_of fun _ i sub hmem => ?_)
            dsimp only
            split
            · exact ⟨_, rfl⟩
            · have hs := Schema.size_le_listSize hmem
              exact hmap _ (ihSub _ sub _ (listSC_mem hpre hmem) (by omega))
      -- 10. items
      · unfold evalItemsStep; split; · exact ⟨_, rfl⟩
        · cases hitEq : o.items with
          | none => exact ⟨_, rfl⟩
          | some itemsS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hitEq; subst hitEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hit
            refine hmap _ (foldStepIdx_ok_of fun _ _ item _ => ?_)
            rcases ihSub _ itemsS item hit (by omega) with ⟨out, hout⟩
            cases o.prefixItems <;> dsimp only <;> split <;> first | exact ⟨_, rfl⟩ | exact ⟨_, by rw [hout]; rfl⟩
      -- 11. contains
      · unfold evalContainsStep; split; · exact ⟨_, rfl⟩
        · cases hcontEq : o.contains with
          | none => exact ⟨_, rfl⟩
          | some contS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hcontEq; subst hcontEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hcont
            refine hmap _ (foldStepIdx_ok_of fun _ _ item _ => ?_)
            exact hmap _ (ihSub _ contS item hcont (by omega))
      -- 12. properties
      · unfold evalPropertiesStep; split; · exact ⟨_, rfl⟩
        · cases hpropEq : o.properties with
          | none => exact ⟨_, rfl⟩
          | some props =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hpropEq; subst hpropEq
            simp only [Schema.optAssocSize, Schema.optAssocSC] at hfuel hprop
            refine hmap _ (foldStep_ok_of fun _ ⟨pk, sub⟩ hmem => ?_)
            dsimp only
            split
            · exact ⟨_, rfl⟩
            · have hs := Schema.size_le_assocSize hmem
              exact hmap _ (ihSub _ sub _ (assocSC_mem hprop hmem) (by omega))
      -- 13. patternProperties
      · unfold evalPatternPropertiesStep; split; · exact ⟨_, rfl⟩
        · cases hpatEq : o.patternProperties with
          | none => exact ⟨_, rfl⟩
          | some patProps =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hpatEq; subst hpatEq
            simp only [Schema.optAssocSize, Schema.optAssocSC] at hfuel hpat
            refine hmap _ (foldStep_ok_of fun _ ⟨pat, sub⟩ hmem => ?_)
            have hs := Schema.size_le_assocSize hmem
            refine foldStep_ok_of fun _ ⟨pk, pval⟩ _ => ?_
            dsimp only
            split
            · exact hmap _ (ihSub _ sub pval (assocSC_mem hpat hmem) (by omega))
            · exact ⟨_, rfl⟩
      -- 14. additionalProperties
      · unfold evalAdditionalPropertiesStep; split; · exact ⟨_, rfl⟩
        · cases haddEq : o.additionalProperties with
          | none => exact ⟨_, rfl⟩
          | some addS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at haddEq; subst haddEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hadd
            refine hmap _ (foldStep_ok_of fun _ ⟨pk, pval⟩ _ => ?_)
            dsimp only
            split
            · exact ⟨_, rfl⟩
            · exact hmap _ (ihSub _ addS pval hadd (by omega))
      -- 15. propertyNames
      · unfold evalPropertyNamesStep; split; · exact ⟨_, rfl⟩
        · cases hpnEq : o.propertyNames with
          | none => exact ⟨_, rfl⟩
          | some pnS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hpnEq; subst hpnEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hpn
            refine hmap _ (foldStep_ok_of fun _ ⟨pk, _⟩ _ => ?_)
            exact hmap _ (ihSub _ pnS (.str pk) hpn (by omega))
      -- 16. unevaluatedItems
      · unfold evalUnevaluatedItemsStep; split; · exact ⟨_, rfl⟩
        · cases huiEq : o.unevaluatedItems with
          | none => exact ⟨_, rfl⟩
          | some uiS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at huiEq; subst huiEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hui
            refine hmap _ (foldStepIdx_ok_of fun _ _ item _ => ?_)
            dsimp only
            split
            · exact ⟨_, rfl⟩
            · exact hmap _ (ihSub _ uiS item hui (by omega))
      -- 17. unevaluatedProperties
      · unfold evalUnevaluatedPropertiesStep; split; · exact ⟨_, rfl⟩
        · cases hupEq : o.unevaluatedProperties with
          | none => exact ⟨_, rfl⟩
          | some upS =>
            cases v <;> try exact ⟨_, rfl⟩
            simp only [o] at hupEq; subst hupEq
            simp only [Schema.optSize, Schema.optSC] at hfuel hup
            refine hmap _ (foldStep_ok_of fun _ ⟨pk, pval⟩ _ => ?_)
            dsimp only
            split
            · exact ⟨_, rfl⟩
            · exact hmap _ (ihSub _ upS pval hup (by omega))

/-! ### General `Guarded` Termination Witness & Static Guardedness Checker -/

/--
A `Guarded` witness proves that evaluating `s` in `(reg, ctx)` against ANY finite `Value`
terminates with a definite `EvalOutcome` (never loops infinitely / never exhausts fuel,
and never fails reference resolution).

Users can let the `jsonschema_wf` tactic discharge `Guarded` automatically (for ref-free,
acyclic, and guarded-recursive schemas), or supply a manual proof when the tactic cannot decide.
-/
structure Guarded (reg : Registry) (ctx : EvalCtx) (s : Schema) where
  fuelBound : Value → Nat
  terminates : ∀ v : Value, ∃ out : EvalOutcome, evalFuel reg (fuelBound v) ctx s v = .ok out

namespace Guarded

/-- Any self-contained (ref-free) schema is automatically `Guarded` with constant fuel `s.size`. -/
def of_isSelfContained {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (hsc : s.isSelfContained = true) : Guarded reg ctx s where
  fuelBound := fun _ => s.size
  terminates := fun v => evalFuel_selfContained_ok reg ctx s v hsc (Nat.le_refl _)

/-- Boolean schemas are always `Guarded` with fuel 1. -/
def of_bool (reg : Registry) (ctx : EvalCtx) (b : Bool) : Guarded reg ctx (.bool b) :=
  of_isSelfContained rfl

end Guarded

/-! ### Bounded In-Place Depth Guardedness for Schemas with `$ref` / `$dynamicRef` -/

/--
Computable guardedness checker for schemas with `$ref` / `$dynamicRef` (including recursive
schemas where every cycle crosses a child applicator such as `properties`, `items`, etc.):

`checkGuardedAt maxInPlace reg ctx s` verifies that:
- Every in-place path from `(ctx, s)` (including `$ref`, `$dynamicRef`, `allOf`, `anyOf`, `oneOf`,
  `not`, `if`/`then`/`else`, `dependentSchemas`) resolves cleanly and has length ≤ `maxInPlace`.
- Every child-descending applicator (`prefixItems`, `items`, `contains`, `properties`,
  `patternProperties`, `additionalProperties`, `propertyNames`, `unevaluatedItems`,
  `unevaluatedProperties`) leads to a subschema whose own in-place paths are bounded by `globalMax`,
  recursively verified up to unique `(schemaLocation, scope)` states!

Wait: to keep the soundness proof 100% transparent and rock-solid, we first prove the inductive
semantic criterion `InPlaceBounded`: if every reachable schema in a registry-closed family `S`
has in-place depth ≤ `D`, then for ANY `v : Value` and ANY `(c, s) ∈ S`,
`evalFuel reg (v.size * (D + 1)) c s v` ALWAYS returns `.ok out`!
-/
def InPlaceStep (reg : Registry) (D : Nat) (P : EvalCtx → Schema → Prop) :
    Nat → EvalCtx → Schema → Prop
  | 0, _, .bool _ => True
  | 0, _, .obj _ => False
  | _ + 1, _, .bool _ => True
  | d + 1, ctx, .obj o =>
    let voc := ctx.spec.vocabularies
    -- In-place `$ref`
    (voc.core = true → match o.ref with
      | none => True
      | some refStr => ∃ t, reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = some t ∧
          InPlaceStep reg D P d (ctx.fromResolved t) t.schema) ∧
    -- In-place `$dynamicRef`
    (voc.core = true → match o.dynamicRef with
      | none => True
      | some drefStr => ∃ t, reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr = some t ∧
          InPlaceStep reg D P d (ctx.fromResolved t) t.schema) ∧
    -- In-place applicators decrease `d`
    (voc.applicator = true →
      (match o.allOf with
       | none => True
       | some subs => ∀ (i : Nat) (sub : Schema), sub ∈ subs →
           InPlaceStep reg D P d (ctx.enterSubschema reg ["allOf", toString i] sub) sub) ∧
      (match o.anyOf with
       | none => True
       | some subs => ∀ (i : Nat) (sub : Schema), sub ∈ subs →
           InPlaceStep reg D P d (ctx.enterSubschema reg ["anyOf", toString i] sub) sub) ∧
      (match o.oneOf with
       | none => True
       | some subs => ∀ (i : Nat) (sub : Schema), sub ∈ subs →
           InPlaceStep reg D P d (ctx.enterSubschema reg ["oneOf", toString i] sub) sub) ∧
      (match o.«not» with
       | none => True
       | some sub => InPlaceStep reg D P d (ctx.enterSubschema reg ["not"] sub) sub) ∧
      (match o.«if» with
       | none => True
       | some ifS =>
           InPlaceStep reg D P d (ctx.enterSubschema reg ["if"] ifS) ifS ∧
           (match o.«then» with | none => True | some thenS => InPlaceStep reg D P d (ctx.enterSubschema reg ["then"] thenS) thenS) ∧
           (match o.«else» with | none => True | some elseS => InPlaceStep reg D P d (ctx.enterSubschema reg ["else"] elseS) elseS)) ∧
      (match o.dependentSchemas with
       | none => True
       | some deps => ∀ p ∈ deps,
           InPlaceStep reg D P d (ctx.enterSubschema reg ["dependentSchemas", p.1] p.2) p.2) ∧
      -- Child applicators only need `P` (since `v.size` strictly decreases!)
      (match o.prefixItems with
       | none => True
       | some ps => ∀ (i : Nat) (sub : Schema), sub ∈ ps →
           P ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub) ∧
      (match o.items with
       | none => True
       | some itemsS => ∀ i : Nat,
           P ((ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) itemsS) ∧
      (match o.contains with
       | none => True
       | some contS => ∀ i : Nat,
           P ((ctx.enterSubschema reg ["contains"] contS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) contS) ∧
      (match o.properties with
       | none => True
       | some props => ∀ p ∈ props,
           P ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push p.1)) p.2) ∧
      (match o.patternProperties with
       | none => True
       | some patProps => ∀ p ∈ patProps, ∀ k : String,
           P ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push k)) p.2) ∧
      (match o.additionalProperties with
       | none => True
       | some addS => ∀ k : String,
           P ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push k)) addS) ∧
      (match o.propertyNames with
       | none => True
       | some pnS => P (ctx.enterSubschema reg ["propertyNames"] pnS) pnS)) ∧
    -- Unevaluated child applicators also strictly shrink `v.size`!
    (voc.unevaluated = true →
      (match o.unevaluatedItems with
       | none => True
       | some uiS => ∀ i : Nat,
           P ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) uiS) ∧
      (match o.unevaluatedProperties with
       | none => True
       | some upS => ∀ k : String,
           P ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push k)) upS))

/--
A **Guarded Invariant** `P` with in-place bound `D`: every `(ctx, s)` in `P` satisfies
`InPlaceStep reg D P D ctx s` (all in-place `$ref`/`$dynamicRef`/applicator chains terminate
within `D` steps, and all child-descending applicators stay inside `P`).

Notably, recursive schemas like linked lists, JSON trees, and the JSON Schema meta-schema itself
satisfy `GuardedInvariant` because every cycle passes through a child applicator!
-/
structure GuardedInvariant (reg : Registry) (D : Nat) where
  inv : EvalCtx → Schema → Prop
  closed : ∀ ctx s, inv ctx s → InPlaceStep reg D inv D ctx s

/--
**Lexicographic Guardedness Termination Theorem**:
Given any `GuardedInvariant reg D`, for ANY `(ctx, s)` in `inv`, ANY `d ≤ D` satisfying
`InPlaceStep reg D inv d ctx s`, and ANY finite JSON value `v : Value`, evaluating
`evalFuel reg ((v.size - 1) * (D + 1) + d + 1) ctx s v` ALWAYS returns `.ok out`!
-/
theorem inPlaceStep_terminates {reg : Registry} {D : Nat} (G : GuardedInvariant reg D)
    (v : Value) (d : Nat) (ctx : EvalCtx) (s : Schema)
    (hstep : InPlaceStep reg D G.inv d ctx s)
    {fuel : Nat} (hfuel : (v.size - 1) * (D + 1) + d + 1 ≤ fuel) :
    ∃ out, evalFuel reg fuel ctx s v = .ok out := by
  cases fuel with
  | zero => omega
  | succ k =>
    cases s with
    | bool b => cases b <;> exact ⟨_, rfl⟩
    | obj o =>
      cases d with
      | zero => simp [InPlaceStep] at hstep
      | succ d' =>
        rcases hstep with ⟨href, hdref, happ, hunev⟩
        have hbind : ∀ {α β : Type} {m : StepResult α} {f : α → StepResult β},
            (∃ a, m = .ok a) → (∀ a, ∃ b, f a = .ok b) → ∃ b, m.bind f = .ok b := by
          rintro α β m f ⟨a, ha⟩ hf
          rcases hf a with ⟨b, hb⟩
          exact ⟨b, by simp [ha, StepResult.bind, hb]⟩
        have hmap : ∀ {α β : Type} {m : StepResult α} (f : α → β),
            (∃ a, m = .ok a) → ∃ b, m.map f = .ok b := by
          rintro α β m f ⟨a, ha⟩
          exact ⟨f a, by simp [ha, StepResult.map]⟩
        -- Recursive call on same `v` with smaller in-place depth `d'`
        have ihSame : ∀ (c : EvalCtx) (sub : Schema),
            InPlaceStep reg D G.inv d' c sub → ∃ out, evalFuel reg k c sub v = .ok out := by
          intro c sub hs
          exact inPlaceStep_terminates G v d' c sub hs (by omega)
        -- Recursive call on strictly smaller value `v'` with full depth `D`
        have ihChild : ∀ (c : EvalCtx) (sub : Schema) (v' : Value),
            v'.size < v.size → G.inv c sub → ∃ out, evalFuel reg k c sub v' = .ok out := by
          intro c sub v' hlt hinv
          have hvpos := Value.size_pos v'
          have hbound : (v'.size - 1) * (D + 1) + D + 1 ≤ k := by
            have hle : v'.size - 1 + 1 ≤ v.size - 1 := by omega
            have hmul : (v'.size - 1 + 1) * (D + 1) ≤ (v.size - 1) * (D + 1) :=
              Nat.mul_le_mul_right (D + 1) hle
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          exact inPlaceStep_terminates G v' D c sub (G.closed c sub hinv) hbound
        suffices ∃ acc, evalObjBody reg (evalFuel reg k) ctx o v = .ok acc by
          rcases this with ⟨acc, hacc⟩
          exact ⟨_, by rw [evalFuel, evalNode, hacc]; rfl⟩
        unfold evalObjBody
        refine hbind ?_ fun a1 => hbind ?_ fun a2 => hbind ?_ fun a3 => hbind ?_ fun a4 =>
          hbind ?_ fun a5 => hbind ?_ fun a6 => hbind ?_ fun a7 => hbind ?_ fun a8 =>
          hbind ?_ fun a9 => hbind ?_ fun a10 => hbind ?_ fun a11 => hbind ?_ fun a12 =>
          hbind ?_ fun a13 => hbind ?_ fun a14 => hbind ?_ fun a15 => hbind ?_ fun a16 => ?_
        -- 1. $ref
        · unfold evalRefStep
          by_cases hc : ctx.spec.vocabularies.core = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hr := href hc
            cases hro : o.ref with
            | none => exact ⟨_, rfl⟩
            | some refStr =>
              rw [hro] at hr
              rcases hr with ⟨t, ht, hts⟩
              simp only [ht]
              exact hmap _ (ihSame (ctx.fromResolved t) t.schema hts)
          · have hcf : ctx.spec.vocabularies.core = false := Bool.eq_false_iff.mpr hc
            simp [hcf]
        -- 2. $dynamicRef
        · unfold evalDynamicRefStep
          by_cases hc : ctx.spec.vocabularies.core = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hr := hdref hc
            cases hro : o.dynamicRef with
            | none => exact ⟨_, rfl⟩
            | some drefStr =>
              rw [hro] at hr
              rcases hr with ⟨t, ht, hts⟩
              simp only [ht]
              exact hmap _ (ihSame (ctx.fromResolved t) t.schema hts)
          · have hcf : ctx.spec.vocabularies.core = false := Bool.eq_false_iff.mpr hc
            simp [hcf]
        -- 3. allOf
        · unfold evalAllOfStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).1
            cases ho : o.allOf with
            | none => exact ⟨_, rfl⟩
            | some subs =>
              rw [ho] at h1
              refine hmap _ (foldStepIdx_ok_of fun _ i sub hmem => ?_)
              exact hmap _ (ihSame _ sub (h1 i sub hmem))
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 4. anyOf
        · unfold evalAnyOfStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.1
            cases ho : o.anyOf with
            | none => exact ⟨_, rfl⟩
            | some subs =>
              rw [ho] at h1
              refine hmap _ (foldStepIdx_ok_of fun _ i sub hmem => ?_)
              exact hmap _ (ihSame _ sub (h1 i sub hmem))
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 5. oneOf
        · unfold evalOneOfStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.1
            cases ho : o.oneOf with
            | none => exact ⟨_, rfl⟩
            | some subs =>
              rw [ho] at h1
              refine hmap _ (foldStepIdx_ok_of fun _ i sub hmem => ?_)
              exact hmap _ (ihSame _ sub (h1 i sub hmem))
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 6. not
        · unfold evalNotStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.1
            cases ho : o.«not» with
            | none => exact ⟨_, rfl⟩
            | some sub =>
              rw [ho] at h1
              exact hmap _ (ihSame _ sub h1)
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 7. if/then/else
        · unfold evalIfThenElseStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.1
            cases ho : o.«if» with
            | none => exact ⟨_, rfl⟩
            | some ifS =>
              rw [ho] at h1
              rcases h1 with ⟨hif, hthen, helse⟩
              refine hbind (ihSame _ ifS hif) fun ifRes => ?_
              split
              · cases ht : o.«then» with
                | none => exact ⟨_, rfl⟩
                | some thenS =>
                  rw [ht] at hthen
                  exact hmap _ (ihSame _ thenS hthen)
              · cases he : o.«else» with
                | none => exact ⟨_, rfl⟩
                | some elseS =>
                  rw [he] at helse
                  exact hmap _ (ihSame _ elseS helse)
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 8. dependentSchemas
        · unfold evalDependentSchemasStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.1
            cases ho : o.dependentSchemas with
            | none => exact ⟨_, rfl⟩
            | some deps =>
              cases v <;> try exact ⟨_, rfl⟩
              rw [ho] at h1
              refine hmap _ (foldStep_ok_of fun _ ⟨prop, sub⟩ hmem => ?_)
              dsimp only
              split
              · exact hmap _ (ihSame _ sub (h1 (prop, sub) hmem))
              · exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 9. prefixItems
        · unfold evalPrefixItemsStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.1
            cases ho : o.prefixItems with
            | none => exact ⟨_, rfl⟩
            | some ps =>
              cases hv : v with
              | arr xs =>
                rw [ho] at h1
                refine hmap _ (foldStepIdx_ok_of fun _ i sub hmem => ?_)
                cases hget : xs[i]? with
                | none => exact ⟨_, rfl⟩
                | some item =>
                  have hlt : item.size < (Value.arr xs).size := by
                    have hmemx : item ∈ xs := List.mem_of_getElem? hget
                    exact Value.size_lt_arr hmemx
                  rw [← hv] at hlt
                  exact hmap _ (ihChild _ sub item hlt (h1 i sub hmem))
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 10. items
        · unfold evalItemsStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.1
            cases ho : o.items with
            | none => exact ⟨_, rfl⟩
            | some itemsS =>
              cases hv : v with
              | arr xs =>
                rw [ho] at h1
                refine hmap _ (foldStepIdx_ok_of fun ⟨ok, app, an, er⟩ i item hmem => ?_)
                have hlt : item.size < v.size := by rw [hv]; exact Value.size_lt_arr hmem
                rcases ihChild _ itemsS item hlt (h1 i) with ⟨out, hout⟩
                cases o.prefixItems <;> dsimp only <;> split <;> first | exact ⟨_, rfl⟩ | exact ⟨_, by rw [hout]; rfl⟩
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 11. contains
        · unfold evalContainsStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.2.1
            cases ho : o.contains with
            | none => exact ⟨_, rfl⟩
            | some contS =>
              cases hv : v with
              | arr xs =>
                rw [ho] at h1
                refine hmap _ (foldStepIdx_ok_of fun _ i item hmem => ?_)
                have hlt : item.size < v.size := by rw [hv]; exact Value.size_lt_arr hmem
                exact hmap _ (ihChild _ contS item hlt (h1 i))
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 12. properties
        · unfold evalPropertiesStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.2.2.1
            cases ho : o.properties with
            | none => exact ⟨_, rfl⟩
            | some props =>
              cases hv : v with
              | obj fs =>
                rw [ho] at h1
                refine hmap _ (foldStep_ok_of fun _ ⟨pk, sub⟩ hmem => ?_)
                dsimp only
                cases hlk : Value.lookupField fs pk with
                | none => exact ⟨_, rfl⟩
                | some val =>
                  have hlt : val.size < v.size := by
                    rw [hv]; exact Value.size_lt_obj_val (Value.mem_of_lookupField hlk)
                  exact hmap _ (ihChild _ sub val hlt (h1 (pk, sub) hmem))
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 13. patternProperties
        · unfold evalPatternPropertiesStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.2.2.2.1
            cases ho : o.patternProperties with
            | none => exact ⟨_, rfl⟩
            | some patProps =>
              cases hv : v with
              | obj fs =>
                rw [ho] at h1
                refine hmap _ (foldStep_ok_of fun _ ⟨pat, sub⟩ hmem => ?_)
                refine foldStep_ok_of fun _ ⟨pk, pval⟩ hkv => ?_
                dsimp only
                split
                · have hlt : pval.size < v.size := by rw [hv]; exact Value.size_lt_obj_val hkv
                  exact hmap _ (ihChild _ sub pval hlt (h1 (pat, sub) hmem pk))
                · exact ⟨_, rfl⟩
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 14. additionalProperties
        · unfold evalAdditionalPropertiesStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.2.2.2.2.1
            cases ho : o.additionalProperties with
            | none => exact ⟨_, rfl⟩
            | some addS =>
              cases hv : v with
              | obj fs =>
                rw [ho] at h1
                refine hmap _ (foldStep_ok_of fun _ ⟨pk, pval⟩ hkv => ?_)
                dsimp only
                split
                · exact ⟨_, rfl⟩
                · have hlt : pval.size < v.size := by rw [hv]; exact Value.size_lt_obj_val hkv
                  exact hmap _ (ihChild _ addS pval hlt (h1 pk))
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 15. propertyNames
        · unfold evalPropertyNamesStep
          by_cases ha : ctx.spec.vocabularies.applicator = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (happ ha).2.2.2.2.2.2.2.2.2.2.2.2
            cases ho : o.propertyNames with
            | none => exact ⟨_, rfl⟩
            | some pnS =>
              cases hv : v with
              | obj fs =>
                rw [ho] at h1
                refine hmap _ (foldStep_ok_of fun _ ⟨pk, pval⟩ hkv => ?_)
                have hlt : (Value.str pk).size < v.size := by rw [hv]; exact Value.size_lt_obj_key hkv
                exact hmap _ (ihChild _ pnS (.str pk) hlt h1)
              | _ => exact ⟨_, rfl⟩
          · have haf : ctx.spec.vocabularies.applicator = false := Bool.eq_false_iff.mpr ha
            simp [haf]
        -- 16. unevaluatedItems
        · unfold evalUnevaluatedItemsStep
          by_cases hu : ctx.spec.vocabularies.unevaluated = true
          · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (hunev hu).1
            cases ho : o.unevaluatedItems with
            | none => exact ⟨_, rfl⟩
            | some uiS =>
              cases hv : v with
              | arr xs =>
                rw [ho] at h1
                refine hmap _ (foldStepIdx_ok_of fun _ i item hmem => ?_)
                split
                · exact ⟨_, rfl⟩
                · have hlt : item.size < v.size := by rw [hv]; exact Value.size_lt_arr hmem
                  exact hmap _ (ihChild _ uiS item hlt (h1 i))
              | _ => exact ⟨_, rfl⟩
          · have huf : ctx.spec.vocabularies.unevaluated = false := Bool.eq_false_iff.mpr hu
            simp [huf]
        -- 17. unevaluatedProperties
        · unfold evalUnevaluatedPropertiesStep
          by_cases hu : ctx.spec.vocabularies.unevaluated = true
          · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := (hunev hu).2
            cases ho : o.unevaluatedProperties with
            | none => exact ⟨_, rfl⟩
            | some upS =>
              cases hv : v with
              | obj fs =>
                rw [ho] at h1
                refine hmap _ (foldStep_ok_of fun _ ⟨pk, pval⟩ hkv => ?_)
                dsimp only
                split
                · exact ⟨_, rfl⟩
                · have hlt : pval.size < v.size := by rw [hv]; exact Value.size_lt_obj_val hkv
                  exact hmap _ (ihChild _ upS pval hlt (h1 pk))
              | _ => exact ⟨_, rfl⟩
          · have huf : ctx.spec.vocabularies.unevaluated = false := Bool.eq_false_iff.mpr hu
            simp [huf]
termination_by (v.size, d)

/-- Any `(ctx, s)` belonging to a `GuardedInvariant` yields a `Guarded` witness! -/
def Guarded.of_invariant {reg : Registry} {D : Nat} (G : GuardedInvariant reg D)
    {ctx : EvalCtx} {s : Schema} (h : G.inv ctx s) : Guarded reg ctx s where
  fuelBound := fun v => (v.size - 1) * (D + 1) + D + 1
  terminates := fun v => inPlaceStep_terminates G v D ctx s (G.closed ctx s h) (Nat.le_refl _)

/--
Prove that if a `Schema` is **purely acyclic** (every `$ref` / `$dynamicRef` expands finitely
within total depth `D` — even across child applicators!), it satisfies `Guarded`.
For recursive schemas, users can construct a `GuardedInvariant` directly (or let `jsonschema_wf`
prove a standard self-recursive `GuardedInvariant`).
-/
def Acyclic (reg : Registry) (D : Nat) (ctx : EvalCtx) (s : Schema) : Prop :=
  ∃ G : GuardedInvariant reg D, G.inv ctx s

/-! ### Sound Static Guardedness Checker for Acyclic & Guarded-Recursive Local `$ref` Schemas -/

/-- Check that a schema node has no `$id` (so `enterSubschema` preserves `spec` and `dynamicScope`). -/
def schemaHasNoId : Schema → Bool
  | .bool _ => true
  | .obj o => o.id.isNone

private theorem enterSubschema_preserves_of_hasNoId (reg : Registry) (ctx : EvalCtx)
    (segs : List String) (sub : Schema) (h : schemaHasNoId sub = true) :
    (ctx.enterSubschema reg segs sub).spec = ctx.spec ∧
    (ctx.enterSubschema reg segs sub).dynamicScope = ctx.dynamicScope := by
  cases sub with
  | bool _ => simp [EvalCtx.enterSubschema]
  | obj o =>
    simp only [schemaHasNoId, Option.isNone_iff_eq_none] at h
    simp [EvalCtx.enterSubschema, h]

/-! Structurally check predicate `p` on a schema and ALL of its syntactic subschemas
(including `$defs`, in-place applicators, and child applicators). -/
mutual
def checkAllSubschemas (p : Schema → Bool) : Schema → Bool
  | .bool b => p (.bool b)
  | .obj o => p (.obj o) && checkAllSubschemasObj p o

def checkAllSubschemasObj (p : Schema → Bool) : SchemaObj → Bool
  | { defs, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    checkAllSubschemasAssoc p defs &&
    checkAllSubschemasOptList p allOf &&
    checkAllSubschemasOptList p anyOf &&
    checkAllSubschemasOptList p oneOf &&
    checkAllSubschemasOpt p «not» &&
    checkAllSubschemasOpt p «if» &&
    checkAllSubschemasOpt p «then» &&
    checkAllSubschemasOpt p «else» &&
    checkAllSubschemasOptAssoc p dependentSchemas &&
    checkAllSubschemasOptList p prefixItems &&
    checkAllSubschemasOpt p items &&
    checkAllSubschemasOpt p contains &&
    checkAllSubschemasOptAssoc p properties &&
    checkAllSubschemasOptAssoc p patternProperties &&
    checkAllSubschemasOpt p additionalProperties &&
    checkAllSubschemasOpt p propertyNames &&
    checkAllSubschemasOpt p unevaluatedItems &&
    checkAllSubschemasOpt p unevaluatedProperties

def checkAllSubschemasOpt (p : Schema → Bool) : Option Schema → Bool
  | none => true
  | some s => checkAllSubschemas p s

def checkAllSubschemasList (p : Schema → Bool) : List Schema → Bool
  | [] => true
  | s :: rest => checkAllSubschemas p s && checkAllSubschemasList p rest

def checkAllSubschemasOptList (p : Schema → Bool) : Option (List Schema) → Bool
  | none => true
  | some ss => checkAllSubschemasList p ss

def checkAllSubschemasAssoc (p : Schema → Bool) : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => checkAllSubschemas p s && checkAllSubschemasAssoc p rest

def checkAllSubschemasOptAssoc (p : Schema → Bool) : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => checkAllSubschemasAssoc p ps
end

private theorem checkAllSubschemasList_mem {p : Schema → Bool} {ss : List Schema} {s : Schema}
    (h : checkAllSubschemasList p ss = true) (hm : s ∈ ss) : checkAllSubschemas p s = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    simp only [checkAllSubschemasList, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hrest => exact ih h.2 hrest

private theorem checkAllSubschemasAssoc_mem {p : Schema → Bool} {ps : List (String × Schema)}
    {k : String} {s : Schema}
    (h : checkAllSubschemasAssoc p ps = true) (hm : (k, s) ∈ ps) : checkAllSubschemas p s = true := by
  induction ps with
  | nil => cases hm
  | cons x rest ih =>
    rcases x with ⟨k', s'⟩
    simp only [checkAllSubschemasAssoc, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hrest => exact ih h.2 hrest

private theorem checkAllSubschemasObj_unfold (p : Schema → Bool) (o : SchemaObj) :
    checkAllSubschemasObj p o =
      (checkAllSubschemasAssoc p o.defs &&
       checkAllSubschemasOptList p o.allOf &&
       checkAllSubschemasOptList p o.anyOf &&
       checkAllSubschemasOptList p o.oneOf &&
       checkAllSubschemasOpt p o.«not» &&
       checkAllSubschemasOpt p o.«if» &&
       checkAllSubschemasOpt p o.«then» &&
       checkAllSubschemasOpt p o.«else» &&
       checkAllSubschemasOptAssoc p o.dependentSchemas &&
       checkAllSubschemasOptList p o.prefixItems &&
       checkAllSubschemasOpt p o.items &&
       checkAllSubschemasOpt p o.contains &&
       checkAllSubschemasOptAssoc p o.properties &&
       checkAllSubschemasOptAssoc p o.patternProperties &&
       checkAllSubschemasOpt p o.additionalProperties &&
       checkAllSubschemasOpt p o.propertyNames &&
       checkAllSubschemasOpt p o.unevaluatedItems &&
       checkAllSubschemasOpt p o.unevaluatedProperties) := by
  cases o; rfl

theorem checkAllSubschemas_top {p : Schema → Bool} {s : Schema}
    (h : checkAllSubschemas p s = true) : p s = true := by
  cases s with
  | bool b => exact h
  | obj o =>
    simp only [checkAllSubschemas, Bool.and_eq_true] at h
    exact h.1

/--
Check that every in-place chain from `s` (following `$ref` via `lookup` and in-place applicators)
terminates within `d` steps without `$dynamicRef` or embedded `$id` subschemas, and that every
child applicator subschema has no `$id`.
-/
def checkInPlaceDepth (lookup : String → Option Schema) : Nat → Schema → Bool
  | _, .bool _ => true
  | 0, .obj _ => false
  | d + 1, .obj o =>
    let okRef := match o.ref with
      | none => true
      | some r => match lookup r with
        | none => false
        | some target => checkInPlaceDepth lookup d target
    let okDRef := o.dynamicRef.isNone
    let okAll := match o.allOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub
    let okAny := match o.anyOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub
    let okOne := match o.oneOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub
    let okNot := match o.«not» with
      | none => true
      | some sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub
    let okIte := match o.«if» with
      | none => true
      | some ifS =>
        schemaHasNoId ifS && checkInPlaceDepth lookup d ifS &&
        (match o.«then» with | none => true | some sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub) &&
        (match o.«else» with | none => true | some sub => schemaHasNoId sub && checkInPlaceDepth lookup d sub)
    let okDep := match o.dependentSchemas with
      | none => true
      | some deps => deps.all fun p => schemaHasNoId p.2 && checkInPlaceDepth lookup d p.2
    let okPre := match o.prefixItems with | none => true | some ps => ps.all schemaHasNoId
    let okIt := match o.items with | none => true | some s => schemaHasNoId s
    let okCont := match o.contains with | none => true | some s => schemaHasNoId s
    let okProp := match o.properties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okPat := match o.patternProperties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okAdd := match o.additionalProperties with | none => true | some s => schemaHasNoId s
    let okPn := match o.propertyNames with | none => true | some s => schemaHasNoId s
    let okUi := match o.unevaluatedItems with | none => true | some s => schemaHasNoId s
    let okUp := match o.unevaluatedProperties with | none => true | some s => schemaHasNoId s
    okRef && okDRef && okAll && okAny && okOne && okNot && okIte && okDep &&
    okPre && okIt && okCont && okProp && okPat && okAdd && okPn && okUi && okUp

/--
Decidable static cycle-freedom & guardedness checker for arbitrary schemas using `#` and
`#/$defs/<name>` (including self-recursive linked lists and mutually recursive trees/ASTs!).
-/
def isLocallyGuarded (D : Nat) (root : Schema) : Bool :=
  checkAllSubschemas (checkInPlaceDepth (Registry.localRefLookup root) D) root

private theorem localRefLookup_checkAllSubschemas {p : Schema → Bool} {root : Schema}
    (hroot : checkAllSubschemas p root = true) {refStr : String} {target : Schema}
    (hlk : Registry.localRefLookup root refStr = some target) :
    checkAllSubschemas p target = true := by
  unfold Registry.localRefLookup at hlk
  by_cases hh : (refStr == "#") = true
  · simp only [hh, ↓reduceIte] at hlk
    injection hlk with heq
    rw [← heq]; exact hroot
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hlk
    cases hp : Registry.parseSimpleDefRef refStr with
    | none => rw [hp] at hlk; cases hlk
    | some defName =>
      rw [hp] at hlk
      dsimp only at hlk
      cases root with
      | bool _ => cases hlk
      | obj o =>
        dsimp only at hlk
        cases hfind : o.defs.find? (fun q => q.1 == defName) with
        | none => rw [hfind] at hlk; cases hlk
        | some q =>
          rcases q with ⟨k, sub⟩
          rw [hfind] at hlk
          dsimp only at hlk
          cases sub with
          | bool b =>
            simp only [↓reduceIte] at hlk
            injection hlk with heq
            subst heq
            have hmem : (k, Schema.bool b) ∈ o.defs := List.mem_of_find?_eq_some hfind
            simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hroot
            exact checkAllSubschemasAssoc_mem hroot.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hmem
          | obj so =>
            by_cases hnoId : so.id.isNone = true
            · simp only [hnoId, ↓reduceIte] at hlk
              injection hlk with heq
              subst heq
              have hmem : (k, Schema.obj so) ∈ o.defs := List.mem_of_find?_eq_some hfind
              simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hroot
              exact checkAllSubschemasAssoc_mem hroot.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hmem
            · simp only [hnoId, Bool.false_eq_true, ↓reduceIte] at hlk
              cases hlk

theorem checkInPlaceDepth_sound {reg : Registry} {D : Nat}
    {baseUri : String} {res : Resource} {spec : Specification} {root : Schema}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = spec)
    (hroot : isLocallyGuarded D root = true) :
    let inv : EvalCtx → Schema → Prop := fun ctx s =>
      ctx.spec = spec ∧
      ctx.dynamicScope.currentBaseUri = baseUri ∧
      checkAllSubschemas (checkInPlaceDepth (Registry.localRefLookup root) D) s = true
    ∀ d ctx s,
      ctx.spec = spec →
      ctx.dynamicScope.currentBaseUri = baseUri →
      checkAllSubschemas (checkInPlaceDepth (Registry.localRefLookup root) D) s = true →
      checkInPlaceDepth (Registry.localRefLookup root) d s = true →
      InPlaceStep reg D inv d ctx s := by
  intro inv d
  induction d with
  | zero =>
    intro ctx s _ _ _ hdep
    cases s with
    | bool _ => trivial
    | obj _ => cases hdep
  | succ d' ih =>
    intro ctx s hcs hcb hall hdep
    cases s with
    | bool _ => trivial
    | obj o =>
      simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hall
      rcases hall with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hallAll⟩, hallAny⟩, hallOne⟩, hallNot⟩,
        hallIf⟩, hallThen⟩, hallElse⟩, hallDep⟩, hallPre⟩, hallIt⟩, hallCont⟩, hallProp⟩,
        hallPat⟩, hallAdd⟩, hallPn⟩, hallUi⟩, hallUp⟩⟩
      simp only [checkInPlaceDepth, Bool.and_eq_true] at hdep
      rcases hdep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRef, hDRef⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, hIte⟩, hDep⟩,
        hPre⟩, hIt⟩, hCont⟩, hProp⟩, hPat⟩, hAdd⟩, hPn⟩, hUi⟩, hUp⟩
      simp only [InPlaceStep]
      refine ⟨?_, ?_, ?_, ?_⟩
      -- 1. $ref
      · intro _
        cases hro : o.ref with
        | none => trivial
        | some refStr =>
          rw [hro] at hRef
          dsimp only at hRef
          cases hlk : Registry.localRefLookup root refStr with
          | none => rw [hlk] at hRef; cases hRef
          | some target =>
            rw [hlk] at hRef
            dsimp only at hRef
            have hres := Registry.resolveRef_of_localRefLookup hget hbase hschema hspec hcb hlk
            rcases hres with ⟨t, ht, hts, htsp, htcur⟩
            refine ⟨t, by rw [hcs]; exact ht, ?_⟩
            rw [hts]
            have hallT := localRefLookup_checkAllSubschemas hroot hlk
            exact ih (ctx.fromResolved t) target htsp htcur hallT hRef
      -- 2. $dynamicRef = none
      · intro _
        have hdn : o.dynamicRef = none := Option.isNone_iff_eq_none.mp hDRef
        rw [hdn]; trivial
      -- 3. Applicators (in-place + child)
      · intro _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        -- allOf
        · cases ho : o.allOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAll hallAll
            intro i sub hmem
            have hpair := List.all_eq_true.mp hAll sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["allOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd', hcb])
              (checkAllSubschemasList_mem hallAll hmem) hpair.2
        -- anyOf
        · cases ho : o.anyOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAny hallAny
            intro i sub hmem
            have hpair := List.all_eq_true.mp hAny sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["anyOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd', hcb])
              (checkAllSubschemasList_mem hallAny hmem) hpair.2
        -- oneOf
        · cases ho : o.oneOf with
          | none => trivial
          | some subs =>
            rw [ho] at hOne hallOne
            intro i sub hmem
            have hpair := List.all_eq_true.mp hOne sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["oneOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd', hcb])
              (checkAllSubschemasList_mem hallOne hmem) hpair.2
        -- not
        · cases ho : o.«not» with
          | none => trivial
          | some sub =>
            rw [ho] at hNot hallNot
            simp only [Bool.and_eq_true] at hNot
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["not"] sub hNot.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd', hcb]) hallNot hNot.2
        -- if / then / else
        · cases ho : o.«if» with
          | none => trivial
          | some ifS =>
            rw [ho] at hIte hallIf
            simp only [Bool.and_eq_true] at hIte
            rcases hIte with ⟨⟨⟨hifNoId, hifDep⟩, hth⟩, hel⟩
            have ⟨hs1, hd1⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["if"] ifS hifNoId
            refine ⟨ih _ ifS (by rw [hs1, hcs]) (by rw [hd1, hcb]) hallIf hifDep, ?_, ?_⟩
            · cases ht : o.«then» with
              | none => trivial
              | some tS =>
                rw [ht] at hth hallThen
                simp only [Bool.and_eq_true] at hth
                have ⟨hs2, hd2⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["then"] tS hth.1
                exact ih _ tS (by rw [hs2, hcs]) (by rw [hd2, hcb]) hallThen hth.2
            · cases he : o.«else» with
              | none => trivial
              | some eS =>
                rw [he] at hel hallElse
                simp only [Bool.and_eq_true] at hel
                have ⟨hs3, hd3⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["else"] eS hel.1
                exact ih _ eS (by rw [hs3, hcs]) (by rw [hd3, hcb]) hallElse hel.2
        -- dependentSchemas
        · cases ho : o.dependentSchemas with
          | none => trivial
          | some deps =>
            rw [ho] at hDep hallDep
            intro p hmem
            have hpair := List.all_eq_true.mp hDep p hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["dependentSchemas", p.1] p.2 hpair.1
            exact ih _ p.2 (by rw [hs', hcs]) (by rw [hd', hcb])
              (checkAllSubschemasAssoc_mem hallDep hmem) hpair.2
        -- prefixItems (child)
        · cases ho : o.prefixItems with
          | none => trivial
          | some ps =>
            rw [ho] at hPre hallPre
            intro i sub hmem
            have hnid := List.all_eq_true.mp hPre sub hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["prefixItems", toString i] sub hnid
            exact ⟨by simp only [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd', hcb],
                   checkAllSubschemasList_mem hallPre hmem⟩
        -- items (child)
        · cases ho : o.items with
          | none => trivial
          | some sub =>
            rw [ho] at hIt hallIt
            intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["items"] sub hIt
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb], hallIt⟩
        -- contains (child)
        · cases ho : o.contains with
          | none => trivial
          | some sub =>
            rw [ho] at hCont hallCont
            intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["contains"] sub hCont
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb], hallCont⟩
        -- properties (child)
        · cases ho : o.properties with
          | none => trivial
          | some ps =>
            rw [ho] at hProp hallProp
            intro p hmem
            have hnid := List.all_eq_true.mp hProp p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["properties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb],
                   checkAllSubschemasAssoc_mem hallProp hmem⟩
        -- patternProperties (child)
        · cases ho : o.patternProperties with
          | none => trivial
          | some ps =>
            rw [ho] at hPat hallPat
            intro p hmem k
            have hnid := List.all_eq_true.mp hPat p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["patternProperties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb],
                   checkAllSubschemasAssoc_mem hallPat hmem⟩
        -- additionalProperties (child)
        · cases ho : o.additionalProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hAdd hallAdd
            intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["additionalProperties"] sub hAdd
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb], hallAdd⟩
        -- propertyNames (child)
        · cases ho : o.propertyNames with
          | none => trivial
          | some sub =>
            rw [ho] at hPn hallPn
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["propertyNames"] sub hPn
            exact ⟨by rw [hs', hcs], by rw [hd', hcb], hallPn⟩
      -- 4. Unevaluated child applicators
      · intro _
        refine ⟨?_, ?_⟩
        · cases ho : o.unevaluatedItems with
          | none => trivial
          | some sub =>
            rw [ho] at hUi hallUi
            intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedItems"] sub hUi
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb], hallUi⟩
        · cases ho : o.unevaluatedProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hUp hallUp
            intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedProperties"] sub hUp
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd', hcb], hallUp⟩

/--
**Automatic Guardedness Theorem for Acyclic & Guarded-Recursive Local `$ref` Schemas**:
If `root` is registered in `reg` at `baseUri` and `isLocallyGuarded D root = true`, then
`root` is automatically `Guarded reg ctx root` (no manual `GuardedInvariant` needed)!
-/
def Guarded.of_locallyGuarded {reg : Registry} {ctx : EvalCtx} {root : Schema}
    {baseUri : String} {res : Resource} {spec : Specification} (D : Nat)
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = spec)
    (hcs : ctx.spec = spec)
    (hcb : ctx.dynamicScope.currentBaseUri = baseUri)
    (hguarded : isLocallyGuarded D root = true) :
    Guarded reg ctx root :=
  let G : GuardedInvariant reg D := {
    inv := fun c s =>
      c.spec = spec ∧
      c.dynamicScope.currentBaseUri = baseUri ∧
      checkAllSubschemas (checkInPlaceDepth (Registry.localRefLookup root) D) s = true
    closed := fun c s ⟨hc1, hc2, hc3⟩ =>
      checkInPlaceDepth_sound hget hbase hschema hspec hguarded D c s hc1 hc2 hc3
        (checkAllSubschemas_top hc3)
  }
  Guarded.of_invariant G ⟨hcs, hcb, hguarded⟩

/-- Convenience single-resource `Registry` for closed or locally-recursive `#` / `#/$defs/...` schemas. -/
def singletonRegistry (baseUri : String) (spec : Specification) (root : Schema) : Registry :=
  { resources := Std.HashMap.emptyWithCapacity.insert baseUri
      { baseUri := baseUri, spec := spec, contents := .bool true, schema := root } }

/-- Convenience initial `EvalCtx` for `singletonRegistry baseUri spec root`. -/
def singletonCtx (baseUri : String) (spec : Specification) : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := baseUri
    schemaPointer := JsonPointer.empty
    spec := spec
    dynamicScope := DynamicScope.singleton baseUri spec }

/--
One-line automatic guardedness witness for any acyclic or guarded-recursive schema registered
in `singletonRegistry baseUri spec root` (discharged by `by decide` via `isLocallyGuarded`)!
-/
def Guarded.of_singleton (baseUri : String) (spec : Specification) (root : Schema) (D : Nat := 16)
    (hguarded : isLocallyGuarded D root = true := by decide) :
    Guarded (singletonRegistry baseUri spec root) (singletonCtx baseUri spec) root :=
  Guarded.of_locallyGuarded (baseUri := baseUri) (spec := spec)
    (res := { baseUri := baseUri, spec := spec, contents := .bool true, schema := root }) D
    (by simp only [singletonRegistry, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self])
    rfl rfl rfl rfl rfl hguarded

/-! ### Sound Multi-Resource & `$anchor` Guardedness Checker -/

/--
Check that every in-place chain from `(curUri, s)` terminates within `d` steps across an arbitrary
multi-resource / `$anchor` reference table `refMap : String → String → Option (String × Schema)`
without `$dynamicRef` or embedded `$id` subschemas.
-/
def checkMultiInPlaceDepth (refMap : String → String → Option (String × Schema)) :
    Nat → String → Schema → Bool
  | _, _, .bool _ => true
  | 0, _, .obj _ => false
  | d + 1, curUri, .obj o =>
    let okRef := match o.ref with
      | none => true
      | some r => match refMap curUri r with
        | none => false
        | some (nextUri, target) => checkMultiInPlaceDepth refMap d nextUri target
    let okDRef := o.dynamicRef.isNone
    let okAll := match o.allOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub
    let okAny := match o.anyOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub
    let okOne := match o.oneOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub
    let okNot := match o.«not» with
      | none => true
      | some sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub
    let okIte := match o.«if» with
      | none => true
      | some ifS =>
        schemaHasNoId ifS && checkMultiInPlaceDepth refMap d curUri ifS &&
        (match o.«then» with | none => true | some sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub) &&
        (match o.«else» with | none => true | some sub => schemaHasNoId sub && checkMultiInPlaceDepth refMap d curUri sub)
    let okDep := match o.dependentSchemas with
      | none => true
      | some deps => deps.all fun p => schemaHasNoId p.2 && checkMultiInPlaceDepth refMap d curUri p.2
    let okPre := match o.prefixItems with | none => true | some ps => ps.all schemaHasNoId
    let okIt := match o.items with | none => true | some s => schemaHasNoId s
    let okCont := match o.contains with | none => true | some s => schemaHasNoId s
    let okProp := match o.properties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okPat := match o.patternProperties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okAdd := match o.additionalProperties with | none => true | some s => schemaHasNoId s
    let okPn := match o.propertyNames with | none => true | some s => schemaHasNoId s
    let okUi := match o.unevaluatedItems with | none => true | some s => schemaHasNoId s
    let okUp := match o.unevaluatedProperties with | none => true | some s => schemaHasNoId s
    okRef && okDRef && okAll && okAny && okOne && okNot && okIte && okDep &&
    okPre && okIt && okCont && okProp && okPat && okAdd && okPn && okUi && okUp

/-- Decidable multi-resource / `$anchor` guardedness check over a finite table of `(baseUri, schema)` roots. -/
def isMultiResourceGuarded (refMap : String → String → Option (String × Schema)) (D : Nat)
    (entries : List (String × Schema)) : Bool :=
  entries.all fun (uri, s) => checkAllSubschemas (checkMultiInPlaceDepth refMap D uri) s

theorem checkMultiInPlaceDepth_sound {reg : Registry} {D : Nat} {spec : Specification}
    {refMap : String → String → Option (String × Schema)}
    (hres : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧ t.dynamicScope.currentBaseUri = nextUri) ∧
      checkAllSubschemas (checkMultiInPlaceDepth refMap D nextUri) target = true) :
    let inv : EvalCtx → Schema → Prop := fun ctx s =>
      ctx.spec = spec ∧
      checkAllSubschemas (checkMultiInPlaceDepth refMap D ctx.dynamicScope.currentBaseUri) s = true
    ∀ d ctx s,
      ctx.spec = spec →
      checkAllSubschemas (checkMultiInPlaceDepth refMap D ctx.dynamicScope.currentBaseUri) s = true →
      checkMultiInPlaceDepth refMap d ctx.dynamicScope.currentBaseUri s = true →
      InPlaceStep reg D inv d ctx s := by
  intro inv d
  induction d with
  | zero =>
    intro ctx s _ _ hdep
    cases s with
    | bool _ => trivial
    | obj _ => cases hdep
  | succ d' ih =>
    intro ctx s hcs hall hdep
    cases s with
    | bool _ => trivial
    | obj o =>
      simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hall
      rcases hall with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hallAll⟩, hallAny⟩, hallOne⟩, hallNot⟩,
        hallIf⟩, hallThen⟩, hallElse⟩, hallDep⟩, hallPre⟩, hallIt⟩, hallCont⟩, hallProp⟩,
        hallPat⟩, hallAdd⟩, hallPn⟩, hallUi⟩, hallUp⟩⟩
      simp only [checkMultiInPlaceDepth, Bool.and_eq_true] at hdep
      rcases hdep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRef, hDRef⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, hIte⟩, hDep⟩,
        hPre⟩, hIt⟩, hCont⟩, hProp⟩, hPat⟩, hAdd⟩, hPn⟩, hUi⟩, hUp⟩
      simp only [InPlaceStep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        cases hro : o.ref with
        | none => trivial
        | some refStr =>
          rw [hro] at hRef; dsimp only at hRef
          cases hlk : refMap ctx.dynamicScope.currentBaseUri refStr with
          | none => rw [hlk] at hRef; cases hRef
          | some pair =>
            rcases pair with ⟨nextUri, target⟩
            rw [hlk] at hRef; dsimp only at hRef
            have ⟨htarget, hallT⟩ := hres ctx.dynamicScope.currentBaseUri refStr nextUri target hlk
            obtain ⟨t, ht, hts, htsp, htcur⟩ := htarget ctx.dynamicScope rfl
            refine ⟨t, by rw [hcs]; exact ht, ?_⟩
            rw [hts]
            have hcurF : (ctx.fromResolved t).dynamicScope.currentBaseUri = nextUri := htcur
            exact ih (ctx.fromResolved t) target htsp (by rw [hcurF]; exact hallT) (by rw [hcurF]; exact hRef)
      · intro _
        have hdn : o.dynamicRef = none := Option.isNone_iff_eq_none.mp hDRef
        rw [hdn]; trivial
      · intro _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases ho : o.allOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAll hallAll; intro i sub hmem
            have hpair := List.all_eq_true.mp hAll sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["allOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact checkAllSubschemasList_mem hallAll hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.anyOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAny hallAny; intro i sub hmem
            have hpair := List.all_eq_true.mp hAny sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["anyOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact checkAllSubschemasList_mem hallAny hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.oneOf with
          | none => trivial
          | some subs =>
            rw [ho] at hOne hallOne; intro i sub hmem
            have hpair := List.all_eq_true.mp hOne sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["oneOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact checkAllSubschemasList_mem hallOne hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.«not» with
          | none => trivial
          | some sub =>
            rw [ho] at hNot hallNot; simp only [Bool.and_eq_true] at hNot
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["not"] sub hNot.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact hallNot) (by rw [hd']; exact hNot.2)
        · cases ho : o.«if» with
          | none => trivial
          | some ifS =>
            rw [ho] at hIte hallIf; simp only [Bool.and_eq_true] at hIte
            rcases hIte with ⟨⟨⟨hifNoId, hifDep⟩, hth⟩, hel⟩
            have ⟨hs1, hd1⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["if"] ifS hifNoId
            refine ⟨ih _ ifS (by rw [hs1, hcs]) (by rw [hd1]; exact hallIf) (by rw [hd1]; exact hifDep), ?_, ?_⟩
            · cases ht : o.«then» with
              | none => trivial
              | some tS =>
                rw [ht] at hth hallThen; simp only [Bool.and_eq_true] at hth
                have ⟨hs2, hd2⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["then"] tS hth.1
                exact ih _ tS (by rw [hs2, hcs]) (by rw [hd2]; exact hallThen) (by rw [hd2]; exact hth.2)
            · cases he : o.«else» with
              | none => trivial
              | some eS =>
                rw [he] at hel hallElse; simp only [Bool.and_eq_true] at hel
                have ⟨hs3, hd3⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["else"] eS hel.1
                exact ih _ eS (by rw [hs3, hcs]) (by rw [hd3]; exact hallElse) (by rw [hd3]; exact hel.2)
        · cases ho : o.dependentSchemas with
          | none => trivial
          | some deps =>
            rw [ho] at hDep hallDep; intro p hmem
            have hpair := List.all_eq_true.mp hDep p hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["dependentSchemas", p.1] p.2 hpair.1
            exact ih _ p.2 (by rw [hs', hcs]) (by rw [hd']; exact checkAllSubschemasAssoc_mem hallDep hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.prefixItems with
          | none => trivial
          | some ps =>
            rw [ho] at hPre hallPre; intro i sub hmem
            have hnid := List.all_eq_true.mp hPre sub hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["prefixItems", toString i] sub hnid
            exact ⟨by simp only [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasList_mem hallPre hmem⟩
        · cases ho : o.items with
          | none => trivial
          | some sub =>
            rw [ho] at hIt hallIt; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["items"] sub hIt
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs], by simp only [EvalCtx.withInstanceLoc, hd']; exact hallIt⟩
        · cases ho : o.contains with
          | none => trivial
          | some sub =>
            rw [ho] at hCont hallCont; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["contains"] sub hCont
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs], by simp only [EvalCtx.withInstanceLoc, hd']; exact hallCont⟩
        · cases ho : o.properties with
          | none => trivial
          | some ps =>
            rw [ho] at hProp hallProp; intro p hmem
            have hnid := List.all_eq_true.mp hProp p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["properties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasAssoc_mem hallProp hmem⟩
        · cases ho : o.patternProperties with
          | none => trivial
          | some ps =>
            rw [ho] at hPat hallPat; intro p hmem k
            have hnid := List.all_eq_true.mp hPat p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["patternProperties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasAssoc_mem hallPat hmem⟩
        · cases ho : o.additionalProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hAdd hallAdd; intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["additionalProperties"] sub hAdd
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs], by simp only [EvalCtx.withInstanceLoc, hd']; exact hallAdd⟩
        · cases ho : o.propertyNames with
          | none => trivial
          | some sub =>
            rw [ho] at hPn hallPn
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["propertyNames"] sub hPn
            exact ⟨by rw [hs', hcs], by rw [hd']; exact hallPn⟩
      · intro _
        refine ⟨?_, ?_⟩
        · cases ho : o.unevaluatedItems with
          | none => trivial
          | some sub =>
            rw [ho] at hUi hallUi; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedItems"] sub hUi
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs], by simp only [EvalCtx.withInstanceLoc, hd']; exact hallUi⟩
        · cases ho : o.unevaluatedProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hUp hallUp; intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedProperties"] sub hUp
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs], by simp only [EvalCtx.withInstanceLoc, hd']; exact hallUp⟩

/--
**Sound Multi-Resource & `$anchor` Guardedness Theorem (`Guarded.of_multiResource`)**:
Proves `Guarded reg ctx root` for arbitrary multi-resource registries and/or `$anchor` references
whenever all registered schemas pass the decidable `isMultiResourceGuarded refMap D entries` check
and every `refMap` entry agrees with `reg.resolveRef` and targets a schema in `entries`!
-/
def Guarded.of_multiResource {reg : Registry} {ctx : EvalCtx} {root : Schema}
    {spec : Specification} {entries : List (String × Schema)}
    (refMap : String → String → Option (String × Schema)) (D : Nat)
    (hcs : ctx.spec = spec)
    (hrootMem : (ctx.dynamicScope.currentBaseUri, root) ∈ entries)
    (hmap : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧ t.dynamicScope.currentBaseUri = nextUri) ∧
      (nextUri, target) ∈ entries)
    (hguarded : isMultiResourceGuarded refMap D entries = true) :
    Guarded reg ctx root :=
  let hres : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧ t.dynamicScope.currentBaseUri = nextUri) ∧
      checkAllSubschemas (checkMultiInPlaceDepth refMap D nextUri) target = true := by
    intro curUri refStr nextUri target hlk
    have ⟨ht, hmem⟩ := hmap curUri refStr nextUri target hlk
    exact ⟨ht, List.all_eq_true.mp hguarded (nextUri, target) hmem⟩
  let G : GuardedInvariant reg D := {
    inv := fun c s =>
      c.spec = spec ∧
      checkAllSubschemas (checkMultiInPlaceDepth refMap D c.dynamicScope.currentBaseUri) s = true
    closed := fun c s ⟨hc1, hc2⟩ =>
      checkMultiInPlaceDepth_sound hres D c s hc1 hc2 (checkAllSubschemas_top hc2)
  }
  Guarded.of_invariant G ⟨hcs, List.all_eq_true.mp hguarded (ctx.dynamicScope.currentBaseUri, root) hrootMem⟩

/-- Convenience multi-resource `Registry` built from a list of `(uri, schema)` pairs under `spec`
(each with `contents := .bool true`, empty anchors). When URIs are distinct (`Nodup`), resolves
cross-resource URI `$ref`s as well as local `"#"` and `"#/$defs/<name>"` references. -/
def multiRegistry (spec : Specification) (entries : List (String × Schema)) : Registry :=
  { resources := entries.foldl (fun m p =>
      m.insert p.1 { baseUri := p.1, spec := spec, contents := .bool true, schema := p.2 })
      Std.HashMap.emptyWithCapacity }

/-- Executable reference lookup matching `multiRegistry`: resolves `"#"`, simple local
`"#/$defs/<name>"` (with target `id = none`), and empty-fragment cross-resource URIs in `entries`. -/
def multiRefLookup (entries : List (String × Schema)) (curUri refStr : String) :
    Option (String × Schema) :=
  if refStr == "#" then
    (entries.lookup curUri).map fun s => (curUri, s)
  else
    match Registry.parseSimpleDefRef refStr with
    | some defName =>
      match entries.lookup curUri with
      | some (.obj o) =>
        match o.defs.find? (fun p => p.1 == defName) with
        | some (_, sub) =>
          if (match sub with | .obj so => so.id.isNone | .bool _ => true) then
            some (curUri, sub)
          else none
        | none => none
      | _ => none
    | none =>
      let (targetBase, frag?) := Url.RFC3986.splitFragment (Url.RFC3986.resolve curUri refStr)
      match frag? with
      | none | some "" => (entries.lookup targetBase).map fun s => (targetBase, s)
      | some _ => none

private theorem foldl_multi_get?_of_not_mem (spec : Specification)
    (entries : List (String × Schema)) (init : Std.HashMap String Resource) (u : String)
    (hnot : u ∉ entries.map Prod.fst) :
    (entries.foldl (fun m p =>
      m.insert p.1 { baseUri := p.1, spec := spec, contents := .bool true, schema := p.2 }) init).get? u =
    init.get? u := by
  induction entries generalizing init with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rcases hnot with ⟨hne, hnotRest⟩
    simp only [List.foldl_cons]
    rw [ih _ hnotRest]
    have hbf : (k == u) = false := beq_false_of_ne (Ne.symm hne)
    simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbf]

private theorem list_lookup_mem_of_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : (k == k') = true
    · simp only [hk, Option.some.injEq] at h
      have heq := beq_iff_eq.mp hk
      subst heq; subst h; exact List.mem_cons_self
    · have hkf : (k == k') = false := Bool.eq_false_iff.mpr hk
      simp only [hkf] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem multiRegistry_get?_of_mem_aux (spec : Specification)
    (entries : List (String × Schema)) (init : Std.HashMap String Resource)
    (hnd : (entries.map Prod.fst).Nodup) {u : String} {s : Schema} (hm : (u, s) ∈ entries) :
    (entries.foldl (fun m p =>
      m.insert p.1 { baseUri := p.1, spec := spec, contents := .bool true, schema := p.2 }) init).get? u =
    some { baseUri := u, spec := spec, contents := .bool true, schema := s } := by
  induction entries generalizing init with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨k, s'⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    cases hm with
    | head =>
      rw [foldl_multi_get?_of_not_mem spec rest _ u hnd.1]
      simp [Std.HashMap.get?_eq_getElem?]
    | tail _ hm' => exact ih _ hnd.2 hm'

theorem multiRegistry_get?_of_mem (spec : Specification) {entries : List (String × Schema)}
    (hnd : (entries.map Prod.fst).Nodup) {u : String} {s : Schema} (hm : (u, s) ∈ entries) :
    (multiRegistry spec entries).resources.get? u =
      some { baseUri := u, spec := spec, contents := .bool true, schema := s } :=
  multiRegistry_get?_of_mem_aux spec entries Std.HashMap.emptyWithCapacity hnd hm

private theorem checkAllSubschemas_defs_find {P : Schema → Bool} {o : SchemaObj}
    (hall : checkAllSubschemas P (.obj o) = true) {defName k' : String} {sub : Schema}
    (hfind : o.defs.find? (fun p => p.1 == defName) = some (k', sub)) :
    checkAllSubschemas P sub = true := by
  simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hall
  exact checkAllSubschemasAssoc_mem hall.2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 (List.mem_of_find?_eq_some hfind)

/--
**One-Line Multi-Resource Guardedness Constructor (`Guarded.of_multiRegistry`)**:
Automatically proves `Guarded (multiRegistry spec entries) (singletonCtx rootUri spec) root`
for any multi-resource registry (supporting cross-resource URI `$ref`s, `"#"`, and `"#/$defs/<name>"`)
using ONLY decidable checks: distinct URIs, root membership, and `isMultiResourceGuarded`!
-/
def Guarded.of_multiRegistry (spec : Specification) (entries : List (String × Schema))
    (rootUri : String) (root : Schema) (D : Nat := 16)
    (hnd : (entries.map Prod.fst).Nodup := by decide)
    (hroot : (rootUri, root) ∈ entries := by decide)
    (hguarded : isMultiResourceGuarded (multiRefLookup entries) D entries = true := by decide) :
    Guarded (multiRegistry spec entries) (singletonCtx rootUri spec) root :=
  let hres : ∀ curUri refStr nextUri target,
      multiRefLookup entries curUri refStr = some (nextUri, target) →
      (∀ scope, scope.currentBaseUri = curUri →
        ∃ t, (multiRegistry spec entries).resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧ t.dynamicScope.currentBaseUri = nextUri) ∧
      checkAllSubschemas (checkMultiInPlaceDepth (multiRefLookup entries) D nextUri) target = true := by
    intro curUri refStr nextUri target hlk
    unfold multiRefLookup at hlk
    by_cases hhash : (refStr == "#") = true
    · simp only [hhash, ↓reduceIte] at hlk
      cases hlu : entries.lookup curUri with
      | none => simp [hlu] at hlk
      | some s =>
        simp only [hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlk
        rcases hlk with ⟨rfl, rfl⟩
        have hm : (curUri, s) ∈ entries := list_lookup_mem_of_some hlu
        have hget := multiRegistry_get?_of_mem spec hnd hm
        refine ⟨fun scope hcur => ?_, List.all_eq_true.mp hguarded (curUri, s) hm⟩
        refine ⟨{ schema := s, raw := .bool true, baseUri := curUri, pointer := JsonPointer.empty,
                  spec := spec, dynamicScope := scope.push curUri spec }, ?_, rfl, rfl,
                DynamicScope.currentBaseUri_push scope curUri spec⟩
        unfold Registry.resolveRef
        simp only [hhash, ↓reduceIte, hcur, hget]
    · simp only [hhash, Bool.false_eq_true, ↓reduceIte] at hlk
      cases hdef : Registry.parseSimpleDefRef refStr with
      | some defName =>
        rw [hdef] at hlk; dsimp only at hlk
        cases hlu : entries.lookup curUri with
        | none => simp [hlu] at hlk
        | some s =>
          rw [hlu] at hlk
          cases hs : s with
          | bool _ => simp [hs] at hlk
          | obj o =>
            rw [hs] at hlk; dsimp only at hlk
            cases hf : o.defs.find? (fun p => p.1 == defName) with
            | none => simp [hf] at hlk
            | some pair =>
              rcases pair with ⟨k', sub⟩
              rw [hf] at hlk; dsimp only at hlk
              cases hsub : sub with
              | bool b =>
                simp only [hsub, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
                rcases hlk with ⟨rfl, rfl⟩
                have hm : (curUri, .obj o) ∈ entries := hs ▸ list_lookup_mem_of_some hlu
                have hget := multiRegistry_get?_of_mem spec hnd hm
                refine ⟨fun scope hcur => ?_,
                  checkAllSubschemas_defs_find (List.all_eq_true.mp hguarded (curUri, .obj o) hm) (hsub ▸ hf)⟩
                refine ⟨{ schema := .bool b, raw := .bool true, baseUri := curUri,
                          pointer := JsonPointer.mk ["$defs", defName], spec := spec,
                          dynamicScope := scope.push curUri spec }, ?_, rfl, rfl,
                        DynamicScope.currentBaseUri_push scope curUri spec⟩
                unfold Registry.resolveRef
                simp only [hhash, Bool.false_eq_true, ↓reduceIte, hdef, hcur, hget, hsub ▸ hf]
              | obj so =>
                simp only [hsub] at hlk
                by_cases hnoId : so.id.isNone = true
                · simp only [hnoId, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
                  rcases hlk with ⟨rfl, rfl⟩
                  have hm : (curUri, .obj o) ∈ entries := hs ▸ list_lookup_mem_of_some hlu
                  have hget := multiRegistry_get?_of_mem spec hnd hm
                  refine ⟨fun scope hcur => ?_,
                    checkAllSubschemas_defs_find (List.all_eq_true.mp hguarded (curUri, .obj o) hm) (hsub ▸ hf)⟩
                  refine ⟨{ schema := .obj so, raw := .bool true, baseUri := curUri,
                            pointer := JsonPointer.mk ["$defs", defName], spec := spec,
                            dynamicScope := scope.push curUri spec }, ?_, rfl, rfl,
                          DynamicScope.currentBaseUri_push scope curUri spec⟩
                  unfold Registry.resolveRef
                  simp only [hhash, Bool.false_eq_true, ↓reduceIte, hdef, hcur, hget, hsub ▸ hf, hnoId, ↓reduceIte]
                · simp [hnoId] at hlk
      | none =>
        rw [hdef] at hlk; dsimp only at hlk
        cases hsp : Url.RFC3986.splitFragment (Url.RFC3986.resolve curUri refStr) with
        | mk targetBase frag? =>
          rw [hsp] at hlk; dsimp only at hlk
          have hfrag : (frag? = none ∨ frag? = some "") ∧
              (entries.lookup targetBase).map (fun s => (targetBase, s)) = some (nextUri, target) := by
            cases frag? with
            | none => exact ⟨Or.inl rfl, hlk⟩
            | some frag =>
              by_cases hemp : frag = ""
              · subst hemp; exact ⟨Or.inr rfl, hlk⟩
              · split at hlk
                · rename_i heq; cases heq
                · rename_i heq; cases heq; exact absurd rfl hemp
                · cases hlk
          rcases hfrag with ⟨hfEmpty, hmap⟩
          cases hlu : entries.lookup targetBase with
          | none => simp [hlu] at hmap
          | some s =>
            simp only [hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨rfl, rfl⟩
            have hm : (targetBase, s) ∈ entries := list_lookup_mem_of_some hlu
            have hget := multiRegistry_get?_of_mem spec hnd hm
            refine ⟨fun scope hcur => ?_, List.all_eq_true.mp hguarded (targetBase, s) hm⟩
            refine ⟨{ schema := s, raw := .bool true, baseUri := targetBase,
                      pointer := JsonPointer.empty, spec := spec,
                      dynamicScope := scope.push targetBase spec }, ?_, rfl, rfl,
                    DynamicScope.currentBaseUri_push scope targetBase spec⟩
            unfold Registry.resolveRef Registry.resolveRefGeneral
            simp only [hhash, Bool.false_eq_true, ↓reduceIte, hdef, hcur, hsp, hget]
            rcases hfEmpty with rfl | rfl <;> rfl
  let G : GuardedInvariant (multiRegistry spec entries) D := {
    inv := fun c s =>
      c.spec = spec ∧
      checkAllSubschemas (checkMultiInPlaceDepth (multiRefLookup entries) D c.dynamicScope.currentBaseUri) s = true
    closed := fun c s ⟨hc1, hc2⟩ =>
      checkMultiInPlaceDepth_sound hres D c s hc1 hc2 (checkAllSubschemas_top hc2)
  }
  Guarded.of_invariant G ⟨rfl, List.all_eq_true.mp hguarded (rootUri, root) hroot⟩

/-! ### Sound Multi-Resource & `$dynamicRef` Guardedness Checker -/

/--
Check that every in-place chain from `(curUri, s)` terminates within `d` steps across an arbitrary
multi-resource reference table `refMap` AND a sound over-approximation `dynMap` of all possible
`$dynamicRef` targets from `(curUri, drefStr)` (without embedded `$id` subschemas).

Crucially, this handles the official JSON Schema Draft 2020-12 meta-schema (8 resources linked by
`$ref` and `$dynamicRef: "#meta"`) AND the official JSON Schema v1 meta-schema (which has an
in-place `"$dynamicRef": "extension"` at the root and recursive `"$dynamicRef": "meta"` under
child applicators).
-/
def checkMultiDynInPlaceDepth
    (refMap : String → String → Option (String × Schema))
    (dynMap : String → String → List (String × Schema)) :
    Nat → String → Schema → Bool
  | _, _, .bool _ => true
  | 0, _, .obj _ => false
  | d + 1, curUri, .obj o =>
    let okRef := match o.ref with
      | none => true
      | some r => match refMap curUri r with
        | none => false
        | some (nextUri, target) => checkMultiDynInPlaceDepth refMap dynMap d nextUri target
    let okDRef := match o.dynamicRef with
      | none => true
      | some dr =>
        let targets := dynMap curUri dr
        !targets.isEmpty && targets.all fun p => checkMultiDynInPlaceDepth refMap dynMap d p.1 p.2
    let okAll := match o.allOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub
    let okAny := match o.anyOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub
    let okOne := match o.oneOf with
      | none => true
      | some subs => subs.all fun sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub
    let okNot := match o.«not» with
      | none => true
      | some sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub
    let okIte := match o.«if» with
      | none => true
      | some ifS =>
        schemaHasNoId ifS && checkMultiDynInPlaceDepth refMap dynMap d curUri ifS &&
        (match o.«then» with | none => true | some sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub) &&
        (match o.«else» with | none => true | some sub => schemaHasNoId sub && checkMultiDynInPlaceDepth refMap dynMap d curUri sub)
    let okDep := match o.dependentSchemas with
      | none => true
      | some deps => deps.all fun p => schemaHasNoId p.2 && checkMultiDynInPlaceDepth refMap dynMap d curUri p.2
    let okPre := match o.prefixItems with | none => true | some ps => ps.all schemaHasNoId
    let okIt := match o.items with | none => true | some s => schemaHasNoId s
    let okCont := match o.contains with | none => true | some s => schemaHasNoId s
    let okProp := match o.properties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okPat := match o.patternProperties with | none => true | some ps => ps.all fun p => schemaHasNoId p.2
    let okAdd := match o.additionalProperties with | none => true | some s => schemaHasNoId s
    let okPn := match o.propertyNames with | none => true | some s => schemaHasNoId s
    let okUi := match o.unevaluatedItems with | none => true | some s => schemaHasNoId s
    let okUp := match o.unevaluatedProperties with | none => true | some s => schemaHasNoId s
    okRef && okDRef && okAll && okAny && okOne && okNot && okIte && okDep &&
    okPre && okIt && okCont && okProp && okPat && okAdd && okPn && okUi && okUp

/-- Decidable `$dynamicRef`-aware multi-resource guardedness check over a finite table of
`(baseUri, schema)` entries. -/
def isMultiResourceDynGuarded
    (refMap : String → String → Option (String × Schema))
    (dynMap : String → String → List (String × Schema))
    (D : Nat) (entries : List (String × Schema)) : Bool :=
  entries.all fun (uri, s) => checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D uri) s

theorem checkMultiDynInPlaceDepth_sound {reg : Registry} {D : Nat} {spec : Specification}
    {refMap : String → String → Option (String × Schema)}
    {dynMap : String → String → List (String × Schema)}
    {ScopeInv : DynamicScope → Prop}
    (hresRef : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧
             t.dynamicScope.currentBaseUri = nextUri ∧ ScopeInv t.dynamicScope) ∧
      checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D nextUri) target = true)
    (hresDyn : ∀ curUri drefStr,
      (dynMap curUri drefStr).isEmpty = false →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveDynamicRef scope spec.dialect drefStr = some t ∧
             (t.dynamicScope.currentBaseUri, t.schema) ∈ dynMap curUri drefStr ∧
             t.spec = spec ∧ ScopeInv t.dynamicScope) ∧
      ∀ p ∈ dynMap curUri drefStr,
        checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D p.1) p.2 = true) :
    let inv : EvalCtx → Schema → Prop := fun ctx s =>
      ctx.spec = spec ∧
      ScopeInv ctx.dynamicScope ∧
      checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D ctx.dynamicScope.currentBaseUri) s = true
    ∀ d ctx s,
      ctx.spec = spec →
      ScopeInv ctx.dynamicScope →
      checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D ctx.dynamicScope.currentBaseUri) s = true →
      checkMultiDynInPlaceDepth refMap dynMap d ctx.dynamicScope.currentBaseUri s = true →
      InPlaceStep reg D inv d ctx s := by
  intro inv d
  induction d with
  | zero =>
    intro ctx s _ _ _ hdep
    cases s with
    | bool _ => trivial
    | obj _ => cases hdep
  | succ d' ih =>
    intro ctx s hcs hsc hall hdep
    cases s with
    | bool _ => trivial
    | obj o =>
      simp only [checkAllSubschemas, checkAllSubschemasObj_unfold, Bool.and_eq_true] at hall
      rcases hall with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hallAll⟩, hallAny⟩, hallOne⟩, hallNot⟩,
        hallIf⟩, hallThen⟩, hallElse⟩, hallDep⟩, hallPre⟩, hallIt⟩, hallCont⟩, hallProp⟩,
        hallPat⟩, hallAdd⟩, hallPn⟩, hallUi⟩, hallUp⟩⟩
      simp only [checkMultiDynInPlaceDepth, Bool.and_eq_true] at hdep
      rcases hdep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRef, hDRef⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, hIte⟩, hDep⟩,
        hPre⟩, hIt⟩, hCont⟩, hProp⟩, hPat⟩, hAdd⟩, hPn⟩, hUi⟩, hUp⟩
      simp only [InPlaceStep]
      refine ⟨?_, ?_, ?_, ?_⟩
      -- 1. $ref
      · intro _
        cases hro : o.ref with
        | none => trivial
        | some refStr =>
          rw [hro] at hRef; dsimp only at hRef
          cases hlk : refMap ctx.dynamicScope.currentBaseUri refStr with
          | none => rw [hlk] at hRef; cases hRef
          | some pair =>
            rcases pair with ⟨nextUri, target⟩
            rw [hlk] at hRef; dsimp only at hRef
            have ⟨htarget, hallT⟩ := hresRef ctx.dynamicScope.currentBaseUri refStr nextUri target hlk
            obtain ⟨t, ht, hts, htsp, htcur, htinv⟩ := htarget ctx.dynamicScope hsc rfl
            refine ⟨t, by rw [hcs]; exact ht, ?_⟩
            rw [hts]
            have hcurF : (ctx.fromResolved t).dynamicScope.currentBaseUri = nextUri := htcur
            exact ih (ctx.fromResolved t) target htsp htinv (by rw [hcurF]; exact hallT) (by rw [hcurF]; exact hRef)
      -- 2. $dynamicRef
      · intro _
        cases hdro : o.dynamicRef with
        | none => trivial
        | some drefStr =>
          rw [hdro] at hDRef; dsimp only at hDRef
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDRef
          rcases hDRef with ⟨hNonEmpty, hAllTargets⟩
          have ⟨htarget, hallTargets⟩ := hresDyn ctx.dynamicScope.currentBaseUri drefStr hNonEmpty
          obtain ⟨t, ht, htMem, htsp, htinv⟩ := htarget ctx.dynamicScope hsc rfl
          refine ⟨t, by rw [hcs]; exact ht, ?_⟩
          have hallT := hallTargets (t.dynamicScope.currentBaseUri, t.schema) htMem
          have hdepT := List.all_eq_true.mp hAllTargets (t.dynamicScope.currentBaseUri, t.schema) htMem
          exact ih (ctx.fromResolved t) t.schema htsp htinv hallT hdepT
      -- 3. Applicators (in-place + child)
      · intro _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases ho : o.allOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAll hallAll; intro i sub hmem
            have hpair := List.all_eq_true.mp hAll sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["allOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact hsc)
              (by rw [hd']; exact checkAllSubschemasList_mem hallAll hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.anyOf with
          | none => trivial
          | some subs =>
            rw [ho] at hAny hallAny; intro i sub hmem
            have hpair := List.all_eq_true.mp hAny sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["anyOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact hsc)
              (by rw [hd']; exact checkAllSubschemasList_mem hallAny hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.oneOf with
          | none => trivial
          | some subs =>
            rw [ho] at hOne hallOne; intro i sub hmem
            have hpair := List.all_eq_true.mp hOne sub hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["oneOf", toString i] sub hpair.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact hsc)
              (by rw [hd']; exact checkAllSubschemasList_mem hallOne hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.«not» with
          | none => trivial
          | some sub =>
            rw [ho] at hNot hallNot; simp only [Bool.and_eq_true] at hNot
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["not"] sub hNot.1
            exact ih _ sub (by rw [hs', hcs]) (by rw [hd']; exact hsc)
              (by rw [hd']; exact hallNot) (by rw [hd']; exact hNot.2)
        · cases ho : o.«if» with
          | none => trivial
          | some ifS =>
            rw [ho] at hIte hallIf; simp only [Bool.and_eq_true] at hIte
            rcases hIte with ⟨⟨⟨hifNoId, hifDep⟩, hth⟩, hel⟩
            have ⟨hs1, hd1⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["if"] ifS hifNoId
            refine ⟨ih _ ifS (by rw [hs1, hcs]) (by rw [hd1]; exact hsc) (by rw [hd1]; exact hallIf) (by rw [hd1]; exact hifDep), ?_, ?_⟩
            · cases ht : o.«then» with
              | none => trivial
              | some tS =>
                rw [ht] at hth hallThen; simp only [Bool.and_eq_true] at hth
                have ⟨hs2, hd2⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["then"] tS hth.1
                exact ih _ tS (by rw [hs2, hcs]) (by rw [hd2]; exact hsc) (by rw [hd2]; exact hallThen) (by rw [hd2]; exact hth.2)
            · cases he : o.«else» with
              | none => trivial
              | some eS =>
                rw [he] at hel hallElse; simp only [Bool.and_eq_true] at hel
                have ⟨hs3, hd3⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["else"] eS hel.1
                exact ih _ eS (by rw [hs3, hcs]) (by rw [hd3]; exact hsc) (by rw [hd3]; exact hallElse) (by rw [hd3]; exact hel.2)
        · cases ho : o.dependentSchemas with
          | none => trivial
          | some deps =>
            rw [ho] at hDep hallDep; intro p hmem
            have hpair := List.all_eq_true.mp hDep p hmem
            simp only [Bool.and_eq_true] at hpair
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["dependentSchemas", p.1] p.2 hpair.1
            exact ih _ p.2 (by rw [hs', hcs]) (by rw [hd']; exact hsc)
              (by rw [hd']; exact checkAllSubschemasAssoc_mem hallDep hmem) (by rw [hd']; exact hpair.2)
        · cases ho : o.prefixItems with
          | none => trivial
          | some ps =>
            rw [ho] at hPre hallPre; intro i sub hmem
            have hnid := List.all_eq_true.mp hPre sub hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["prefixItems", toString i] sub hnid
            exact ⟨by simp only [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasList_mem hallPre hmem⟩
        · cases ho : o.items with
          | none => trivial
          | some sub =>
            rw [ho] at hIt hallIt; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["items"] sub hIt
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hallIt⟩
        · cases ho : o.contains with
          | none => trivial
          | some sub =>
            rw [ho] at hCont hallCont; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["contains"] sub hCont
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hallCont⟩
        · cases ho : o.properties with
          | none => trivial
          | some ps =>
            rw [ho] at hProp hallProp; intro p hmem
            have hnid := List.all_eq_true.mp hProp p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["properties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasAssoc_mem hallProp hmem⟩
        · cases ho : o.patternProperties with
          | none => trivial
          | some ps =>
            rw [ho] at hPat hallPat; intro p hmem k
            have hnid := List.all_eq_true.mp hPat p hmem
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["patternProperties", p.1] p.2 hnid
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact checkAllSubschemasAssoc_mem hallPat hmem⟩
        · cases ho : o.additionalProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hAdd hallAdd; intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["additionalProperties"] sub hAdd
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hallAdd⟩
        · cases ho : o.propertyNames with
          | none => trivial
          | some sub =>
            rw [ho] at hPn hallPn
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["propertyNames"] sub hPn
            exact ⟨by rw [hs', hcs], by rw [hd']; exact hsc, by rw [hd']; exact hallPn⟩
      -- 4. Unevaluated child applicators
      · intro _
        refine ⟨?_, ?_⟩
        · cases ho : o.unevaluatedItems with
          | none => trivial
          | some sub =>
            rw [ho] at hUi hallUi; intro i
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedItems"] sub hUi
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hallUi⟩
        · cases ho : o.unevaluatedProperties with
          | none => trivial
          | some sub =>
            rw [ho] at hUp hallUp; intro k
            have ⟨hs', hd'⟩ := enterSubschema_preserves_of_hasNoId reg ctx ["unevaluatedProperties"] sub hUp
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hcs],
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hsc,
                   by simp only [EvalCtx.withInstanceLoc, hd']; exact hallUp⟩

/--
Construct the underlying `GuardedInvariant reg D` for a multi-resource `$ref` + `$dynamicRef`
guardedness check (`isMultiResourceDynGuarded`).
-/
def GuardedInvariant.of_multiResourceDyn {reg : Registry}
    {spec : Specification} {entries : List (String × Schema)}
    (refMap : String → String → Option (String × Schema))
    (dynMap : String → String → List (String × Schema))
    (ScopeInv : DynamicScope → Prop)
    (D : Nat)
    (hmapRef : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧
             t.dynamicScope.currentBaseUri = nextUri ∧ ScopeInv t.dynamicScope) ∧
      (nextUri, target) ∈ entries)
    (hmapDyn : ∀ curUri drefStr,
      (dynMap curUri drefStr).isEmpty = false →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveDynamicRef scope spec.dialect drefStr = some t ∧
             (t.dynamicScope.currentBaseUri, t.schema) ∈ dynMap curUri drefStr ∧
             t.spec = spec ∧ ScopeInv t.dynamicScope) ∧
      ∀ p ∈ dynMap curUri drefStr, p ∈ entries)
    (hguarded : isMultiResourceDynGuarded refMap dynMap D entries = true) :
    GuardedInvariant reg D :=
  let hresRef : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧
             t.dynamicScope.currentBaseUri = nextUri ∧ ScopeInv t.dynamicScope) ∧
      checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D nextUri) target = true := by
    intro curUri refStr nextUri target hlk
    have ⟨ht, hmem⟩ := hmapRef curUri refStr nextUri target hlk
    exact ⟨ht, List.all_eq_true.mp hguarded (nextUri, target) hmem⟩
  let hresDyn : ∀ curUri drefStr,
      (dynMap curUri drefStr).isEmpty = false →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveDynamicRef scope spec.dialect drefStr = some t ∧
             (t.dynamicScope.currentBaseUri, t.schema) ∈ dynMap curUri drefStr ∧
             t.spec = spec ∧ ScopeInv t.dynamicScope) ∧
      ∀ p ∈ dynMap curUri drefStr,
        checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D p.1) p.2 = true := by
    intro curUri drefStr hne
    have ⟨ht, hmem⟩ := hmapDyn curUri drefStr hne
    exact ⟨ht, fun p hp => List.all_eq_true.mp hguarded p (hmem p hp)⟩
  { inv := fun c s =>
      c.spec = spec ∧
      ScopeInv c.dynamicScope ∧
      checkAllSubschemas (checkMultiDynInPlaceDepth refMap dynMap D c.dynamicScope.currentBaseUri) s = true
    closed := fun c s ⟨hc1, hc2, hc3⟩ =>
      checkMultiDynInPlaceDepth_sound hresRef hresDyn D c s hc1 hc2 hc3 (checkAllSubschemas_top hc3) }

/--
**Sound Multi-Resource & `$dynamicRef` Guardedness Theorem (`Guarded.of_multiResourceDyn`)**:
Proves `Guarded reg ctx root` for arbitrary registries using both `$ref` and `$dynamicRef`
(including Draft 2020-12 and v1 meta-schemas) whenever all registered entries pass the decidable
`isMultiResourceDynGuarded` check and `refMap`/`dynMap` soundly over-approximate `reg.resolveRef`
and `reg.resolveDynamicRef` under a scope invariant `ScopeInv`.
-/
def Guarded.of_multiResourceDyn {reg : Registry} {ctx : EvalCtx} {root : Schema}
    {spec : Specification} {entries : List (String × Schema)}
    (refMap : String → String → Option (String × Schema))
    (dynMap : String → String → List (String × Schema))
    (ScopeInv : DynamicScope → Prop)
    (D : Nat)
    (hcs : ctx.spec = spec)
    (hscope0 : ScopeInv ctx.dynamicScope)
    (hrootMem : (ctx.dynamicScope.currentBaseUri, root) ∈ entries)
    (hmapRef : ∀ curUri refStr nextUri target,
      refMap curUri refStr = some (nextUri, target) →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveRef scope spec.dialect refStr = some t ∧
             t.schema = target ∧ t.spec = spec ∧
             t.dynamicScope.currentBaseUri = nextUri ∧ ScopeInv t.dynamicScope) ∧
      (nextUri, target) ∈ entries)
    (hmapDyn : ∀ curUri drefStr,
      (dynMap curUri drefStr).isEmpty = false →
      (∀ scope, ScopeInv scope → scope.currentBaseUri = curUri →
        ∃ t, reg.resolveDynamicRef scope spec.dialect drefStr = some t ∧
             (t.dynamicScope.currentBaseUri, t.schema) ∈ dynMap curUri drefStr ∧
             t.spec = spec ∧ ScopeInv t.dynamicScope) ∧
      ∀ p ∈ dynMap curUri drefStr, p ∈ entries)
    (hguarded : isMultiResourceDynGuarded refMap dynMap D entries = true) :
    Guarded reg ctx root :=
  Guarded.of_invariant
    (GuardedInvariant.of_multiResourceDyn refMap dynMap ScopeInv D hmapRef hmapDyn hguarded)
    ⟨hcs, hscope0, List.all_eq_true.mp hguarded (ctx.dynamicScope.currentBaseUri, root) hrootMem⟩

end Jsonschema.Spec

end

public meta section

namespace Jsonschema.Spec

/-! ### Custom Lean 4 Tactic: `jsonschema_wf` / `jsonschema_guarded` -/

/--
Tactic `jsonschema_wf` (alias `jsonschema_guarded`): automatically discharges `Guarded reg ctx s`
termination obligations (no unguarded `$ref` / `$dynamicRef` cycles).

Strategy:
1. Verifies the target goal has head `Jsonschema.Spec.Guarded` (emitting a clear error otherwise).
2. If the goal is already in the local context (`assumption`), uses it directly.
3. If `s` is a boolean or ref-free schema (including `Draft202012.Schema.toCore` / `V1.Schema.toCore`
   and nested user definitions up to depth 6!), applies `Guarded.of_isSelfContained`.
4. If `s` uses local `#` / `#/$defs/<name>` references (including acyclic and guarded-recursive
   schemas like linked lists and binary trees, up to in-place depth 16 or 64!), applies
   `Guarded.of_singleton` automatically.
5. Otherwise fails with an actionable diagnostic naming the schema expression and suggesting
   `Guarded.of_locallyGuarded`, `Guarded.of_multiResource`, or a manual `GuardedInvariant`.
-/
syntax "jsonschema_wf" : tactic
syntax "jsonschema_guarded" : tactic

open Lean Elab Tactic Meta in
private def tryWfStep (t : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    focus (withoutRecover t)
    return true
  catch _ =>
    restoreState s
    return false

open Lean Elab Tactic Meta in
private def shouldSkipUnfold (nm : Name) : Bool :=
  match nm.getRoot with
  | `Init | `Std | `Lean | `List | `Option | `Prod | `String | `Nat | `Int | `Bool | `Array
  | `Char | `UInt8 | `OfNat | `Neg | `HAdd | `HSub | `HMul | `HDiv | `HMod | `HAppend
  | `Coe | `CoeTC | `CoeT | `CoeHTCT | `Or | `And | `Not | `Eq => true
  | _ =>
    (nm.toString.startsWith "inst") ||
    nm == `Jsonschema.Draft202012.Schema.toCore ||
    nm == `Jsonschema.V1.Schema.toCore ||
    nm == `Jsonschema.Decimal.ofInt ||
    nm == `Jsonschema.Decimal.ofNat ||
    nm == `Jsonschema.PosDecimal.ofNat ||
    nm == `Jsonschema.NonEmptyList.singleton ||
    nm == `Jsonschema.NonEmptyList.toList ||
    nm == `Jsonschema.JsonPointer.empty

open Lean Elab Tactic Meta in
private partial def collectExprUserDefs (env : Environment) (unfoldDepth : Nat) (e : Expr)
    (acc : Array Name) (budget : Nat := 2000) : Array Name × Nat :=
  if budget == 0 then (acc, 0)
  else
    let budget := budget - 1
    match e with
    | .mdata _ inner => collectExprUserDefs env unfoldDepth inner acc budget
    | .letE _ _ val body _ =>
      let (acc, budget) := collectExprUserDefs env unfoldDepth val acc budget
      collectExprUserDefs env unfoldDepth body acc budget
    | .lam _ _ body _ => collectExprUserDefs env unfoldDepth body acc budget
    | .proj _ _ struct => collectExprUserDefs env unfoldDepth struct acc budget
    | .const nm _ =>
      if unfoldDepth > 0 && !shouldSkipUnfold nm && !acc.contains nm then
        match env.find? nm with
        | some (.defnInfo info) =>
          collectExprUserDefs env (unfoldDepth - 1) info.value (acc.push nm) budget
        | _ => (acc, budget)
      else (acc, budget)
    | .app fn arg =>
      let (acc, budget) := collectExprUserDefs env unfoldDepth fn acc budget
      collectExprUserDefs env unfoldDepth arg acc budget
    | _ => (acc, budget)

open Lean Elab Tactic Meta in
private def collectSchemaUnfoldIdents (sExpr : Expr) : TacticM (Array Ident) := do
  let env ← getEnv
  let (extraNames, _) := collectExprUserDefs env 6 sExpr #[]
  let baseNames : Array Name := #[
    `Jsonschema.Draft202012.Schema.toCore_obj_unfold,
    `Jsonschema.Draft202012.Schema.toCoreObj,
    `Jsonschema.Draft202012.Schema.toCore_bool,
    `Jsonschema.Draft202012.Schema.top,
    `Jsonschema.Draft202012.Schema.bot,
    `Jsonschema.Draft202012.Schema.emptyObj,
    `Jsonschema.V1.Schema.toCore_obj_unfold,
    `Jsonschema.V1.Schema.toCoreObj,
    `Jsonschema.V1.Schema.toCore_bool,
    `Jsonschema.V1.Schema.top,
    `Jsonschema.V1.Schema.bot,
    `Jsonschema.V1.Schema.emptyObj,
    `Jsonschema.NonEmptyList.singleton,
    `Jsonschema.NonEmptyList.toList,
    `Jsonschema.Schema.isSelfContained,
    `Jsonschema.Schema.objIsSelfContained,
    `Jsonschema.Schema.optSC,
    `Jsonschema.Schema.optListSC,
    `Jsonschema.Schema.listSC,
    `Jsonschema.Schema.optAssocSC,
    `Jsonschema.Schema.assocSC,
    `Option.map_some,
    `Option.map_none,
    `Option.getD_some,
    `Option.getD_none,
    `Option.isNone_none,
    `Option.isNone_some,
    `List.map_cons,
    `List.map_nil,
    `Bool.and_self,
    `Bool.true_and,
    `Bool.and_true
  ]
  let allNames := extraNames ++ baseNames
  return allNames.filter (env.contains ·) |>.map fun n => mkCIdent n

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| jsonschema_wf) => do
    let goalType ← whnf (← getMainTarget)
    unless goalType.isAppOfArity ``Jsonschema.Spec.Guarded 3 do
      throwError "jsonschema_wf expects a goal of the form `Jsonschema.Spec.Guarded reg ctx schema`, but got:\n  {goalType}"
    let sExpr := goalType.getAppArgs[2]!
    -- 1. Try direct assumption / boolean / decide on core `isSelfContained`
    if ← tryWfStep (evalTactic (← `(tactic| assumption))) then return
    if ← tryWfStep (evalTactic (← `(tactic| exact Jsonschema.Spec.Guarded.of_bool _ _ _))) then return
    if ← tryWfStep (evalTactic (← `(tactic| exact Jsonschema.Spec.Guarded.of_isSelfContained (by decide)))) then return
    -- 2. Try `Guarded.of_isSelfContained` after unfolding `Draft202012.Schema.toCore` / `V1.Schema.toCore`
    --    and recursively collected user schema definitions (up to depth 6)!
    let idents ← collectSchemaUnfoldIdents sExpr
    if ← tryWfStep (evalTactic (← `(tactic|
        exact Jsonschema.Spec.Guarded.of_isSelfContained (by
          simp only [$[$idents:ident],*]
          first | done | decide)))) then return
    -- 3. Try `Guarded.of_singleton` (depths 16 and 64) for acyclic & guarded-recursive `#` / `#/$defs/...` schemas!
    if ← tryWfStep (evalTactic (← `(tactic| exact Jsonschema.Spec.Guarded.of_singleton _ _ _ 16 (by decide)))) then return
    if ← tryWfStep (evalTactic (← `(tactic|
        exact Jsonschema.Spec.Guarded.of_singleton _ _ _ 16 (by
          simp only [$[$idents:ident],*]
          first | done | decide)))) then return
    if ← tryWfStep (evalTactic (← `(tactic| exact Jsonschema.Spec.Guarded.of_singleton _ _ _ 64 (by decide)))) then return
    if ← tryWfStep (evalTactic (← `(tactic|
        exact Jsonschema.Spec.Guarded.of_singleton _ _ _ 64 (by
          simp only [$[$idents:ident],*]
          first | done | decide)))) then return
    throwError m!"jsonschema_wf could not automatically prove `{sExpr}` has no unguarded cycles.\n" ++
      m!"If it uses custom registries, `$anchor`, or `$dynamicRef`, supply an explicit proof via " ++
      m!"`Guarded.of_locallyGuarded`, `Guarded.of_multiResource`, or a manual `GuardedInvariant`."
  | `(tactic| jsonschema_guarded) => do
    evalTactic (← `(tactic| jsonschema_wf))

end Jsonschema.Spec
