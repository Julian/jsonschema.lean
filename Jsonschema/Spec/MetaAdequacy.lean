module

public import Jsonschema.Spec.MetaTheorems

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing
open Jsonschema.Referencing.Metaschemas

/-!
# Typed-AST Meta-Schema Adequacy, Official Meta-Schema Self-Validation & Dialect Separation

Builds on `Jsonschema.Spec.MetaTheorems` (meta-schema guardedness + verified Thompson NFA
regex-to-predicate correspondences) to prove three headline theorem families directly against
the production `Registry.standardMetaschemas` and full declarative semantics (`Validates`):

1. **Typed-AST Meta-Schema Adequacy (`draft202012_typed_ast_adequate`, `v1_typed_ast_adequate`)**:
   - Every well-typed `Draft202012.Schema` whose `unknown` fields do not collide with the 4
     deprecated Draft-07/2019-09 legacy keywords (`definitions`, `dependencies`,
     `$recursiveAnchor`, `$recursiveRef`) is **valid** under the official Draft 2020-12
     meta-schema (`https://json-schema.org/draft/2020-12/schema`).
   - Every well-typed `V1.Schema` whose `$dynamicRef`s use plain-name v1 anchors and whose
     `unknown` extension keys start with `"x-"` is **valid** under the official JSON Schema v1
     meta-schema (`https://json-schema.org/v1/2026`), including full end-to-end verification of
     `properties` + `patternProperties` (`^x-`) + `propertyNames` + `$dynamicRef: "extension"`
     + `unevaluatedProperties: false`.
2. **Official Meta-Schema Self-Validation (`draft202012_metaschema_self_validates`,
   `draft202012_all_vocab_metaschemas_validate`, `v1_metaschema_self_validates`)**:
   One-line corollaries proving that the official Draft 2020-12 root meta-schema, all 8 bundled
   Draft 2020-12 vocabulary meta-schemas, and the official JSON Schema v1 meta-schema validate
   themselves under `Registry.standardMetaschemas`.
3. **Formal Draft 2020-12 vs JSON Schema v1 Dialect Separation Theorems**:
   Three explicit witnesses separating `Specification.draft202012` from `Specification.v1`:
   - `draft202012_vs_v1_ref_dynamicAnchor_separation` (`$ref` targeting `$dynamicAnchor`)
   - `draft202012_vs_v1_dynamicRef_bookend_separation` (unbookended `$dynamicRef` inversion)
   - `draft202012_vs_v1_vocabulary_separation` (custom meta-schema `$vocabulary`)
-/

/-! ### Section 1: Compositional `Validates` & Fuel-Lifting Helpers -/

@[local simp] private theorem spec_d2020_core : Specification.draft202012.vocabularies.core = true := rfl
@[local simp] private theorem spec_d2020_app : Specification.draft202012.vocabularies.applicator = true := rfl
@[local simp] private theorem spec_d2020_val : Specification.draft202012.vocabularies.validation = true := rfl
@[local simp] private theorem spec_d2020_unev : Specification.draft202012.vocabularies.unevaluated = true := rfl
@[local simp] private theorem spec_d2020_dialect : Specification.draft202012.dialect = .draft202012 := rfl
@[local simp] private theorem spec_v1_core : Specification.v1.vocabularies.core = true := rfl
@[local simp] private theorem spec_v1_app : Specification.v1.vocabularies.applicator = true := rfl
@[local simp] private theorem spec_v1_val : Specification.v1.vocabularies.validation = true := rfl
@[local simp] private theorem spec_v1_unev : Specification.v1.vocabularies.unevaluated = true := rfl
@[local simp] private theorem spec_v1_dialect : Specification.v1.dialect = .v1 := rfl

private theorem foldStep_mono_ok {α β : Type} {f1 f2 : β → α → StepResult β}
    (hf : ∀ acc x, StepRefines (f1 acc x) (f2 acc x))
    {xs : List α} {acc res : β} (h : foldStep f1 acc xs = .ok res) :
    foldStep f2 acc xs = .ok res := by
  have hm := foldStep_mono hf xs acc
  rw [h] at hm
  exact hm

private theorem foldStepIdx_mono_ok {α β : Type} {f1 f2 : β → Nat → α → StepResult β}
    (hf : ∀ acc i x, StepRefines (f1 acc i x) (f2 acc i x))
    {xs : List α} {idx : Nat} {acc res : β} (h : foldStepIdx f1 idx acc xs = .ok res) :
    foldStepIdx f2 idx acc xs = .ok res := by
  have hm := foldStepIdx_mono hf xs idx acc
  rw [h] at hm
  exact hm

private theorem v1ExtensionCore_eq :
    v1ExtensionCore = .obj { dynamicAnchor := some "extension" } := rfl

private theorem evalFuel_ok_of_le {reg : Registry} {n m : Nat} (hle : n ≤ m)
    {ctx : EvalCtx} {s : Schema} {v : Value} {out : EvalOutcome}
    (h : evalFuel reg n ctx s v = .ok out) :
    evalFuel reg m ctx s v = .ok out := by
  have hm := evalFuel_mono reg hle ctx s v
  rw [h] at hm
  exact hm

private theorem validates_bool_true' (reg : Registry) (ctx : EvalCtx) (v : Value) :
    Validates reg ctx (.bool true) v :=
  ⟨EvalOutcome.pass [], ⟨1, rfl⟩, rfl⟩

/-- Pure validation-only `SchemaObj` (zero refs/applicators/unevaluated) validates in 1 step
whenever `evalValidationB` succeeds. -/
private theorem validates_pure_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    (hval : evalValidationB ctx.spec.vocabularies o v = true)
    (href : o.ref = none) (hdref : o.dynamicRef = none)
    (hall : o.allOf = none) (hany : o.anyOf = none) (hone : o.oneOf = none)
    (hnot : o.«not» = none) (hif : o.«if» = none) (hdep : o.dependentSchemas = none)
    (hpre : o.prefixItems = none) (hit : o.items = none) (hcont : o.contains = none)
    (hpr : o.properties = none) (hpp : o.patternProperties = none)
    (hadd : o.additionalProperties = none) (hpn : o.propertyNames = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none) :
    Validates reg ctx (.obj o) v := by
  refine ⟨EvalOutcome.pass (collectDirectAnnotations ctx o v), ⟨1, ?_⟩, rfl⟩
  unfold evalFuel evalNode evalObjBody
  simp only [collectValidationErrors_isEmpty_iff, hval,
    evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
    evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
    evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
    evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
    evalUnevaluatedPropertiesStep,
    href, hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
    ite_self, StepResult.bind, StepResult.map, ↓reduceIte, List.nil_append]

/-- Evaluation of a single-`$ref` `SchemaObj` (with optional validation, no other applicators). -/
private theorem evaluatesTo_ref_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    {refStr : String} {t : ResolvedTarget} {out : EvalOutcome}
    (hcore : ctx.spec.vocabularies.core = true)
    (href : o.ref = some refStr)
    (hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = some t)
    (hval : evalValidationB ctx.spec.vocabularies o v = true)
    (hdref : o.dynamicRef = none) (hall : o.allOf = none) (hany : o.anyOf = none)
    (hone : o.oneOf = none) (hnot : o.«not» = none) (hif : o.«if» = none)
    (hdep : o.dependentSchemas = none) (hpre : o.prefixItems = none) (hit : o.items = none)
    (hcont : o.contains = none) (hpr : o.properties = none) (hpp : o.patternProperties = none)
    (hadd : o.additionalProperties = none) (hpn : o.propertyNames = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none)
    (ht : EvaluatesTo reg (ctx.fromResolved t) t.schema v out) :
    ∃ out', EvaluatesTo reg ctx (.obj o) v out' ∧ out'.valid = out.valid := by
  rcases ht with ⟨n, hn⟩
  refine ⟨if out.valid then EvalOutcome.pass (out.annotations ++ collectDirectAnnotations ctx o v)
          else EvalOutcome.fail ((collectValidationErrors ctx.instanceLocation ctx.schemaLocation
            ctx.spec.vocabularies o v) ++ out.errors), ⟨n + 1, ?_⟩, ?_⟩
  · unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href, hres, hn,
      evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
      evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
      evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
      evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
      evalUnevaluatedPropertiesStep,
      hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
      ite_self, StepResult.bind, StepResult.map, ObjAcc.mergeOutcome, List.nil_append]
    cases out.valid <;> rfl
  · cases out.valid <;> rfl

private theorem validates_ref_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj} {v : Value}
    {refStr : String} {t : ResolvedTarget}
    (hcore : ctx.spec.vocabularies.core = true)
    (href : o.ref = some refStr)
    (hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = some t)
    (hval : evalValidationB ctx.spec.vocabularies o v = true)
    (hdref : o.dynamicRef = none) (hall : o.allOf = none) (hany : o.anyOf = none)
    (hone : o.oneOf = none) (hnot : o.«not» = none) (hif : o.«if» = none)
    (hdep : o.dependentSchemas = none) (hpre : o.prefixItems = none) (hit : o.items = none)
    (hcont : o.contains = none) (hpr : o.properties = none) (hpp : o.patternProperties = none)
    (hadd : o.additionalProperties = none) (hpn : o.propertyNames = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none)
    (ht : Validates reg (ctx.fromResolved t) t.schema v) :
    Validates reg ctx (.obj o) v := by
  rcases ht with ⟨out, hout, hv⟩
  rcases evaluatesTo_ref_obj hcore href hres hval hdref hall hany hone hnot hif hdep hpre hit hcont
    hpr hpp hadd hpn hui hup hout with ⟨out', hout', hveq⟩
  exact ⟨out', hout', hveq.trans hv⟩

/-- Validation of a single-`$dynamicRef` `SchemaObj`. -/
private theorem validates_dynRef_obj {reg : Registry} {ctx : EvalCtx} {drefStr : String}
    {t : ResolvedTarget} {v : Value}
    (hcore : ctx.spec.vocabularies.core = true)
    (hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr = some t)
    (ht : Validates reg (ctx.fromResolved t) t.schema v) :
    Validates reg ctx (.obj { dynamicRef := some drefStr }) v := by
  rcases ht with ⟨out, ⟨n, hn⟩, hv⟩
  refine ⟨EvalOutcome.pass (out.annotations ++ collectDirectAnnotations ctx { dynamicRef := some drefStr } v),
    ⟨n + 1, ?_⟩, rfl⟩
  have hval : evalValidationB ctx.spec.vocabularies ({ dynamicRef := some drefStr } : SchemaObj) v = true := by
    unfold evalValidationB; cases ctx.spec.vocabularies.validation <;> simp [optBool]
  unfold evalFuel evalNode evalObjBody
  simp only [collectValidationErrors_isEmpty_iff, hval,
    evalRefStep, evalDynamicRefStep, hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hres, hn, evalAllOfStep, evalAnyOfStep, evalOneOfStep, evalNotStep, evalIfThenElseStep,
    evalDependentSchemasStep, evalPrefixItemsStep, evalItemsStep, evalContainsStep,
    evalPropertiesStep, evalPatternPropertiesStep, evalAdditionalPropertiesStep,
    evalPropertyNamesStep, evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep,
    ite_self, StepResult.bind, StepResult.map, ObjAcc.mergeOutcome, hv, List.nil_append]

/-- Validation of a 2-branch `anyOf` `SchemaObj`. -/
private theorem validates_anyOf_two {reg : Registry} {ctx : EvalCtx} {s0 s1 : Schema} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    {o0 o1 : EvalOutcome}
    (h0 : EvaluatesTo reg (ctx.enterSubschema reg ["anyOf", toString 0] s0) s0 v o0)
    (h1 : EvaluatesTo reg (ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1) s1 v o1)
    (hok : o0.valid = true ∨ o1.valid = true) :
    Validates reg ctx (.obj { anyOf := some [s0, s1] }) v := by
  rcases h0 with ⟨n0, hn0⟩
  rcases h1 with ⟨n1, hn1⟩
  let N := max n0 n1
  have hm0 : evalFuel reg N (ctx.enterSubschema reg ["anyOf", toString 0] s0) s0 v = .ok o0 :=
    evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0
  have hm1 : evalFuel reg N (ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1) s1 v = .ok o1 :=
    evalFuel_ok_of_le (Nat.le_max_right n0 n1) hn1
  have hval : evalValidationB ctx.spec.vocabularies ({ anyOf := some [s0, s1] } : SchemaObj) v = true := by
    unfold evalValidationB; cases ctx.spec.vocabularies.validation <;> simp [optBool]
  have hev : ∃ out, evalFuel reg (N + 1) ctx (.obj { anyOf := some [s0, s1] }) v = .ok out ∧
      out.valid = true := by
    unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, happ,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalOneOfStep, evalNotStep, evalIfThenElseStep, evalDependentSchemasStep,
      evalPrefixItemsStep, evalItemsStep, evalContainsStep, evalPropertiesStep,
      evalPatternPropertiesStep, evalAdditionalPropertiesStep, evalPropertyNamesStep,
      evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep,
      ite_self, StepResult.bind, StepResult.map]
    simp only [foldStepIdx, StepResult.bind]
    rw [hm0, hm1]
    cases hv0 : o0.valid <;> cases hv1 : o1.valid <;> simp_all [ObjAcc.addAnnots, EvalOutcome.pass]
  rcases hev with ⟨out, hout, hv⟩
  exact ⟨out, ⟨N + 1, hout⟩, hv⟩

/-- Uniform-fuel lifting for `evalAllOfStep` (`foldStepIdx`). -/
private theorem foldStepIdx_allOf_valid (reg : Registry) (ctx : EvalCtx) (v : Value)
    (subs : List Schema) (idx : Nat) (an0 : List Annotation) (er0 : List ValidationError)
    (hall : ∀ (j : Nat) (hj : j < subs.length),
      Validates reg (ctx.enterSubschema reg ["allOf", toString (idx + j)] subs[j]) subs[j] v) :
    ∃ n an er,
      foldStepIdx (fun (ok, an, er) i sub =>
        (evalFuel reg n (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
          if res.valid then (ok, an ++ res.annotations, er)
          else (false, an, er ++ res.errors)) idx (true, an0, er0) subs = .ok (true, an, er) := by
  induction subs generalizing idx an0 er0 with
  | nil => exact ⟨0, an0, er0, rfl⟩
  | cons sub rest ih =>
    have h0 := hall 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases h0 with ⟨o0, ⟨n0, hn0⟩, hv0⟩
    have hrest := ih (idx + 1) (an0 ++ o0.annotations) er0 (fun j hj => by
      have hj' := hall (j + 1) (Nat.succ_lt_succ hj)
      have heq : idx + (j + 1) = idx + 1 + j := by omega
      simpa [heq] using hj')
    rcases hrest with ⟨n1, an1, er1, hn1⟩
    let N := max n0 n1
    refine ⟨N, an1, er1, ?_⟩
    simp only [foldStepIdx, StepResult.bind, StepResult.map]
    rw [evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0]
    simp only [hv0, ↓reduceIte]
    exact foldStepIdx_mono_ok
      (fun _ _ _ => stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n0 n1) _ _ _)) hn1

/-- Uniform-fuel lifting for `evalItemsStep` (`foldStepIdx` with `startIdx = 0`). -/
private theorem foldStepIdx_items_valid (reg : Registry) (ctx : EvalCtx) (itemS : Schema)
    (xs : List Value) (idx : Nat) (app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError)
    (hall : ∀ (j : Nat) (hj : j < xs.length),
      Validates reg
        ((ctx.enterSubschema reg ["items"] itemS).withInstanceLoc (ctx.instanceLocation.pushIndex (idx + j)))
        itemS xs[j]) :
    ∃ n app an er,
      foldStepIdx (fun (ok, app, an, er) i item =>
        if i < 0 then .ok (ok, app, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["items"] itemS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
          (evalFuel reg n subCtx itemS item).map fun res =>
            if res.valid then (ok, true, an ++ res.annotations, er)
            else (false, true, an, er ++ res.errors)) idx (true, app0, an0, er0) xs =
        .ok (true, app, an, er) := by
  induction xs generalizing idx app0 an0 er0 with
  | nil => exact ⟨0, app0, an0, er0, rfl⟩
  | cons x rest ih =>
    have h0 := hall 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases h0 with ⟨o0, ⟨n0, hn0⟩, hv0⟩
    have hrest := ih (idx + 1) true (an0 ++ o0.annotations) er0 (fun j hj => by
      have hj' := hall (j + 1) (Nat.succ_lt_succ hj)
      have heq : idx + (j + 1) = idx + 1 + j := by omega
      simpa [heq] using hj')
    rcases hrest with ⟨n1, app1, an1, er1, hn1⟩
    let N := max n0 n1
    refine ⟨N, app1, an1, er1, ?_⟩
    simp only [foldStepIdx, Nat.not_lt_zero, ↓reduceIte, StepResult.bind, StepResult.map]
    rw [evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0]
    simp only [hv0, ↓reduceIte]
    exact foldStepIdx_mono_ok (fun _ i _ => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n0 n1) _ _ _)) hn1

/-- Validation of an array+`items` `SchemaObj` (no `prefixItems`, no other applicators/refs). -/
private theorem validates_arr_items_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj}
    {itemS : Schema} {xs : List Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hval : evalValidationB ctx.spec.vocabularies o (.arr xs) = true)
    (hit : o.items = some itemS)
    (href : o.ref = none) (hdref : o.dynamicRef = none) (hall : o.allOf = none)
    (hany : o.anyOf = none) (hone : o.oneOf = none) (hnot : o.«not» = none)
    (hif : o.«if» = none) (hdep : o.dependentSchemas = none) (hpre : o.prefixItems = none)
    (hcont : o.contains = none) (hpr : o.properties = none) (hpp : o.patternProperties = none)
    (hadd : o.additionalProperties = none) (hpn : o.propertyNames = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none)
    (hitems : ∀ (i : Nat) (hi : i < xs.length),
      Validates reg
        ((ctx.enterSubschema reg ["items"] itemS).withInstanceLoc (ctx.instanceLocation.pushIndex i))
        itemS xs[i]) :
    Validates reg ctx (.obj o) (.arr xs) := by
  rcases foldStepIdx_items_valid reg ctx itemS xs 0 false [] [] (fun j hj => by simpa using hitems j hj) with
    ⟨n, app, an, er, hfold⟩
  cases app with
  | false =>
    refine ⟨EvalOutcome.pass (([] ++ an) ++ collectDirectAnnotations ctx o (.arr xs)), ⟨n + 1, ?_⟩, rfl⟩
    unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
      evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
      evalItemsStep, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
      evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
      evalUnevaluatedPropertiesStep,
      href, hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
      ite_self, StepResult.bind, StepResult.map]
    simp only [StepResult.map] at hfold
    rw [hfold]
    rfl
  | true =>
    refine ⟨EvalOutcome.pass ((([] ++ an) ++ [⟨ctx.instanceLocation, ctx.schemaLocation, "items", .bool true⟩]) ++
      collectDirectAnnotations ctx o (.arr xs)), ⟨n + 1, ?_⟩, rfl⟩
    unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
      evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
      evalItemsStep, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
      evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
      evalUnevaluatedPropertiesStep,
      href, hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
      ite_self, StepResult.bind, StepResult.map]
    simp only [StepResult.map] at hfold
    rw [hfold]
    rfl

/-- Uniform-fuel lifting for `evalAdditionalPropertiesStep` when `properties = none` and `patternProperties = none`. -/
private theorem foldStep_addProps_valid (reg : Registry) (ctx : EvalCtx) (addS : Schema)
    (fs : List (String × Value)) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError)
    (hall : ∀ p ∈ fs, Validates reg
      ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push p.1))
      addS p.2) :
    ∃ n ks an er,
      foldStep (fun (ok, ks, an, er) (k, val) =>
        if ([].any (fun (pk : String × Schema) => pk.1 == k) ||
            [].any (fun (pat : String × Schema) => Regex.test pat.1 k)) then
          .ok (ok, ks, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push k)
          (evalFuel reg n subCtx addS val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors))
        (true, ks0, an0, er0) fs = .ok (true, ks, an, er) := by
  induction fs generalizing ks0 an0 er0 with
  | nil => exact ⟨0, ks0, an0, er0, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨k, val⟩
    rcases hall (k, val) List.mem_cons_self with ⟨o0, ⟨n0, hn0⟩, hv0⟩
    rcases ih (ks0 ++ [k]) (an0 ++ o0.annotations) er0 (fun q hq => hall q (List.mem_cons_of_mem _ hq)) with
      ⟨n1, ks1, an1, er1, hn1⟩
    let N := max n0 n1
    refine ⟨N, ks1, an1, er1, ?_⟩
    simp only [foldStep, List.any_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StepResult.bind, StepResult.map]
    rw [evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0]
    simp only [hv0, ↓reduceIte]
    exact foldStep_mono_ok (fun _ _ => by
      simp only [List.any_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n0 n1) _ _ _)) hn1

/-- Uniform-fuel lifting for `evalPropertyNamesStep`. -/
private theorem foldStep_propNames_valid (reg : Registry) (ctx : EvalCtx) (pnS : Schema)
    (fs : List (String × Value)) (er0 : List ValidationError)
    (hall : ∀ p ∈ fs, Validates reg (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str p.1)) :
    ∃ n er,
      foldStep (fun (ok, er) (k, _) =>
        (evalFuel reg n (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str k)).map fun res =>
          if res.valid then (ok, er) else (false, er ++ res.errors))
        (true, er0) fs = .ok (true, er) := by
  induction fs generalizing er0 with
  | nil => exact ⟨0, er0, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨k, val⟩
    rcases hall (k, val) List.mem_cons_self with ⟨o0, ⟨n0, hn0⟩, hv0⟩
    rcases ih er0 (fun q hq => hall q (List.mem_cons_of_mem _ hq)) with ⟨n1, er1, hn1⟩
    let N := max n0 n1
    refine ⟨N, er1, ?_⟩
    simp only [foldStep, StepResult.bind, StepResult.map]
    rw [evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0]
    simp only [hv0, ↓reduceIte]
    exact foldStep_mono_ok (fun _ _ => stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n0 n1) _ _ _)) hn1

/-- Validation of an object+`additionalProperties` (+ optional `propertyNames`) `SchemaObj`. -/
private theorem validates_obj_addProps_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj}
    {addS : Schema} {fs : List (String × Value)}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hval : evalValidationB ctx.spec.vocabularies o (.obj fs) = true)
    (hadd : o.additionalProperties = some addS)
    (href : o.ref = none) (hdref : o.dynamicRef = none) (hall : o.allOf = none)
    (hany : o.anyOf = none) (hone : o.oneOf = none) (hnot : o.«not» = none)
    (hif : o.«if» = none) (hdep : o.dependentSchemas = none) (hpre : o.prefixItems = none)
    (hit : o.items = none) (hcont : o.contains = none) (hpr : o.properties = none)
    (hpp : o.patternProperties = none) (hui : o.unevaluatedItems = none)
    (hup : o.unevaluatedProperties = none)
    (haddOk : ∀ p ∈ fs, Validates reg
      ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push p.1))
      addS p.2)
    (hpnOk : ∀ pnS, o.propertyNames = some pnS →
      ∀ p ∈ fs, Validates reg (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str p.1)) :
    Validates reg ctx (.obj o) (.obj fs) := by
  rcases foldStep_addProps_valid reg ctx addS fs [] [] [] haddOk with ⟨n1, ks1, an1, er1, hf1⟩
  cases hpn : o.propertyNames with
  | none =>
    refine ⟨EvalOutcome.pass ((([] ++ an1) ++
      [⟨ctx.instanceLocation, ctx.schemaLocation, "additionalProperties", .arr (ks1.map .str)⟩]) ++
      collectDirectAnnotations ctx o (.obj fs)), ⟨n1 + 1, ?_⟩, rfl⟩
    unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
      evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
      evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
      evalAdditionalPropertiesStep, evalPropertyNamesStep, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep,
      href, hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
      Option.getD, ite_self, StepResult.bind, StepResult.map]
    simp only [StepResult.map] at hf1
    rw [hf1]
    rfl
  | some pnS =>
    rcases foldStep_propNames_valid reg ctx pnS fs [] (hpnOk pnS hpn) with ⟨n2, er2, hf2⟩
    let N := max n1 n2
    have hm1 : foldStep (fun (ok, ks, an, er) (k, val) =>
        if ([].any (fun (pk : String × Schema) => pk.1 == k) ||
            [].any (fun (pat : String × Schema) => Regex.test pat.1 k)) then
          .ok (ok, ks, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push k)
          (evalFuel reg N subCtx addS val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors))
        (true, [], [], []) fs = .ok (true, ks1, an1, er1) :=
      foldStep_mono_ok (fun _ _ => by
        simp only [List.any_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact stepRefines_map _ (evalFuel_mono reg (Nat.le_max_left n1 n2) _ _ _)) hf1
    have hm2 : foldStep (fun (ok, er) (k, _) =>
        (evalFuel reg N (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str k)).map fun res =>
          if res.valid then (ok, er) else (false, er ++ res.errors))
        (true, []) fs = .ok (true, er2) :=
      foldStep_mono_ok (fun _ _ => stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n1 n2) _ _ _)) hf2
    refine ⟨EvalOutcome.pass ((([] ++ an1) ++
      [⟨ctx.instanceLocation, ctx.schemaLocation, "additionalProperties", .arr (ks1.map .str)⟩]) ++
      collectDirectAnnotations ctx o (.obj fs)), ⟨N + 1, ?_⟩, rfl⟩
    unfold evalFuel evalNode evalObjBody
    simp only [collectValidationErrors_isEmpty_iff, hval,
      evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
      evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
      evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
      evalAdditionalPropertiesStep, evalPropertyNamesStep, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep,
      href, hdref, hall, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpr, hpp, hadd, hpn, hui, hup,
      Option.getD, ite_self, StepResult.bind, StepResult.map]
    simp only [StepResult.map] at hm1 hm2
    rw [hm1]
    simp only [↓reduceIte]
    rw [hm2]
    rfl

/-- Uniform-fuel lifting for `evalPropertiesStep`, tracking the exact list of matched keys `ks`
(essential for proving `unevaluatedProperties: false` in JSON Schema v1!). -/
private theorem foldStep_props_valid (reg : Registry) (ctx : EvalCtx)
    (fs : List (String × Value)) (props : List (String × Schema))
    (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError)
    (hall : ∀ p ∈ props, ∀ val, Value.lookupField fs p.1 = some val →
      Validates reg
        ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push p.1))
        p.2 val) :
    ∃ n ks an er,
      foldStep (fun (ok, ks, an, er) (k, sub) =>
        match Value.lookupField fs k with
        | none => .ok (ok, ks, an, er)
        | some val =>
          let subCtx := (ctx.enterSubschema reg ["properties", k] sub).withInstanceLoc (ctx.instanceLocation.push k)
          (evalFuel reg n subCtx sub val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors))
        (true, ks0, an0, er0) props = .ok (true, ks, an, er) ∧
      (∀ k, k ∈ ks0 ∨ (k ∈ props.map Prod.fst ∧ (Value.lookupField fs k).isSome = true) → k ∈ ks) := by
  induction props generalizing ks0 an0 er0 with
  | nil => exact ⟨0, ks0, an0, er0, rfl, fun k hk => by rcases hk with h | ⟨h, _⟩; exact h; cases h⟩
  | cons p rest ih =>
    rcases p with ⟨pk, psub⟩
    cases hlk : Value.lookupField fs pk with
    | none =>
      rcases ih ks0 an0 er0 (fun q hq => hall q (List.mem_cons_of_mem _ hq)) with ⟨n, ks, an, er, hfold, hcov⟩
      refine ⟨n, ks, an, er, ?_, ?_⟩
      · simp only [foldStep, hlk, StepResult.bind]; exact hfold
      · intro k hk
        rcases hk with h0 | ⟨hm, hsome⟩
        · exact hcov k (Or.inl h0)
        · simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · rw [hlk] at hsome; cases hsome
          · exact hcov k (Or.inr ⟨hrest, hsome⟩)
    | some val =>
      rcases hall (pk, psub) List.mem_cons_self val hlk with ⟨o0, ⟨n0, hn0⟩, hv0⟩
      rcases ih (ks0 ++ [pk]) (an0 ++ o0.annotations) er0 (fun q hq => hall q (List.mem_cons_of_mem _ hq)) with
        ⟨n1, ks1, an1, er1, hn1, hcov⟩
      let N := max n0 n1
      refine ⟨N, ks1, an1, er1, ?_, ?_⟩
      · simp only [foldStep, hlk, StepResult.bind, StepResult.map]
        rw [evalFuel_ok_of_le (Nat.le_max_left n0 n1) hn0]
        simp only [hv0, ↓reduceIte]
        exact foldStep_mono_ok (fun ⟨ok, ks, an, er⟩ ⟨k, sub⟩ => by
          dsimp only
          cases Value.lookupField fs k with
          | none => rfl
          | some _ => exact stepRefines_map _ (evalFuel_mono reg (Nat.le_max_right n0 n1) _ _ _)) hn1
      · intro k hk
        rcases hk with h0 | ⟨hm, hsome⟩
        · exact hcov k (Or.inl (List.mem_append_left [pk] h0))
        · simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact hcov k (Or.inl (List.mem_append_right ks0 List.mem_cons_self))
          · exact hcov k (Or.inr ⟨hrest, hsome⟩)

/-- Validation of a Draft 2020-12 meta-schema object (having `properties`, optional `allOf`,
and `type: ["object", "boolean"]`, with no other applicators/refs/unevaluated). -/
private theorem validates_d2020_meta_obj {reg : Registry} {ctx : EvalCtx} {o : SchemaObj}
    {props : List (String × Schema)} {v : Value}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hval : evalValidationB ctx.spec.vocabularies o v = true)
    (hpr : o.properties = some props)
    (href : o.ref = none) (hdref : o.dynamicRef = none) (hany : o.anyOf = none)
    (hone : o.oneOf = none) (hnot : o.«not» = none) (hif : o.«if» = none)
    (hdep : o.dependentSchemas = none) (hpre : o.prefixItems = none) (hit : o.items = none)
    (hcont : o.contains = none) (hpp : o.patternProperties = none)
    (hadd : o.additionalProperties = none) (hpn : o.propertyNames = none)
    (hui : o.unevaluatedItems = none) (hup : o.unevaluatedProperties = none)
    (hallOk : ∀ subs, o.allOf = some subs →
      ∀ (j : Nat) (hj : j < subs.length),
        Validates reg (ctx.enterSubschema reg ["allOf", toString j] subs[j]) subs[j] v)
    (hpropsOk : ∀ fs, v = .obj fs → ∀ p ∈ props, ∀ val, Value.lookupField fs p.1 = some val →
      Validates reg
        ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push p.1))
        p.2 val) :
    Validates reg ctx (.obj o) v := by
  have hallRes : ∃ n1, ∀ a : ObjAcc, a.valid = true → ∃ a',
      evalAllOfStep reg (evalFuel reg n1) ctx o v a = .ok a' ∧ a'.valid = true := by
    cases hal : o.allOf with
    | none => exact ⟨0, fun a ha => ⟨a, by simp [evalAllOfStep, hal], ha⟩⟩
    | some subs =>
      rcases foldStepIdx_allOf_valid reg ctx v subs 0 [] [] (fun j hj => by simpa using hallOk subs hal j hj) with
        ⟨n1, an1, er1, hf1⟩
      refine ⟨n1, fun a ha => ⟨a.addAnnots an1, ?_, ha⟩⟩
      unfold evalAllOfStep
      simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hal]
      exact congrArg (StepResult.map _) hf1
  have hpropRes : ∃ n2, ∀ a : ObjAcc, a.valid = true → ∃ a',
      evalPropertiesStep reg (evalFuel reg n2) ctx o v a = .ok a' ∧ a'.valid = true := by
    cases hv : v with
    | obj fs =>
      rcases foldStep_props_valid reg ctx fs props [] [] [] (hpropsOk fs hv) with
        ⟨n2, ks2, an2, er2, hf2, _⟩
      refine ⟨n2, fun a ha => ⟨(a.addAnnots an2).addAnnots
        [⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (ks2.map .str)⟩], ?_, ha⟩⟩
      unfold evalPropertiesStep
      simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpr]
      exact congrArg (StepResult.map _) hf2
    | null | bool _ | num _ | str _ | arr _ =>
      exact ⟨0, fun a ha => ⟨a, by simp [evalPropertiesStep, hpr], ha⟩⟩
  rcases hallRes with ⟨n1, hn1⟩
  rcases hpropRes with ⟨n2, hn2⟩
  let N := max n1 n2
  let initAcc : ObjAcc :=
    { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
      annots := []
      errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v }
  have hinitV : initAcc.valid = true := by
    simp [initAcc, collectValidationErrors_isEmpty_iff, hval]
  rcases hn1 initAcc hinitV with ⟨a1, ha1, ha1v⟩
  have ha1' : evalAllOfStep reg (evalFuel reg N) ctx o v initAcc = .ok a1 := by
    have hm := evalAllOfStep_mono reg (evalFuel_mono reg (Nat.le_max_left n1 n2)) ctx o v initAcc
    rw [ha1] at hm; exact hm
  rcases hn2 a1 ha1v with ⟨a2, ha2, ha2v⟩
  have ha2' : evalPropertiesStep reg (evalFuel reg N) ctx o v a1 = .ok a2 := by
    have hm := evalPropertiesStep_mono reg (evalFuel_mono reg (Nat.le_max_right n1 n2)) ctx o v a1
    rw [ha2] at hm; exact hm
  refine ⟨EvalOutcome.pass (a2.annots ++ collectDirectAnnotations ctx o v), ⟨N + 1, ?_⟩, rfl⟩
  unfold evalFuel evalNode evalObjBody
  simp only [evalRefStep, evalDynamicRefStep, evalAnyOfStep, evalOneOfStep, evalNotStep,
    evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep, evalItemsStep,
    evalContainsStep, evalPatternPropertiesStep, evalAdditionalPropertiesStep,
    evalPropertyNamesStep, evalUnevaluatedItemsStep, evalUnevaluatedPropertiesStep,
    href, hdref, hany, hone, hnot, hif, hdep, hpre, hit, hcont, hpp, hadd, hpn, hui, hup,
    ite_self, StepResult.bind, StepResult.map]
  have ha1'' : evalAllOfStep reg (evalFuel reg N) ctx o v
      { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
        errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v } = .ok a1 := ha1'
  rw [ha1'']
  dsimp only
  rw [ha2']
  simp only [ha2v, ↓reduceIte]

/-! ### Section 2: Refined-Type & Data Invariant Helpers -/

private theorem nodup_getElem_eq {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j := by
  intro xs
  induction xs with
  | nil => intro _ i _ hi; cases hi
  | cons x rest ih =>
    intro hnd i j hi hj heq
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem allUnique_map_str_of_allDistinct {α : Type} [BEq α] [LawfulBEq α]
    (f : α → String) (hinj : ∀ a b, f a = f b → a = b)
    (xs : List α) (hd : allDistinct xs = true) :
    Value.allUnique (xs.map fun a => Value.str (f a)) = true := by
  have hnodup : ∀ (ys : List α), allDistinct ys = true → ys.Nodup := by
    intro ys
    induction ys with
    | nil => intro _; exact List.nodup_nil
    | cons y rest ih =>
      intro h
      simp only [allDistinct, Bool.and_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
      intro hmem
      have hany : rest.any (· == y) = true := List.any_eq_true.mpr ⟨y, hmem, beq_self_eq_true y⟩
      rw [hany] at h; cases h.1
  have hnd : xs.Nodup := hnodup xs hd
  rw [Value.allUnique_iff]
  intro i j hi hj hne heqv
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heqv
  have hstr : f xs[i] = f xs[j] := by
    rw [← Value.eqvB_iff_eqv] at heqv
    rw [Value.eqvB] at heqv
    exact eq_of_beq heqv
  have heq : xs[i] = xs[j] := hinj _ _ hstr
  exact hne (nodup_getElem_eq hnd hi hj heq)

private theorem simpleType_toString_inj (a b : SimpleType) (h : a.toString = b.toString) : a = b := by
  have h1 := SimpleType.ofString?_toString a
  have h2 := SimpleType.ofString?_toString b
  rw [h, h2] at h1
  exact Option.some.inj h1 |>.symm

private theorem decimal_nat_isInteger (n : Nat) :
    SimpleType.integer.matchesProp (.num (Decimal.ofInt (Int.ofNat n))) := by
  simp [SimpleType.matchesProp, Decimal.isInteger, Decimal.ofInt, Decimal.pow10]

private theorem decimal_nat_ge_zero (n : Nat) :
    (Decimal.ofInt 0).le (Decimal.ofInt (Int.ofNat n)) := by
  simp [Decimal.le, Decimal.ofInt, Decimal.pow10]

private theorem posDecimal_gt_zero (p : PosDecimal) :
    (Decimal.ofInt 0).lt p.val := by
  have hpos := p.pos
  unfold Decimal.lt Decimal.ofInt
  simp only [Int.zero_mul]
  have hp10 : (0 : Int) < (Decimal.pow10 0 : Int) := by decide
  simpa using Int.mul_pos hpos hp10

private theorem simpleType_mem_enum (t : SimpleType) :
    SatisfiesEnum [.str "array", .str "boolean", .str "integer", .str "null",
                   .str "number", .str "object", .str "string"] (.str t.toString) := by
  cases t <;> refine ⟨.str _, by simp [SimpleType.toString], Value.eqv_refl _⟩

private theorem d2020_toValueFields_distinct (o : Draft202012.SchemaObj) :
    allDistinct ((Draft202012.Schema.toValueFields o).map Prod.fst) = true := by
  change allDistinct (["$id", "$schema", "$anchor", "$dynamicAnchor", "$ref", "$dynamicRef",
    "$defs", "$vocabulary", "$comment", "allOf", "anyOf", "oneOf", "not", "if", "then", "else",
    "dependentSchemas", "prefixItems", "items", "contains", "maxContains", "minContains",
    "properties", "patternProperties", "additionalProperties", "propertyNames",
    "unevaluatedItems", "unevaluatedProperties", "type", "enum", "const",
    "multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum",
    "maxLength", "minLength", "pattern", "maxItems", "minItems", "uniqueItems",
    "maxProperties", "minProperties", "required", "dependentRequired", "format",
    "contentEncoding", "contentMediaType", "contentSchema",
    "title", "description", "default", "deprecated", "readOnly", "writeOnly", "examples"]) = true
  decide

private theorem v1_toValueFields_distinct (o : V1.SchemaObj) :
    allDistinct ((V1.Schema.toValueFields o).map Prod.fst) = true := by
  change allDistinct (["$id", "$schema", "$anchor", "$dynamicAnchor", "$ref", "$dynamicRef",
    "$defs", "$comment", "allOf", "anyOf", "oneOf", "not", "if", "then", "else",
    "dependentSchemas", "prefixItems", "items", "contains", "maxContains", "minContains",
    "properties", "patternProperties", "additionalProperties", "propertyNames",
    "unevaluatedItems", "unevaluatedProperties", "type", "enum", "const",
    "multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum",
    "maxLength", "minLength", "pattern", "maxItems", "minItems", "uniqueItems",
    "maxProperties", "minProperties", "required", "dependentRequired", "format",
    "contentEncoding", "contentMediaType", "contentSchema",
    "title", "description", "default", "deprecated", "readOnly", "writeOnly", "examples"]) = true
  decide

private theorem lookupField_none_of_forall_ne {es : List (String × Value)} {k : String}
    (hne : ∀ p ∈ es, p.1 ≠ k) :
    Value.lookupField es k = none := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    simp only [Value.lookupField, beq_false_of_ne (hne p List.mem_cons_self),
      Bool.false_eq_true, ↓reduceIte]
    exact ih fun q hq => hne q (List.mem_cons_of_mem _ hq)

/-! ### Section 3: Draft 2020-12 Typed-AST Meta-Schema Adequacy & Self-Validation -/

/-- The 4 deprecated Draft-07 / Draft 2019-09 legacy keywords validated by the official
Draft 2020-12 meta-schema root object. -/
def draft202012LegacyKeywords : List String :=
  ["definitions", "dependencies", "$recursiveAnchor", "$recursiveRef"]

/-- Compliance predicate for `Draft202012.Schema`: none of the 4 deprecated Draft-07/2019-09
legacy keywords (`definitions`, `dependencies`, `$recursiveAnchor`, `$recursiveRef`) appears
as an untyped `unknown` field anywhere in the schema tree. -/
def Draft202012MetaCompliant : Draft202012.Schema → Prop
  | .bool _ => True
  | .obj o =>
    (∀ p ∈ o.unknown.entries, p.1 ∉ draft202012LegacyKeywords) ∧
    (∀ ps (h : o.defs = some ps), ∀ p (hm : p ∈ ps), have := Draft202012.Schema.sz_defs h hm; Draft202012MetaCompliant p.2) ∧
    (∀ nel (h : o.allOf = some nel), ∀ s (hm : s ∈ nel.toList), have := Draft202012.Schema.sz_allOf h hm; Draft202012MetaCompliant s) ∧
    (∀ nel (h : o.anyOf = some nel), ∀ s (hm : s ∈ nel.toList), have := Draft202012.Schema.sz_anyOf h hm; Draft202012MetaCompliant s) ∧
    (∀ nel (h : o.oneOf = some nel), ∀ s (hm : s ∈ nel.toList), have := Draft202012.Schema.sz_oneOf h hm; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.«not» = some s), have := Draft202012.Schema.sz_not h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.«if» = some s), have := Draft202012.Schema.sz_if h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.«then» = some s), have := Draft202012.Schema.sz_then h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.«else» = some s), have := Draft202012.Schema.sz_else h; Draft202012MetaCompliant s) ∧
    (∀ ps (h : o.dependentSchemas = some ps), ∀ p (hm : p ∈ ps), have := Draft202012.Schema.sz_dep h hm; Draft202012MetaCompliant p.2) ∧
    (∀ nel (h : o.prefixItems = some nel), ∀ s (hm : s ∈ nel.toList), have := Draft202012.Schema.sz_prefix h hm; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.items = some s), have := Draft202012.Schema.sz_items h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.contains = some s), have := Draft202012.Schema.sz_contains h; Draft202012MetaCompliant s) ∧
    (∀ ps (h : o.properties = some ps), ∀ p (hm : p ∈ ps), have := Draft202012.Schema.sz_props h hm; Draft202012MetaCompliant p.2) ∧
    (∀ ps (h : o.patternProperties = some ps), ∀ p (hm : p ∈ ps), have := Draft202012.Schema.sz_patProps h hm; Draft202012MetaCompliant p.2) ∧
    (∀ s (h : o.additionalProperties = some s), have := Draft202012.Schema.sz_addProps h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.propertyNames = some s), have := Draft202012.Schema.sz_propNames h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.unevaluatedItems = some s), have := Draft202012.Schema.sz_unevItems h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.unevaluatedProperties = some s), have := Draft202012.Schema.sz_unevProps h; Draft202012MetaCompliant s) ∧
    (∀ s (h : o.contentSchema = some s), have := Draft202012.Schema.sz_contentSchema h; Draft202012MetaCompliant s)
termination_by s => sizeOf s
decreasing_by all_goals exact this

/-- Decidable fuel-indexed checker for `Draft202012MetaCompliant` (reduces purely by `decide`). -/
def checkD2020Compliant : Nat → Draft202012.Schema → Bool
  | 0, _ => false
  | _ + 1, .bool _ => true
  | n + 1, .obj o =>
    o.unknown.entries.all (fun p => !draft202012LegacyKeywords.contains p.1) &&
    optBool o.defs (fun ps => ps.all fun p => checkD2020Compliant n p.2) &&
    optBool o.allOf (fun nel => nel.toList.all (checkD2020Compliant n)) &&
    optBool o.anyOf (fun nel => nel.toList.all (checkD2020Compliant n)) &&
    optBool o.oneOf (fun nel => nel.toList.all (checkD2020Compliant n)) &&
    optBool o.«not» (checkD2020Compliant n) &&
    optBool o.«if» (checkD2020Compliant n) &&
    optBool o.«then» (checkD2020Compliant n) &&
    optBool o.«else» (checkD2020Compliant n) &&
    optBool o.dependentSchemas (fun ps => ps.all fun p => checkD2020Compliant n p.2) &&
    optBool o.prefixItems (fun nel => nel.toList.all (checkD2020Compliant n)) &&
    optBool o.items (checkD2020Compliant n) &&
    optBool o.contains (checkD2020Compliant n) &&
    optBool o.properties (fun ps => ps.all fun p => checkD2020Compliant n p.2) &&
    optBool o.patternProperties (fun ps => ps.all fun p => checkD2020Compliant n p.2) &&
    optBool o.additionalProperties (checkD2020Compliant n) &&
    optBool o.propertyNames (checkD2020Compliant n) &&
    optBool o.unevaluatedItems (checkD2020Compliant n) &&
    optBool o.unevaluatedProperties (checkD2020Compliant n) &&
    optBool o.contentSchema (checkD2020Compliant n)

theorem checkD2020Compliant_sound : ∀ (n : Nat) (s : Draft202012.Schema),
    checkD2020Compliant n s = true → Draft202012MetaCompliant s := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ k ih =>
    intro s h
    cases s with
    | bool _ => rw [Draft202012MetaCompliant.eq_def]; trivial
    | obj o =>
      rw [Draft202012MetaCompliant.eq_def]
      unfold checkD2020Compliant at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hmem
        have ha := List.all_eq_true.mp h1 p hp
        have hc : draft202012LegacyKeywords.contains p.1 = true := List.contains_iff_mem.mpr hmem
        rw [hc] at ha; cases ha
      · intro ps hps p hp; rw [hps] at h2; exact ih p.2 (List.all_eq_true.mp h2 p hp)
      · intro nel hnel x hx; rw [hnel] at h3; exact ih x (List.all_eq_true.mp h3 x hx)
      · intro nel hnel x hx; rw [hnel] at h4; exact ih x (List.all_eq_true.mp h4 x hx)
      · intro nel hnel x hx; rw [hnel] at h5; exact ih x (List.all_eq_true.mp h5 x hx)
      · intro x hx; rw [hx] at h6; exact ih x h6
      · intro x hx; rw [hx] at h7; exact ih x h7
      · intro x hx; rw [hx] at h8; exact ih x h8
      · intro x hx; rw [hx] at h9; exact ih x h9
      · intro ps hps p hp; rw [hps] at h10; exact ih p.2 (List.all_eq_true.mp h10 p hp)
      · intro nel hnel x hx; rw [hnel] at h11; exact ih x (List.all_eq_true.mp h11 x hx)
      · intro x hx; rw [hx] at h12; exact ih x h12
      · intro x hx; rw [hx] at h13; exact ih x h13
      · intro ps hps p hp; rw [hps] at h14; exact ih p.2 (List.all_eq_true.mp h14 p hp)
      · intro ps hps p hp; rw [hps] at h15; exact ih p.2 (List.all_eq_true.mp h15 p hp)
      · intro x hx; rw [hx] at h16; exact ih x h16
      · intro x hx; rw [hx] at h17; exact ih x h17
      · intro x hx; rw [hx] at h18; exact ih x h18
      · intro x hx; rw [hx] at h19; exact ih x h19
      · intro x hx; rw [hx] at h20; exact ih x h20

/-- Helper: resolve `"$dynamicRef": "#meta"` from any Draft 2020-12 meta-schema URI when the
outermost frame is `draft202012MetaUri`. -/
private theorem resolveDynMeta_d2020 {curUri : String} {sc : DynamicScope}
    (hcur : sc.currentBaseUri = curUri)
    (hhead : sc.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩)
    (hmem : curUri ∈ [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
      draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
      draft202012FormatAnnotUri, draft202012ContentUri]) :
    ∃ t, Registry.standardMetaschemas.resolveDynamicRef sc .draft202012 "#meta" = some t ∧
      t.schema = d2020SchemaCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012MetaUri ∧
      t.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ := by
  have hcurLookup : ∃ initRes,
      Uri.splitFragment (Uri.resolve curUri "#meta") = (curUri, some "meta") ∧
      Registry.standardMetaschemas.resources.get? curUri = some initRes ∧
      initRes.dynamicAnchors.contains "meta" = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, stdMeta_get?_schema, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_core, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_applicator, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_unevaluated, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_validation, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_metaData, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_formatAnnot, mkDraft202012MetaResource_contains_meta _ _⟩
    · exact ⟨_, rfl, stdMeta_get?_content, mkDraft202012MetaResource_contains_meta _ _⟩
  rcases hcurLookup with ⟨initRes, hsp, hgetInit, hcont⟩
  cases hframes : sc.frames with
  | nil => rw [hframes] at hhead; cases hhead
  | cons hd tl =>
    rw [hframes] at hhead; injection hhead with hhd; subst hhd
    have hfind : Registry.findOutermostDynamicAnchor Registry.standardMetaschemas
        ((⟨draft202012MetaUri, Specification.draft202012⟩ :: tl) ++ [⟨initRes.baseUri, initRes.spec⟩]) "meta" =
        some (draft202012SchemaResource, ⟨JsonPointer.empty, draft202012SchemaTyped.toValue, draft202012SchemaTyped.toCore⟩) := by
      rw [List.cons_append]
      exact findOutermost_cons_some (f := ⟨draft202012MetaUri, Specification.draft202012⟩)
        stdMeta_get?_schema (mkDraft202012MetaResource_dynAnchor_meta _ _)
    unfold Registry.resolveDynamicRef
    have hpd : Uri.percentDecode "meta" = "meta" := by decide
    have hpn : Uri.isPlainNameFragment "meta" = true := by decide
    simp only [hcur, hsp, hpd, hpn, hgetInit, hcont, ↓reduceIte, hframes, hfind]
    refine ⟨_, rfl, ?_, rfl, ?_, ?_⟩
    · exact d2020Schema_toCore_eq
    · exact DynamicScope.currentBaseUri_push _ _ _
    · exact dynamicScope_head?_push (by rw [hframes]; rfl) _ _

/-- Helper: `enterSubschema` on a subschema with `o.id = none` preserves `spec` and `dynamicScope`. -/
private theorem enterSubschema_noId {reg : Registry} (ctx : EvalCtx) (kws : List String)
    (sub : Schema) (hnoId : match sub with | .obj o => o.id = none | .bool _ => True) :
    (ctx.enterSubschema reg kws sub).spec = ctx.spec ∧
    (ctx.enterSubschema reg kws sub).dynamicScope = ctx.dynamicScope := by
  cases sub with
  | bool _ => exact ⟨rfl, rfl⟩
  | obj o => simp only at hnoId; simp [EvalCtx.enterSubschema, hnoId]

/-- Goal-directed wrapper around `enterSubschema_noId` + `withInstanceLoc` so callers never need
to repeat the subschema expression. -/
private theorem validates_enterSubschema_noId {reg : Registry} {ctx : EvalCtx}
    {kws : List String} {sub : Schema} {loc : JsonPointer} {v : Value}
    (hnoId : match sub with | .obj o => o.id = none | .bool _ => True)
    (h : ∀ ctx' : EvalCtx, ctx'.spec = ctx.spec → ctx'.dynamicScope = ctx.dynamicScope →
      Validates reg ctx' sub v) :
    Validates reg ((ctx.enterSubschema reg kws sub).withInstanceLoc loc) sub v := by
  have ⟨hsp, hsc⟩ := enterSubschema_noId (reg := reg) ctx kws sub hnoId
  exact h _ (by simp [EvalCtx.withInstanceLoc, hsp]) (by simp [EvalCtx.withInstanceLoc, hsc])

/-- Reusable local-`$defs` lookup lemmas for Draft 2020-12 vocab meta-schemas. -/
private theorem resolveRef_d2020_core_anchorString {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012CoreUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/anchorString" = some t ∧
      t.schema = d2020AnchorStringCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012CoreUri ∧
      t.dynamicScope = sc.push draft202012CoreUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012CoreUri "#/$defs/anchorString" "anchorString"
    d2020AnchorStringCore hcur stdMeta_get?_core (by decide) (by decide) rfl rfl (by
      change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Core_toCore_eq]
      simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020AnchorStringCore,
        draft202012AnchorRegex_source, Option.map, List.map, Option.getD, List.find?,
        TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_core_uriString {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012CoreUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/uriString" = some t ∧
      t.schema = d2020UriStringCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012CoreUri ∧
      t.dynamicScope = sc.push draft202012CoreUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012CoreUri "#/$defs/uriString" "uriString"
    d2020UriStringCore hcur stdMeta_get?_core (by decide) (by decide) rfl rfl (by
      change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Core_toCore_eq]
      simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020UriStringCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_core_uriRefString {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012CoreUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/uriReferenceString" = some t ∧
      t.schema = d2020UriRefStringCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012CoreUri ∧
      t.dynamicScope = sc.push draft202012CoreUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012CoreUri "#/$defs/uriReferenceString" "uriReferenceString"
    d2020UriRefStringCore hcur stdMeta_get?_core (by decide) (by decide) rfl rfl (by
      change (match draft202012CoreTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Core_toCore_eq]
      simp only [d2020CoreCore, draft202012CoreTyped, d2020ToCoreFuel, d2020UriRefStringCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_app_schemaArray {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012ApplicatorUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/schemaArray" = some t ∧
      t.schema = d2020SchemaArrayCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012ApplicatorUri ∧
      t.dynamicScope = sc.push draft202012ApplicatorUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012ApplicatorUri "#/$defs/schemaArray" "schemaArray"
    d2020SchemaArrayCore hcur stdMeta_get?_applicator (by decide) (by decide) rfl rfl (by
      change (match draft202012ApplicatorTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Applicator_toCore_eq]
      simp only [d2020ApplicatorCore, draft202012ApplicatorTyped, d2020ToCoreFuel, d2020SchemaArrayCore,
        d2020DynMeta, Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_val_nonNegInt {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012ValidationUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/nonNegativeInteger" = some t ∧
      t.schema = d2020NonNegIntCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012ValidationUri ∧
      t.dynamicScope = sc.push draft202012ValidationUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/nonNegativeInteger" "nonNegativeInteger"
    d2020NonNegIntCore hcur stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
      change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Validation_toCore_eq]
      simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020NonNegIntCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_val_nonNegIntDef0 {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012ValidationUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/nonNegativeIntegerDefault0" = some t ∧
      t.schema = d2020NonNegIntDef0Core ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012ValidationUri ∧
      t.dynamicScope = sc.push draft202012ValidationUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/nonNegativeIntegerDefault0" "nonNegativeIntegerDefault0"
    d2020NonNegIntDef0Core hcur stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
      change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Validation_toCore_eq]
      simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020NonNegIntDef0Core,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_val_simpleTypes {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012ValidationUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/simpleTypes" = some t ∧
      t.schema = d2020SimpleTypesCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012ValidationUri ∧
      t.dynamicScope = sc.push draft202012ValidationUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/simpleTypes" "simpleTypes"
    d2020SimpleTypesCore hcur stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
      change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Validation_toCore_eq]
      simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020SimpleTypesCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

private theorem resolveRef_d2020_val_stringArray {sc : DynamicScope}
    (hcur : sc.currentBaseUri = draft202012ValidationUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .draft202012 "#/$defs/stringArray" = some t ∧
      t.schema = d2020StringArrayCore ∧ t.spec = Specification.draft202012 ∧
      t.dynamicScope.currentBaseUri = draft202012ValidationUri ∧
      t.dynamicScope = sc.push draft202012ValidationUri Specification.draft202012 :=
  resolveRef_d2020_localDef draft202012ValidationUri "#/$defs/stringArray" "stringArray"
    d2020StringArrayCore hcur stdMeta_get?_validation (by decide) (by decide) rfl rfl (by
      change (match draft202012ValidationTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [d2020Validation_toCore_eq]
      simp only [d2020ValidationCore, draft202012ValidationTyped, d2020ToCoreFuel, d2020StringArrayCore,
        d2020Type, Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl)

/-- Helper: leaf `nonNegativeInteger` & `nonNegativeIntegerDefault0` validate any `Nat`. -/
private theorem validates_nonNegInt_ref {reg : Registry} {ctx : EvalCtx} {n : Nat}
    {o : SchemaObj} {t : ResolvedTarget}
    (hspec : ctx.spec = Specification.draft202012 ∨ ctx.spec = Specification.v1)
    (href : o.ref = some "#/$defs/nonNegativeInteger")
    (hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect "#/$defs/nonNegativeInteger" = some t)
    (htsch : t.schema = d2020NonNegIntCore)
    (_htspec : t.spec = ctx.spec)
    (hval : evalValidationB ctx.spec.vocabularies o (.num (Decimal.ofInt (Int.ofNat n))) = true)
    (hrest : o.dynamicRef = none ∧ o.allOf = none ∧ o.anyOf = none ∧ o.oneOf = none ∧
      o.«not» = none ∧ o.«if» = none ∧ o.dependentSchemas = none ∧ o.prefixItems = none ∧
      o.items = none ∧ o.contains = none ∧ o.properties = none ∧ o.patternProperties = none ∧
      o.additionalProperties = none ∧ o.propertyNames = none ∧
      o.unevaluatedItems = none ∧ o.unevaluatedProperties = none) :
    Validates reg ctx (.obj o) (.num (Decimal.ofInt (Int.ofNat n))) := by
  have hcore : ctx.spec.vocabularies.core = true := by rcases hspec with h | h <;> simp [h]
  rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  refine validates_ref_obj hcore href hres hval h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ?_
  rw [htsch]
  refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [evalValidationB_iff]; intro _
  refine ⟨⟨.integer, List.mem_cons_self, decimal_nat_isInteger n⟩, trivial, trivial, trivial,
    trivial, trivial, fun _ hm => by injection hm with h'; subst h'; exact decimal_nat_ge_zero n,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Helper: leaf `stringArray` validates any `UniqueStrings`. -/
private theorem validates_stringArray_core {reg : Registry} {ctx : EvalCtx} (u : UniqueStrings)
    (happ : ctx.spec.vocabularies.applicator = true) :
    Validates reg ctx d2020StringArrayCore u.toValue := by
  unfold UniqueStrings.toValue d2020StringArrayCore
  refine validates_arr_items_obj happ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  · rw [evalValidationB_iff]; intro _
    refine ⟨⟨.array, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial, trivial, trivial⟩
    intro _ xs hxs
    injection hxs with hxe; subst hxe
    exact (Value.allUnique_iff _).mp (allUnique_map_str_of_allDistinct id (fun _ _ h => h) u.items u.distinct)
  · intro i hi
    simp only [List.getElem_map]
    refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [evalValidationB_iff]; intro _
    exact ⟨⟨.string, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Helper: `"type"` property `anyOf: [$ref simpleTypes, { type: array, items: $ref simpleTypes, minItems: 1, uniqueItems: true }]`
validates ANY `TypeConstraint` (in either Draft 2020-12 or v1!). -/
private theorem validates_type_constraint {reg : Registry} {ctx : EvalCtx} (tc : TypeConstraint)
    (hspec : ctx.spec = Specification.draft202012 ∨ ctx.spec = Specification.v1)
    (hresSimple : ∀ sc : DynamicScope, sc = ctx.dynamicScope →
      ∃ t, reg.resolveRef sc ctx.spec.dialect "#/$defs/simpleTypes" = some t ∧
        t.schema = d2020SimpleTypesCore ∧ t.spec = ctx.spec) :
    Validates reg ctx
      (.obj { anyOf := some [
        .obj { ref := some "#/$defs/simpleTypes" },
        .obj { «type» := some [.array], items := some (.obj { ref := some "#/$defs/simpleTypes" }),
               minItems := some 1, uniqueItems := some true } ] })
      tc.toValue := by
  have hcore : ctx.spec.vocabularies.core = true := by rcases hspec with h | h <;> simp [h]
  have happ : ctx.spec.vocabularies.applicator = true := by rcases hspec with h | h <;> simp [h]
  let s0 : Schema := .obj { ref := some "#/$defs/simpleTypes" }
  let s1 : Schema := .obj { «type» := some [.array], items := some s0, minItems := some 1, uniqueItems := some true }
  have hbranch0_eval : ∀ v : Value, ∃ out0,
      EvaluatesTo reg (ctx.enterSubschema reg ["anyOf", toString 0] s0) s0 v out0 ∧
      (out0.valid = true ↔ SatisfiesEnum [.str "array", .str "boolean", .str "integer", .str "null",
        .str "number", .str "object", .str "string"] v) := by
    intro v
    have ⟨hsp0, hsc0⟩ := enterSubschema_noId (reg := reg) ctx ["anyOf", toString 0] s0 rfl
    rcases hresSimple _ hsc0 with ⟨t, hrt, htsch, htspec⟩
    have hval0 : evalValidationB (ctx.enterSubschema reg ["anyOf", toString 0] s0).spec.vocabularies
        ({ ref := some "#/$defs/simpleTypes" } : SchemaObj) v = true := by
      unfold evalValidationB; cases (ctx.enterSubschema reg ["anyOf", toString 0] s0).spec.vocabularies.validation <;> simp [optBool]
    have hleaf : ∃ outL, EvaluatesTo reg ((ctx.enterSubschema reg ["anyOf", toString 0] s0).fromResolved t)
        d2020SimpleTypesCore v outL ∧
        outL.valid = evalValidationB ctx.spec.vocabularies
          { «enum» := some [.str "array", .str "boolean", .str "integer", .str "null",
                            .str "number", .str "object", .str "string"] } v := by
      let enumObj : SchemaObj :=
        { «enum» := some [.str "array", .str "boolean", .str "integer", .str "null",
                          .str "number", .str "object", .str "string"] }
      have hev1 : evalFuel reg 1 ((ctx.enterSubschema reg ["anyOf", toString 0] s0).fromResolved t)
          d2020SimpleTypesCore v = .ok (
            if evalValidationB ctx.spec.vocabularies enumObj v then
              EvalOutcome.pass ([] ++ collectDirectAnnotations ((ctx.enterSubschema reg ["anyOf", toString 0] s0).fromResolved t) enumObj v)
            else
              EvalOutcome.fail (collectValidationErrors
                ((ctx.enterSubschema reg ["anyOf", toString 0] s0).fromResolved t).instanceLocation
                ((ctx.enterSubschema reg ["anyOf", toString 0] s0).fromResolved t).schemaLocation
                ctx.spec.vocabularies enumObj v)) := by
        unfold evalFuel evalNode evalObjBody d2020SimpleTypesCore
        simp only [collectValidationErrors_isEmpty_iff, EvalCtx.fromResolved, htspec,
          evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
          evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
          evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
        rfl
      refine ⟨_, ⟨1, hev1⟩, ?_⟩
      cases evalValidationB ctx.spec.vocabularies enumObj v <;> rfl
    rcases hleaf with ⟨outL, houtL, hlv⟩
    rw [← htsch] at houtL
    rcases evaluatesTo_ref_obj (by rw [hsp0]; exact hcore) rfl (by rw [hsp0]; exact hrt) hval0
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl houtL with ⟨out0, hout0, hv0⟩
    refine ⟨out0, hout0, ?_⟩
    rw [hv0, hlv, evalValidationB_iff]
    have hvalVoc : ctx.spec.vocabularies.validation = true := by rcases hspec with h | h <;> simp [h]
    simp [SatisfiesValidation, hvalVoc, optProp]
  cases tc with
  | single t =>
    rcases hbranch0_eval (.str t.toString) with ⟨o0, ho0, ho0iff⟩
    have ho0v : o0.valid = true := ho0iff.mpr (simpleType_mem_enum t)
    -- Branch 1 terminates in 1 step on `.str _` (not an array, so `items` skipped!)
    have ho1 : ∃ o1, EvaluatesTo reg (ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1) s1 (.str t.toString) o1 := by
      let b1Obj : SchemaObj :=
        { «type» := some [.array], items := some s0, minItems := some 1, uniqueItems := some true }
      let ctx1 := ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1
      let valErrs := collectValidationErrors ctx1.instanceLocation ctx1.schemaLocation
        ctx1.spec.vocabularies b1Obj (.str t.toString)
      let o1 : EvalOutcome :=
        if valErrs.isEmpty then
          EvalOutcome.pass ([] ++ collectDirectAnnotations ctx1 b1Obj (.str t.toString))
        else
          EvalOutcome.fail valErrs
      refine ⟨o1, 1, ?_⟩
      unfold evalFuel evalNode evalObjBody
      simp only [s1, evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
        evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
        evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
        evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
        evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
      rfl
    rcases ho1 with ⟨o1, ho1⟩
    exact validates_anyOf_two happ ho0 ho1 (Or.inl ho0v)
  | many ts hd =>
    rcases hbranch0_eval (TypeConstraint.toValue (.many ts hd)) with ⟨o0, ho0, _⟩
    have hb1 : Validates reg (ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1) s1
        (.arr (ts.toList.map fun t => .str t.toString)) := by
      have ⟨hsp1, hsc1⟩ := enterSubschema_noId (reg := reg) ctx ["anyOf", toString (0 + 1)] s1 rfl
      refine validates_arr_items_obj (by rw [hsp1]; exact happ) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      · rw [evalValidationB_iff]; intro _
        refine ⟨⟨.array, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial,
          fun xs hxs => by injection hxs with h'; subst h'; simp [NonEmptyList.toList],
          fun _ xs hxs => by
            injection hxs with h'; subst h'
            exact (Value.allUnique_iff _).mp (allUnique_map_str_of_allDistinct SimpleType.toString simpleType_toString_inj ts.toList hd),
          trivial, trivial, trivial, trivial⟩
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        have ⟨hsp2, hsc2⟩ := enterSubschema_noId (reg := reg)
          (ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1) ["items"] s0 rfl
        have hsp2' : (((ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1).enterSubschema reg ["items"] s0).withInstanceLoc
            ((ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1).instanceLocation.pushIndex i)).spec = ctx.spec := by
          rw [EvalCtx.withInstanceLoc, hsp2, hsp1]
        have hsc2' : (((ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1).enterSubschema reg ["items"] s0).withInstanceLoc
            ((ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1).instanceLocation.pushIndex i)).dynamicScope = ctx.dynamicScope := by
          rw [EvalCtx.withInstanceLoc, hsc2, hsc1]
        rcases hresSimple _ hsc2' with ⟨t, hrt, htsch, _⟩
        refine validates_ref_obj (by rw [hsp2']; exact hcore) rfl (by rw [hsp2']; exact hrt)
          (by unfold evalValidationB; cases (((ctx.enterSubschema reg ["anyOf", toString (0 + 1)] s1).enterSubschema reg ["items"] s0).withInstanceLoc _).spec.vocabularies.validation <;> simp [optBool])
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
        rw [htsch]
        refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rw [evalValidationB_iff]; intro _
        exact ⟨trivial, simpleType_mem_enum ts.toList[i], trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    rcases hb1 with ⟨o1, ho1, hv1⟩
    exact validates_anyOf_two happ ho0 ho1 (Or.inr hv1)

/-- Helper: `"$dynamicRef": "#meta"` inside any Draft 2020-12 vocab meta-schema delegates via
`ihSub` to any strictly smaller compliant `Draft202012.Schema`. -/
private theorem validates_d2020_dynMeta_sub (curUri : String) {ctx : EvalCtx}
    {sub : Draft202012.Schema}
    (hspec : ctx.spec = Specification.draft202012)
    (hcur : ctx.dynamicScope.currentBaseUri = curUri)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩)
    (hmem : curUri ∈ [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
      draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
      draft202012FormatAnnotUri, draft202012ContentUri])
    (hih : ∀ ctx' : EvalCtx, ctx'.spec = Specification.draft202012 →
      ctx'.dynamicScope.currentBaseUri = draft202012MetaUri →
      ctx'.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
      Validates Registry.standardMetaschemas ctx' d2020SchemaCore sub.toValue) :
    Validates Registry.standardMetaschemas ctx (.obj { dynamicRef := some "#meta" }) sub.toValue := by
  rcases resolveDynMeta_d2020 hcur hhead hmem with ⟨t, hrt, htsch, htspec, htcur, hthead⟩
  refine validates_dynRef_obj (by simp [hspec]) (by rw [hspec]; exact hrt) ?_
  rw [htsch]
  exact hih (ctx.fromResolved t) htspec htcur hthead

/-- Helper: object mapping strings to subschemas (`$defs`, `properties`, `dependentSchemas`, `patternProperties`). -/
private theorem validates_d2020_schemaMap (curUri : String) {ctx : EvalCtx}
    {fs : List (String × Value)} {pn? : Option Schema} {def? : Option Value}
    (hspec : ctx.spec = Specification.draft202012)
    (hcur : ctx.dynamicScope.currentBaseUri = curUri)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩)
    (hmem : curUri ∈ [draft202012MetaUri, draft202012CoreUri, draft202012ApplicatorUri,
      draft202012UnevaluatedUri, draft202012ValidationUri, draft202012MetaDataUri,
      draft202012FormatAnnotUri, draft202012ContentUri])
    (hpn : ∀ pnS, pn? = some pnS → pnS = .obj { format := some "regex" })
    (hvals : ∀ p ∈ fs, ∃ sub : Draft202012.Schema, p.2 = sub.toValue ∧
      ∀ ctx' : EvalCtx, ctx'.spec = Specification.draft202012 →
        ctx'.dynamicScope.currentBaseUri = draft202012MetaUri →
        ctx'.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
        Validates Registry.standardMetaschemas ctx' d2020SchemaCore sub.toValue) :
    Validates Registry.standardMetaschemas ctx
      (.obj { «type» := some [.object],
              additionalProperties := some (.obj { dynamicRef := some "#meta" }),
              propertyNames := pn?, default := def? })
      (.obj fs) := by
  refine validates_obj_addProps_obj (by simp [hspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
  · rw [evalValidationB_iff]; intro _
    exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro p hp
    rcases hvals p hp with ⟨sub, hpeq, hih⟩
    rw [hpeq]
    have ⟨hsp, hsc⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
      ["additionalProperties"] (.obj { dynamicRef := some "#meta" }) rfl
    exact validates_d2020_dynMeta_sub curUri
      (by simp [EvalCtx.withInstanceLoc, hsp, hspec])
      (by simp [EvalCtx.withInstanceLoc, hsc, hcur])
      (by simp [EvalCtx.withInstanceLoc, hsc, hhead]) hmem hih
  · intro pnS hpnS p _
    rw [hpn pnS hpnS]
    refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [evalValidationB_iff]; intro _
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Helper: `schemaArray` (`allOf`, `anyOf`, `oneOf`, `prefixItems`) in `meta/applicator`. -/
private theorem validates_d2020_schemaArray {ctx : EvalCtx} {nel : NonEmptyList Draft202012.Schema}
    (hspec : ctx.spec = Specification.draft202012)
    (hcur : ctx.dynamicScope.currentBaseUri = draft202012ApplicatorUri)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩)
    (hsubs : ∀ s ∈ nel.toList, ∀ ctx' : EvalCtx, ctx'.spec = Specification.draft202012 →
      ctx'.dynamicScope.currentBaseUri = draft202012MetaUri →
      ctx'.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
      Validates Registry.standardMetaschemas ctx' d2020SchemaCore s.toValue) :
    Validates Registry.standardMetaschemas ctx (.obj { ref := some "#/$defs/schemaArray" })
      (.arr (nel.toList.map Draft202012.Schema.toValue)) := by
  rcases resolveRef_d2020_app_schemaArray hcur with ⟨t, hrt, htsch, htspec, htcur, htsc⟩
  refine validates_ref_obj (by simp [hspec]) rfl (by rw [hspec]; exact hrt)
    (by rw [hspec]; rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [htsch]
  unfold d2020SchemaArrayCore
  refine validates_arr_items_obj (by simp [EvalCtx.fromResolved, htspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  · rw [evalValidationB_iff]; intro _
    exact ⟨⟨.array, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial,
      fun xs hxs => by injection hxs with h'; subst h'; simp [NonEmptyList.toList],
      trivial, trivial, trivial, trivial, trivial⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have ⟨hsp, hsc⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas)
      (ctx.fromResolved t) ["items"] (.obj { dynamicRef := some "#meta" }) rfl
    exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
      (by rw [EvalCtx.withInstanceLoc, hsp]; simp [EvalCtx.fromResolved, htspec])
      (by rw [EvalCtx.withInstanceLoc, hsc]; simp [EvalCtx.fromResolved, htcur])
      (by rw [EvalCtx.withInstanceLoc, hsc]; simp [EvalCtx.fromResolved, htsc, dynamicScope_head?_push hhead])
      (by simp) (hsubs _ (List.getElem_mem hi))

/-- Helper: pure `type: string` / `type: boolean` / `type: number` validation. -/
private theorem validates_simple_type_obj {reg : Registry} {ctx : EvalCtx}
    {t : SimpleType} {v : Value} {fmt : Option String} {def? : Option Value}
    (ht : t.matchesProp v) :
    Validates reg ctx (.obj { «type» := some [t], format := fmt, default := def? }) v := by
  refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [evalValidationB_iff]; intro _
  exact ⟨⟨t, List.mem_cons_self, ht⟩, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Helper: `array` with `items: true` (`enum`, `examples`). -/
private theorem validates_arr_items_true {reg : Registry} {ctx : EvalCtx} {xs : List Value}
    (happ : ctx.spec.vocabularies.applicator = true) :
    Validates reg ctx (.obj { «type» := some [.array], items := some (.bool true) }) (.arr xs) := by
  refine validates_arr_items_obj happ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => validates_bool_true' _ _ _)
  rw [evalValidationB_iff]; intro _
  exact ⟨⟨.array, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/--
**Theorem 4C-1 — Draft 2020-12 Typed-AST Meta-Schema Adequacy (General Context)**:
Every well-typed `Draft202012.Schema` satisfying `Draft202012MetaCompliant` is validated by the
official Draft 2020-12 meta-schema (`draft202012SchemaTyped`) in `Registry.standardMetaschemas`.
-/
theorem draft202012_typed_ast_adequate_ctx :
    ∀ (s : Draft202012.Schema), Draft202012MetaCompliant s →
      ∀ (ctx : EvalCtx),
        ctx.spec = Specification.draft202012 →
        ctx.dynamicScope.currentBaseUri = draft202012MetaUri →
        ctx.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
        Validates Registry.standardMetaschemas ctx d2020SchemaCore s.toValue := by
  have hstrong : ∀ (sz : Nat) (s : Draft202012.Schema), sizeOf s ≤ sz → Draft202012MetaCompliant s →
      ∀ (ctx : EvalCtx),
        ctx.spec = Specification.draft202012 →
        ctx.dynamicScope.currentBaseUri = draft202012MetaUri →
        ctx.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
        Validates Registry.standardMetaschemas ctx d2020SchemaCore s.toValue := by
    intro sz
    induction sz with
    | zero => intro s hle; cases s <;> simp at hle
    | succ sz' ih =>
      intro s hsz hcomp ctx hspec hcur hhead
      -- Helper to prove any of the 7 vocab meta-schema branches in `allOf`
      have hvocabBool : ∀ (o : SchemaObj) (props : List (String × Schema)) (b : Bool) (c : EvalCtx),
          c.spec = Specification.draft202012 →
          o.«type» = some [.object, .boolean] → o.properties = some props →
          o.ref = none → o.dynamicRef = none → o.allOf = none → o.anyOf = none → o.oneOf = none →
          o.«not» = none → o.«if» = none → o.dependentSchemas = none → o.prefixItems = none →
          o.items = none → o.contains = none → o.patternProperties = none →
          o.additionalProperties = none → o.propertyNames = none →
          o.unevaluatedItems = none → o.unevaluatedProperties = none →
          o.«enum» = none → o.«const» = none → o.multipleOf = none → o.maximum = none →
          o.exclusiveMaximum = none → o.minimum = none → o.exclusiveMinimum = none →
          o.maxLength = none → o.minLength = none → o.pattern = none → o.maxItems = none →
          o.minItems = none → o.uniqueItems = none → o.maxProperties = none →
          o.minProperties = none → o.required = none → o.dependentRequired = none →
          Validates Registry.standardMetaschemas c (.obj o) (.bool b) := by
        intro o props b c hsp hty hpr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
          hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17
        refine validates_d2020_meta_obj (by simp [hsp]) ?_ hpr h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
          (fun _ h => by rw [h3] at h; cases h) (fun _ h => by cases h)
        rw [evalValidationB_iff]; intro _
        simp [hty, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17,
          optProp, SatisfiesType, SimpleType.matchesProp]
      cases s with
      | bool b =>
        rw [Draft202012.Schema.toValue_bool]
        refine validates_d2020_meta_obj (by simp [hspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
          (fun _ h => by cases h)
        · rw [evalValidationB_iff]; intro _
          exact ⟨⟨.boolean, List.mem_cons_of_mem _ List.mem_cons_self, trivial⟩, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial⟩
        · intro subs hsubs j hj
          have hsubseq : subs = [
            .obj { ref := some "meta/core" }, .obj { ref := some "meta/applicator" },
            .obj { ref := some "meta/unevaluated" }, .obj { ref := some "meta/validation" },
            .obj { ref := some "meta/meta-data" }, .obj { ref := some "meta/format-annotation" },
            .obj { ref := some "meta/content" }] := by
            injection hsubs with h'; exact h'.symm
          subst hsubseq
          have hstep : ∀ (rStr tUri : String) (tRes : Resource) (tCore : Schema),
              Registry.standardMetaschemas.resources.get? tUri = some tRes →
              (rStr == "#") = false → Registry.parseSimpleDefRef rStr = none →
              Uri.splitFragment (Uri.resolve draft202012MetaUri rStr) = (tUri, none) →
              tRes.baseUri = tUri → tRes.spec = Specification.draft202012 → tRes.schema = tCore →
              (∀ c' : EvalCtx, c'.spec = Specification.draft202012 → Validates Registry.standardMetaschemas c' tCore (.bool b)) →
              Validates Registry.standardMetaschemas
                (ctx.enterSubschema Registry.standardMetaschemas ["allOf", toString j] (.obj { ref := some rStr }))
                (.obj { ref := some rStr }) (.bool b) := by
            intro rStr tUri tRes tCore hget hnh hnd hsp hbu htsp htsch hvalid
            have ⟨hs', hd'⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
              ["allOf", toString j] (.obj { ref := some rStr }) rfl
            rcases resolveRef_d2020_cross_root rStr tUri
                (scope := (ctx.enterSubschema Registry.standardMetaschemas ["allOf", toString j] (.obj { ref := some rStr })).dynamicScope)
                (by rw [hd']; exact hcur) hget hnh hnd hsp hbu htsp htsch with
              ⟨t, hrt, htsc, hts, _, _⟩
            refine validates_ref_obj (by rw [hs', hspec]; rfl) rfl (by rw [hs', hspec]; exact hrt)
              (by rw [hs', hspec]; rfl)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            rw [htsc]; exact hvalid _ hts
          match j, hj with
          | 0, _ => exact hstep "meta/core" draft202012CoreUri draft202012CoreResource d2020CoreCore stdMeta_get?_core (by decide) (by decide) (by decide) rfl rfl d2020Core_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 1, _ => exact hstep "meta/applicator" draft202012ApplicatorUri draft202012ApplicatorResource d2020ApplicatorCore stdMeta_get?_applicator (by decide) (by decide) (by decide) rfl rfl d2020Applicator_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 2, _ => exact hstep "meta/unevaluated" draft202012UnevaluatedUri draft202012UnevaluatedResource d2020UnevaluatedCore stdMeta_get?_unevaluated (by decide) (by decide) (by decide) rfl rfl d2020Unevaluated_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 3, _ => exact hstep "meta/validation" draft202012ValidationUri draft202012ValidationResource d2020ValidationCore stdMeta_get?_validation (by decide) (by decide) (by decide) rfl rfl d2020Validation_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 4, _ => exact hstep "meta/meta-data" draft202012MetaDataUri draft202012MetaDataResource d2020MetaDataCore stdMeta_get?_metaData (by decide) (by decide) (by decide) rfl rfl d2020MetaData_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 5, _ => exact hstep "meta/format-annotation" draft202012FormatAnnotUri draft202012FormatAnnotationResource d2020FormatAnnotCore stdMeta_get?_formatAnnot (by decide) (by decide) (by decide) rfl rfl d2020FormatAnnot_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | 6, _ => exact hstep "meta/content" draft202012ContentUri draft202012ContentResource d2020ContentCore stdMeta_get?_content (by decide) (by decide) (by decide) rfl rfl d2020Content_toCore_eq (fun c' hc' => hvocabBool _ _ b c' hc' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          | j + 7, hj => simp only [List.length_cons, List.length_nil] at hj; omega
      | obj o =>
        rw [Draft202012MetaCompliant.eq_def] at hcomp
        rcases hcomp with ⟨hunkNoLeg, hcDefs, hcAllOf, hcAnyOf, hcOneOf, hcNot, hcIf, hcThen, hcElse,
          hcDep, hcPre, hcItems, hcCont, hcProps, hcPatProps, hcAddProps, hcPropNames, hcUnevI, hcUnevP, hcCS⟩
        rw [Draft202012.Schema.toValue_obj_unfold]
        let fields := Draft202012.Schema.toValueFields o
        let fs := emitOptFields fields ++ o.unknown.entries
        have hdist : allDistinct (fields.map Prod.fst) = true := d2020_toValueFields_distinct o
        have hlk : ∀ (key : String) (ov : Option Value),
            (key, ov) ∈ fields → Draft202012.knownKeywords.contains key = true →
            Value.lookupField fs key = ov := fun key ov hm hk =>
          lookupField_emitOptFields_mem fields hdist hm (UnknownFields.lookupField_entries_none o.unknown hk)
        have hlkLeg : ∀ key ∈ draft202012LegacyKeywords, Value.lookupField fs key = none := by
          intro key hkey
          have hnotFields : (fields.map Prod.fst).any (· == key) = false := by
            simp only [draft202012LegacyKeywords, List.mem_cons, List.not_mem_nil, or_false] at hkey
            rcases hkey with rfl | rfl | rfl | rfl <;>
            · change (["$id", "$schema", "$anchor", "$dynamicAnchor", "$ref", "$dynamicRef",
                "$defs", "$vocabulary", "$comment", "allOf", "anyOf", "oneOf", "not", "if", "then", "else",
                "dependentSchemas", "prefixItems", "items", "contains", "maxContains", "minContains",
                "properties", "patternProperties", "additionalProperties", "propertyNames",
                "unevaluatedItems", "unevaluatedProperties", "type", "enum", "const",
                "multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum",
                "maxLength", "minLength", "pattern", "maxItems", "minItems", "uniqueItems",
                "maxProperties", "minProperties", "required", "dependentRequired", "format",
                "contentEncoding", "contentMediaType", "contentSchema",
                "title", "description", "default", "deprecated", "readOnly", "writeOnly", "examples"].any (· == _)) = false
              decide
          have hnotUnk : Value.lookupField o.unknown.entries key = none :=
            lookupField_none_of_forall_ne (fun p hp heq => hunkNoLeg p hp (heq ▸ hkey))
          exact lookupField_emitOptFields_none fields hnotFields hnotUnk
        have ihSub : ∀ (sub : Draft202012.Schema), sizeOf sub < sizeOf (Draft202012.Schema.obj o) →
            Draft202012MetaCompliant sub →
            ∀ ctx' : EvalCtx, ctx'.spec = Specification.draft202012 →
              ctx'.dynamicScope.currentBaseUri = draft202012MetaUri →
              ctx'.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
              Validates Registry.standardMetaschemas ctx' d2020SchemaCore sub.toValue :=
          fun sub hlt hc => ih sub (by omega) hc
        refine validates_d2020_meta_obj (by simp [hspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
        · rw [evalValidationB_iff]; intro _
          exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
        · -- The 7 vocab meta-schema branches in `allOf`
          intro subs hsubs j hj
          have hsubseq : subs = [
            .obj { ref := some "meta/core" }, .obj { ref := some "meta/applicator" },
            .obj { ref := some "meta/unevaluated" }, .obj { ref := some "meta/validation" },
            .obj { ref := some "meta/meta-data" }, .obj { ref := some "meta/format-annotation" },
            .obj { ref := some "meta/content" }] := by
            injection hsubs with h'; exact h'.symm
          subst hsubseq
          have hstep : ∀ (rStr tUri : String) (tRes : Resource) (tCore : Schema),
              Registry.standardMetaschemas.resources.get? tUri = some tRes →
              (rStr == "#") = false → Registry.parseSimpleDefRef rStr = none →
              Uri.splitFragment (Uri.resolve draft202012MetaUri rStr) = (tUri, none) →
              tRes.baseUri = tUri → tRes.spec = Specification.draft202012 → tRes.schema = tCore →
              (∀ c' : EvalCtx, c'.spec = Specification.draft202012 →
                c'.dynamicScope.currentBaseUri = tUri →
                c'.dynamicScope.frames.head? = some ⟨draft202012MetaUri, Specification.draft202012⟩ →
                Validates Registry.standardMetaschemas c' tCore (.obj fs)) →
              Validates Registry.standardMetaschemas
                (ctx.enterSubschema Registry.standardMetaschemas ["allOf", toString j] (.obj { ref := some rStr }))
                (.obj { ref := some rStr }) (.obj fs) := by
            intro rStr tUri tRes tCore hget hnh hnd hsp hbu htsp htsch hvalid
            have ⟨hs', hd'⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
              ["allOf", toString j] (.obj { ref := some rStr }) rfl
            rcases resolveRef_d2020_cross_root rStr tUri
                (scope := (ctx.enterSubschema Registry.standardMetaschemas ["allOf", toString j] (.obj { ref := some rStr })).dynamicScope)
                (by rw [hd']; exact hcur) hget hnh hnd hsp hbu htsp htsch with
              ⟨t, hrt, htsc, hts, htcb, htdsc⟩
            refine validates_ref_obj (by rw [hs', hspec]; rfl) rfl (by rw [hs', hspec]; exact hrt)
              (by rw [hs', hspec]; rfl)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            rw [htsc]
            exact hvalid _ hts htcb (by
              change t.dynamicScope.frames.head? = _
              rw [htdsc]
              exact dynamicScope_head?_push (by rw [hd']; exact hhead) _ _)
          match j, hj with
          | 0, _ =>
            -- meta/core
            refine hstep "meta/core" draft202012CoreUri draft202012CoreResource d2020CoreCore
              stdMeta_get?_core (by decide) (by decide) (by decide) rfl rfl d2020Core_toCore_eq ?_
            intro c' hsp' hcur' hhd'
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020Ref, d2020DynMeta, d2020Type, Option.map, List.map,
                Option.getD, TypeConstraint.toList, List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · -- "$id"
                rw [hlk "$id" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hid : o.id with
                | none => rw [hid] at hval; cases hval
                | some x =>
                  rw [hid] at hval; injection hval with hv; subst hv
                  have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) c'
                    ["properties", "$id"]
                    (.obj { ref := some "#/$defs/uriReferenceString",
                            comment := some "Non-empty fragments not allowed.",
                            pattern := some draft202012IdRegex.source }) rfl
                  rcases resolveRef_d2020_core_uriRefString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hsp']) rfl
                    (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hsp']; exact hrt) ?_
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  · rw [evalValidationB_iff]; intro _
                    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                      fun _ hs => by
                        injection hs with h'; subst h'
                        rw [draft202012IdRegex_source]
                        exact regex_test_draft202012Id x.valid,
                      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                  · rw [htsch]
                    exact validates_simple_type_obj (t := .string) trivial
              · -- "$schema"
                rw [hlk "$schema" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hsu : o.schemaUri with
                | none => rw [hsu] at hval; cases hval
                | some x =>
                  rw [hsu] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_core_uriString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
              · -- "$ref"
                rw [hlk "$ref" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hr : o.ref with
                | none => rw [hr] at hval; cases hval
                | some x =>
                  rw [hr] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_core_uriRefString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
              · -- "$anchor"
                rw [hlk "$anchor" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases ha : o.anchor with
                | none => rw [ha] at hval; cases hval
                | some x =>
                  rw [ha] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_core_anchorString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]
                  refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rw [evalValidationB_iff]; intro _
                  exact ⟨⟨.string, List.mem_cons_self, trivial⟩, trivial, trivial, trivial,
                    trivial, trivial, trivial, trivial, trivial, trivial,
                    fun _ hs => by injection hs with h'; subst h'; exact regex_test_draft202012Anchor x.valid,
                    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · -- "$dynamicRef"
                rw [hlk "$dynamicRef" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hdr : o.dynamicRef with
                | none => rw [hdr] at hval; cases hval
                | some x =>
                  rw [hdr] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_core_uriRefString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
              · -- "$dynamicAnchor"
                rw [hlk "$dynamicAnchor" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hda : o.dynamicAnchor with
                | none => rw [hda] at hval; cases hval
                | some x =>
                  rw [hda] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_core_anchorString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]
                  refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rw [evalValidationB_iff]; intro _
                  exact ⟨⟨.string, List.mem_cons_self, trivial⟩, trivial, trivial, trivial,
                    trivial, trivial, trivial, trivial, trivial, trivial,
                    fun _ hs => by injection hs with h'; subst h'; exact regex_test_draft202012Anchor x.valid,
                    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · -- "$vocabulary"
                rw [hlk "$vocabulary" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hvoc : o.vocabulary with
                | none => rw [hvoc] at hval; cases hval
                | some vs =>
                  rw [hvoc] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun c2 hs2 hd2 => ?_
                  refine validates_obj_addProps_obj (by simp [hs2, hsp']) ?_
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
                  · rw [evalValidationB_iff]; intro _
                    exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                  · intro q hq
                    rcases List.mem_map.mp hq with ⟨⟨u, b⟩, _, hqeq⟩
                    rw [← hqeq]; exact validates_simple_type_obj (t := .boolean) trivial
                  · intro pnS hpnS q _
                    injection hpnS with hpneq; subst hpneq
                    have ⟨hs3, hd3⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas)
                      c2 ["propertyNames"] (.obj { ref := some "#/$defs/uriString" }) rfl
                    rcases resolveRef_d2020_core_uriString hcur' with ⟨t, hrt, htsch, _, _, _⟩
                    refine validates_ref_obj (by simp [hs3, hs2, hsp']) rfl
                      (by simp only [hs3, hd3, hs2, hd2, hsp']; exact hrt)
                      (by rw [hs3, hs2, hsp']; rfl)
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                    rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
              · -- "$comment"
                rw [hlk "$comment" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hc : o.comment with
                | none => rw [hc] at hval; cases hval
                | some str =>
                  rw [hc] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .string) trivial
              · -- "$defs"
                rw [hlk "$defs" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hd : o.defs with
                | none => rw [hd] at hval; cases hval
                | some ps =>
                  rw [hd] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_d2020_schemaMap draft202012CoreUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd'])
                    (by simp) (fun _ h => by cases h) ?_
                  intro q hq
                  rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩
                  rw [← hqeq]
                  exact ⟨r.2, rfl, ihSub r.2 (Draft202012.Schema.sz_defs hd hr) (hcDefs ps hd r hr)⟩
          | 1, _ =>
            -- meta/applicator
            refine hstep "meta/applicator" draft202012ApplicatorUri draft202012ApplicatorResource d2020ApplicatorCore
              stdMeta_get?_applicator (by decide) (by decide) (by decide) rfl rfl d2020Applicator_toCore_eq ?_
            intro c' hsp' hcur' hhd'
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020Ref, d2020DynMeta, Option.map, List.map, Option.getD,
                TypeConstraint.toList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · -- "prefixItems"
                rw [hlk "prefixItems" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hpf : o.prefixItems with
                | none => rw [hpf] at hval; cases hval
                | some nel =>
                  rw [hpf] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_schemaArray (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd'])
                    (fun sub hsub => ihSub sub (Draft202012.Schema.sz_prefix hpf hsub) (hcPre nel hpf sub hsub))
              · -- "items"
                rw [hlk "items" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hit : o.items with
                | none => rw [hit] at hval; cases hval
                | some sub =>
                  rw [hit] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_items hit) (hcItems sub hit))
              · -- "contains"
                rw [hlk "contains" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hco : o.contains with
                | none => rw [hco] at hval; cases hval
                | some sub =>
                  rw [hco] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_contains hco) (hcCont sub hco))
              · -- "additionalProperties"
                rw [hlk "additionalProperties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hap : o.additionalProperties with
                | none => rw [hap] at hval; cases hval
                | some sub =>
                  rw [hap] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_addProps hap) (hcAddProps sub hap))
              · -- "properties"
                rw [hlk "properties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hpr : o.properties with
                | none => rw [hpr] at hval; cases hval
                | some ps =>
                  rw [hpr] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_d2020_schemaMap draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp) (fun _ h => by cases h) ?_
                  intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
                  exact ⟨r.2, rfl, ihSub r.2 (Draft202012.Schema.sz_props hpr hr) (hcProps ps hpr r hr)⟩
              · -- "patternProperties"
                rw [hlk "patternProperties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hpp : o.patternProperties with
                | none => rw [hpp] at hval; cases hval
                | some ps =>
                  rw [hpp] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_d2020_schemaMap draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (fun _ h => by injection h with h'; exact h'.symm) ?_
                  intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
                  exact ⟨r.2, rfl, ihSub r.2 (Draft202012.Schema.sz_patProps hpp hr) (hcPatProps ps hpp r hr)⟩
              · -- "dependentSchemas"
                rw [hlk "dependentSchemas" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hds : o.dependentSchemas with
                | none => rw [hds] at hval; cases hval
                | some ps =>
                  rw [hds] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_d2020_schemaMap draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp) (fun _ h => by cases h) ?_
                  intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
                  exact ⟨r.2, rfl, ihSub r.2 (Draft202012.Schema.sz_dep hds hr) (hcDep ps hds r hr)⟩
              · -- "propertyNames"
                rw [hlk "propertyNames" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hpn : o.propertyNames with
                | none => rw [hpn] at hval; cases hval
                | some sub =>
                  rw [hpn] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_propNames hpn) (hcPropNames sub hpn))
              · -- "if"
                rw [hlk "if" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hif : o.«if» with
                | none => rw [hif] at hval; cases hval
                | some sub =>
                  rw [hif] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_if hif) (hcIf sub hif))
              · -- "then"
                rw [hlk "then" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hth : o.«then» with
                | none => rw [hth] at hval; cases hval
                | some sub =>
                  rw [hth] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_then hth) (hcThen sub hth))
              · -- "else"
                rw [hlk "else" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hel : o.«else» with
                | none => rw [hel] at hval; cases hval
                | some sub =>
                  rw [hel] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_else hel) (hcElse sub hel))
              · -- "allOf"
                rw [hlk "allOf" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hao : o.allOf with
                | none => rw [hao] at hval; cases hval
                | some nel =>
                  rw [hao] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_schemaArray (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd'])
                    (fun sub hsub => ihSub sub (Draft202012.Schema.sz_allOf hao hsub) (hcAllOf nel hao sub hsub))
              · -- "anyOf"
                rw [hlk "anyOf" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases han : o.anyOf with
                | none => rw [han] at hval; cases hval
                | some nel =>
                  rw [han] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_schemaArray (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd'])
                    (fun sub hsub => ihSub sub (Draft202012.Schema.sz_anyOf han hsub) (hcAnyOf nel han sub hsub))
              · -- "oneOf"
                rw [hlk "oneOf" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hoo : o.oneOf with
                | none => rw [hoo] at hval; cases hval
                | some nel =>
                  rw [hoo] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_schemaArray (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd'])
                    (fun sub hsub => ihSub sub (Draft202012.Schema.sz_oneOf hoo hsub) (hcOneOf nel hoo sub hsub))
              · -- "not"
                rw [hlk "not" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hnt : o.«not» with
                | none => rw [hnt] at hval; cases hval
                | some sub =>
                  rw [hnt] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ApplicatorUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_not hnt) (hcNot sub hnt))
          | 2, _ =>
            -- meta/unevaluated
            refine hstep "meta/unevaluated" draft202012UnevaluatedUri draft202012UnevaluatedResource d2020UnevaluatedCore
              stdMeta_get?_unevaluated (by decide) (by decide) (by decide) rfl rfl d2020Unevaluated_toCore_eq ?_
            intro c' hsp' hcur' hhd'
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020DynMeta, Option.map, List.map, Option.getD,
                List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hlk "unevaluatedItems" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hui : o.unevaluatedItems with
                | none => rw [hui] at hval; cases hval
                | some sub =>
                  rw [hui] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012UnevaluatedUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_unevItems hui) (hcUnevI sub hui))
              · rw [hlk "unevaluatedProperties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hup : o.unevaluatedProperties with
                | none => rw [hup] at hval; cases hval
                | some sub =>
                  rw [hup] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012UnevaluatedUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_unevProps hup) (hcUnevP sub hup))
          | 3, _ =>
            -- meta/validation
            refine hstep "meta/validation" draft202012ValidationUri draft202012ValidationResource d2020ValidationCore
              stdMeta_get?_validation (by decide) (by decide) (by decide) rfl rfl d2020Validation_toCore_eq ?_
            intro c' hsp' hcur' _
            have hnnRef : ∀ (kw : String) (n : Nat) (def? : Option Value),
                Validates Registry.standardMetaschemas
                  ((c'.enterSubschema Registry.standardMetaschemas ["properties", kw]
                    (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? })).withInstanceLoc
                    (c'.instanceLocation.push kw))
                  (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? })
                  (.num (Decimal.ofInt (Int.ofNat n))) := by
              intro kw n def?
              have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) c' ["properties", kw]
                (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? }) rfl
              rcases resolveRef_d2020_val_nonNegInt hcur' with ⟨t, hrt, htsch, htspec, _, _⟩
              exact validates_nonNegInt_ref (Or.inl (by simp [EvalCtx.withInstanceLoc, hs2, hsp'])) rfl
                (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hsp']; exact hrt) htsch
                (by simp [EvalCtx.withInstanceLoc, hs2, hsp', htspec])
                (by simp only [EvalCtx.withInstanceLoc, hs2, hsp']; rfl)
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hnnDef0Ref : ∀ (kw : String) (n : Nat),
                Validates Registry.standardMetaschemas
                  ((c'.enterSubschema Registry.standardMetaschemas ["properties", kw]
                    (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" })).withInstanceLoc
                    (c'.instanceLocation.push kw))
                  (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" })
                  (.num (Decimal.ofInt (Int.ofNat n))) := by
              intro kw n
              have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) c' ["properties", kw]
                (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" }) rfl
              rcases resolveRef_d2020_val_nonNegIntDef0 hcur' with ⟨t, hrt, htsch, htspec, htcur, _⟩
              refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hsp']) rfl
                (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hsp']; exact hrt)
                (by simp only [EvalCtx.withInstanceLoc, hs2, hsp']; rfl)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
              rw [htsch]
              rcases resolveRef_d2020_val_nonNegInt htcur with ⟨t2, hrt2, htsch2, htspec2, _, _⟩
              exact validates_nonNegInt_ref (Or.inl (by simp [EvalCtx.fromResolved, htspec])) rfl
                (by simp only [EvalCtx.fromResolved, htspec]; exact hrt2) htsch2
                (by simp [EvalCtx.fromResolved, htspec, htspec2])
                (by rw [EvalCtx.fromResolved]; dsimp only; rw [htspec]; rfl)
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020Ref, d2020Type, Option.map, List.map, Option.getD,
                TypeConstraint.toList, NonEmptyList.toList, List.mem_cons, List.not_mem_nil,
                or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · -- "type"
                rw [hlk "type" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hty : o.«type» with
                | none => rw [hty] at hval; cases hval
                | some tc =>
                  rw [hty] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_type_constraint tc (Or.inl (by rw [hs2, hsp'])) ?_
                  intro sc hsc
                  rcases resolveRef_d2020_val_simpleTypes hcur' with ⟨t, hrt, htsch, htspec, _, _⟩
                  exact ⟨t, by simp only [hsc, hs2, hd2, hsp']; exact hrt, htsch,
                    by simp [hs2, hsp', htspec]⟩
              · -- "const"
                exact validates_bool_true' _ _ _
              · -- "enum"
                rw [hlk "enum" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hen : o.«enum» with
                | none => rw [hen] at hval; cases hval
                | some xs =>
                  rw [hen] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 _ => ?_
                  exact validates_arr_items_true (by simp [hs2, hsp'])
              · -- "multipleOf"
                rw [hlk "multipleOf" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hm : o.multipleOf with
                | none => rw [hm] at hval; cases hval
                | some pd =>
                  rw [hm] at hval; injection hval with hv; subst hv
                  refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rw [evalValidationB_iff]; intro _
                  exact ⟨⟨.number, List.mem_cons_self, trivial⟩, trivial, trivial, trivial,
                    trivial, trivial, trivial,
                    fun _ h => by injection h with h'; subst h'; exact posDecimal_gt_zero pd,
                    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · -- "maximum"
                rw [hlk "maximum" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.maximum with | none => rw [hx] at hval; cases hval | some d =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .number) trivial
              · -- "exclusiveMaximum"
                rw [hlk "exclusiveMaximum" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.exclusiveMaximum with | none => rw [hx] at hval; cases hval | some d =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .number) trivial
              · -- "minimum"
                rw [hlk "minimum" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.minimum with | none => rw [hx] at hval; cases hval | some d =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .number) trivial
              · -- "exclusiveMinimum"
                rw [hlk "exclusiveMinimum" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.exclusiveMinimum with | none => rw [hx] at hval; cases hval | some d =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .number) trivial
              · -- "maxLength"
                rw [hlk "maxLength" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.maxLength with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxLength" n none
              · -- "minLength"
                rw [hlk "minLength" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.minLength with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minLength" n
              · -- "pattern"
                rw [hlk "pattern" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.pattern with | none => rw [hx] at hval; cases hval | some rp =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .string) trivial
              · -- "maxItems"
                rw [hlk "maxItems" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.maxItems with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxItems" n none
              · -- "minItems"
                rw [hlk "minItems" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.minItems with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minItems" n
              · -- "uniqueItems"
                rw [hlk "uniqueItems" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.uniqueItems with | none => rw [hx] at hval; cases hval | some b =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  exact validates_simple_type_obj (t := .boolean) trivial
              · -- "maxContains"
                rw [hlk "maxContains" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.maxContains with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxContains" n none
              · -- "minContains"
                rw [hlk "minContains" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.minContains with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "minContains" n (some (.num (Decimal.ofInt 1)))
              · -- "maxProperties"
                rw [hlk "maxProperties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.maxProperties with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxProperties" n none
              · -- "minProperties"
                rw [hlk "minProperties" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.minProperties with | none => rw [hx] at hval; cases hval | some n =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minProperties" n
              · -- "required"
                rw [hlk "required" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.required with | none => rw [hx] at hval; cases hval | some u =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  rcases resolveRef_d2020_val_stringArray hcur' with ⟨t, hrt, htsch, htspec, _, _⟩
                  refine validates_ref_obj (by simp [hs2, hsp']) rfl
                    (by simp only [hs2, hd2, hsp']; exact hrt)
                    (by rw [hs2, hsp']; rfl)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  rw [htsch]; exact validates_stringArray_core u (by simp [EvalCtx.fromResolved, htspec])
              · -- "dependentRequired"
                rw [hlk "dependentRequired" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.dependentRequired with | none => rw [hx] at hval; cases hval | some ds =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  refine validates_obj_addProps_obj (by simp [hs2, hsp']) ?_
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (fun _ h => by cases h)
                  · rw [evalValidationB_iff]; intro _
                    exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                  · intro q hq
                    rcases List.mem_map.mp hq with ⟨⟨k, u⟩, _, hqeq⟩; rw [← hqeq]
                    refine validates_enterSubschema_noId rfl fun _ hs3 hd3 => ?_
                    rcases resolveRef_d2020_val_stringArray hcur' with ⟨t, hrt, htsch, htspec, _, _⟩
                    refine validates_ref_obj (by simp [hs3, hs2, hsp']) rfl
                      (by simp only [hs3, hd3, hs2, hd2, hsp']; exact hrt)
                      (by rw [hs3, hs2, hsp']; rfl)
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                    rw [htsch]; exact validates_stringArray_core u (by simp [EvalCtx.fromResolved, htspec])
          | 4, _ =>
            -- meta/meta-data
            refine hstep "meta/meta-data" draft202012MetaDataUri draft202012MetaDataResource d2020MetaDataCore
              stdMeta_get?_metaData (by decide) (by decide) (by decide) rfl rfl d2020MetaData_toCore_eq ?_
            intro c' hsp' _ _
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020Type, Option.map, List.map, Option.getD,
                TypeConstraint.toList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hlk "title" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.title with | none => rw [hx] at hval; cases hval | some s =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
              · rw [hlk "description" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.description with | none => rw [hx] at hval; cases hval | some s =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
              · exact validates_bool_true' _ _ _
              · rw [hlk "deprecated" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.deprecated with | none => rw [hx] at hval; cases hval | some b =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
              · rw [hlk "readOnly" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.readOnly with | none => rw [hx] at hval; cases hval | some b =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
              · rw [hlk "writeOnly" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.writeOnly with | none => rw [hx] at hval; cases hval | some b =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
              · rw [hlk "examples" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.examples with | none => rw [hx] at hval; cases hval | some xs =>
                  rw [hx] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 _ => ?_
                  exact validates_arr_items_true (by simp [hs2, hsp'])
          | 5, _ =>
            -- meta/format-annotation
            refine hstep "meta/format-annotation" draft202012FormatAnnotUri draft202012FormatAnnotationResource d2020FormatAnnotCore
              stdMeta_get?_formatAnnot (by decide) (by decide) (by decide) rfl rfl d2020FormatAnnot_toCore_eq ?_
            intro c' hsp' _ _
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020Type, Option.map, List.map, Option.getD,
                TypeConstraint.toList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩
              rw [hlk "format" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
              cases hx : o.format with | none => rw [hx] at hval; cases hval | some s =>
                rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          | 6, _ =>
            -- meta/content
            refine hstep "meta/content" draft202012ContentUri draft202012ContentResource d2020ContentCore
              stdMeta_get?_content (by decide) (by decide) (by decide) rfl rfl d2020Content_toCore_eq ?_
            intro c' hsp' hcur' hhd'
            refine validates_d2020_meta_obj (by simp [hsp']) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ h => by cases h) ?_
            · rw [evalValidationB_iff]; intro _
              exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · intro fs' hfs' p hp val hval
              rcases p with ⟨pk, psub⟩
              dsimp only at hval ⊢
              injection hfs' with hfe; subst hfe
              simp only [d2020ToCoreFuel, d2020DynMeta, d2020Type, Option.map, List.map, Option.getD,
                TypeConstraint.toList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hlk "contentEncoding" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.contentEncoding with | none => rw [hx] at hval; cases hval | some s =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
              · rw [hlk "contentMediaType" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hx : o.contentMediaType with | none => rw [hx] at hval; cases hval | some s =>
                  rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
              · rw [hlk "contentSchema" _ (by simp [fields, Draft202012.Schema.toValueFields]; rfl) rfl] at hval
                cases hcs : o.contentSchema with | none => rw [hcs] at hval; cases hval | some sub =>
                  rw [hcs] at hval; injection hval with hv; subst hv
                  refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
                  exact validates_d2020_dynMeta_sub draft202012ContentUri
                    (by rw [hs2, hsp']) (by rw [hd2, hcur']) (by rw [hd2, hhd']) (by simp)
                    (ihSub sub (Draft202012.Schema.sz_contentSchema hcs) (hcCS sub hcs))
          | j + 7, hj => simp only [List.length_cons, List.length_nil] at hj; omega
        · -- The 4 legacy properties on the root Draft 2020-12 meta-schema are all absent!
          intro fs' hfs' p hp val hval
          rcases p with ⟨pk, psub⟩
          dsimp only at hval ⊢
          injection hfs' with hfe; subst hfe
          simp only [d2020ToCoreFuel, d2020Ref, d2020DynMeta, Option.map, List.map, Option.getD,
            TypeConstraint.toList, NonEmptyList.toList, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hlkLeg "definitions" (by simp [draft202012LegacyKeywords])] at hval; cases hval
          · rw [hlkLeg "dependencies" (by simp [draft202012LegacyKeywords])] at hval; cases hval
          · rw [hlkLeg "$recursiveAnchor" (by simp [draft202012LegacyKeywords])] at hval; cases hval
          · rw [hlkLeg "$recursiveRef" (by simp [draft202012LegacyKeywords])] at hval; cases hval
  intro s hcomp
  exact hstrong (sizeOf s) s (Nat.le_refl _) hcomp

/--
**Theorem 4C-1 — Draft 2020-12 Typed-AST Meta-Schema Adequacy**:
Every well-typed `Draft202012.Schema` whose `unknown` fields do not collide with the 4 deprecated
Draft-07/2019-09 legacy keywords is valid under the official Draft 2020-12 meta-schema in
`Registry.standardMetaschemas`.
-/
theorem draft202012_typed_ast_adequate (s : Draft202012.Schema) (h : Draft202012MetaCompliant s) :
    Validates Registry.standardMetaschemas draft202012MetaCtx draft202012SchemaTyped.toCore s.toValue := by
  rw [d2020Schema_toCore_eq]
  exact draft202012_typed_ast_adequate_ctx s h draft202012MetaCtx rfl rfl rfl

/--
**Theorem 4D-1 — Official Draft 2020-12 Meta-Schema Self-Validation**:
The official JSON Schema Draft 2020-12 meta-schema validates **itself** under
`Registry.standardMetaschemas`!
-/
theorem draft202012_metaschema_self_validates :
    Validates Registry.standardMetaschemas draft202012MetaCtx
      draft202012SchemaTyped.toCore draft202012SchemaTyped.toValue :=
  draft202012_typed_ast_adequate draft202012SchemaTyped (checkD2020Compliant_sound 6 _ (by decide))

/--
**Theorem 4D-2 — All 8 Bundled Draft 2020-12 Vocabulary Meta-Schemas Validate**:
Every official Draft 2020-12 vocabulary meta-schema (`core`, `applicator`, `unevaluated`,
`validation`, `meta-data`, `format-annotation`, `format-assertion`, `content`) validates against
the official Draft 2020-12 meta-schema under `Registry.standardMetaschemas`.
-/
theorem draft202012_all_vocab_metaschemas_validate :
    ∀ s ∈ [draft202012CoreTyped, draft202012ApplicatorTyped, draft202012UnevaluatedTyped,
           draft202012ValidationTyped, draft202012MetaDataTyped, draft202012FormatAnnotationTyped,
           draft202012FormatAssertionTyped, draft202012ContentTyped],
      Validates Registry.standardMetaschemas draft202012MetaCtx draft202012SchemaTyped.toCore s.toValue := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))
  · exact draft202012_typed_ast_adequate _ (checkD2020Compliant_sound 6 _ (by decide))

/-! ### Section 4: JSON Schema v1 Typed-AST Meta-Schema Adequacy & Self-Validation -/

/-- Compliance predicate for `V1.Schema`:
1. Every `$dynamicRef` uses plain-name v1 anchor syntax (`V1DynamicRef.anchor _`, per the v1
   meta-schema `"$dynamicRef": { "$ref": "#/$defs/anchorString" }`), AND
2. Every unknown extension keyword key starts with `"x-"` (matching `"patternProperties": { "^x-": true }`,
   `"propertyNames"`, and `"unevaluatedProperties": false`). -/
def V1MetaCompliant : V1.Schema → Prop
  | .bool _ => True
  | .obj o =>
    (∀ dr, o.dynamicRef = some dr → ∃ a, dr = .anchor a) ∧
    (∀ p ∈ o.unknown.entries, p.1.startsWith "x-" = true) ∧
    (∀ ps (h : o.defs = some ps), ∀ p (hm : p ∈ ps), have := V1.Schema.sz_defs h hm; V1MetaCompliant p.2) ∧
    (∀ nel (h : o.allOf = some nel), ∀ s (hm : s ∈ nel.toList), have := V1.Schema.sz_allOf h hm; V1MetaCompliant s) ∧
    (∀ nel (h : o.anyOf = some nel), ∀ s (hm : s ∈ nel.toList), have := V1.Schema.sz_anyOf h hm; V1MetaCompliant s) ∧
    (∀ nel (h : o.oneOf = some nel), ∀ s (hm : s ∈ nel.toList), have := V1.Schema.sz_oneOf h hm; V1MetaCompliant s) ∧
    (∀ s (h : o.«not» = some s), have := V1.Schema.sz_not h; V1MetaCompliant s) ∧
    (∀ s (h : o.«if» = some s), have := V1.Schema.sz_if h; V1MetaCompliant s) ∧
    (∀ s (h : o.«then» = some s), have := V1.Schema.sz_then h; V1MetaCompliant s) ∧
    (∀ s (h : o.«else» = some s), have := V1.Schema.sz_else h; V1MetaCompliant s) ∧
    (∀ ps (h : o.dependentSchemas = some ps), ∀ p (hm : p ∈ ps), have := V1.Schema.sz_dep h hm; V1MetaCompliant p.2) ∧
    (∀ nel (h : o.prefixItems = some nel), ∀ s (hm : s ∈ nel.toList), have := V1.Schema.sz_prefix h hm; V1MetaCompliant s) ∧
    (∀ s (h : o.items = some s), have := V1.Schema.sz_items h; V1MetaCompliant s) ∧
    (∀ s (h : o.contains = some s), have := V1.Schema.sz_contains h; V1MetaCompliant s) ∧
    (∀ ps (h : o.properties = some ps), ∀ p (hm : p ∈ ps), have := V1.Schema.sz_props h hm; V1MetaCompliant p.2) ∧
    (∀ ps (h : o.patternProperties = some ps), ∀ p (hm : p ∈ ps), have := V1.Schema.sz_patProps h hm; V1MetaCompliant p.2) ∧
    (∀ s (h : o.additionalProperties = some s), have := V1.Schema.sz_addProps h; V1MetaCompliant s) ∧
    (∀ s (h : o.propertyNames = some s), have := V1.Schema.sz_propNames h; V1MetaCompliant s) ∧
    (∀ s (h : o.unevaluatedItems = some s), have := V1.Schema.sz_unevItems h; V1MetaCompliant s) ∧
    (∀ s (h : o.unevaluatedProperties = some s), have := V1.Schema.sz_unevProps h; V1MetaCompliant s) ∧
    (∀ s (h : o.contentSchema = some s), have := V1.Schema.sz_contentSchema h; V1MetaCompliant s)
termination_by s => sizeOf s
decreasing_by all_goals exact this

def isPlainV1DynRef : V1DynamicRef → Bool
  | .anchor _ => true
  | .fragmentAnchor _ => false

/-- Decidable fuel-indexed checker for `V1MetaCompliant`. -/
def checkV1Compliant : Nat → V1.Schema → Bool
  | 0, _ => false
  | _ + 1, .bool _ => true
  | n + 1, .obj o =>
    optBool o.dynamicRef isPlainV1DynRef &&
    o.unknown.entries.all (fun p => match p.1.toList with | 'x' :: '-' :: _ => true | _ => false) &&
    optBool o.defs (fun ps => ps.all fun p => checkV1Compliant n p.2) &&
    optBool o.allOf (fun nel => nel.toList.all (checkV1Compliant n)) &&
    optBool o.anyOf (fun nel => nel.toList.all (checkV1Compliant n)) &&
    optBool o.oneOf (fun nel => nel.toList.all (checkV1Compliant n)) &&
    optBool o.«not» (checkV1Compliant n) &&
    optBool o.«if» (checkV1Compliant n) &&
    optBool o.«then» (checkV1Compliant n) &&
    optBool o.«else» (checkV1Compliant n) &&
    optBool o.dependentSchemas (fun ps => ps.all fun p => checkV1Compliant n p.2) &&
    optBool o.prefixItems (fun nel => nel.toList.all (checkV1Compliant n)) &&
    optBool o.items (checkV1Compliant n) &&
    optBool o.contains (checkV1Compliant n) &&
    optBool o.properties (fun ps => ps.all fun p => checkV1Compliant n p.2) &&
    optBool o.patternProperties (fun ps => ps.all fun p => checkV1Compliant n p.2) &&
    optBool o.additionalProperties (checkV1Compliant n) &&
    optBool o.propertyNames (checkV1Compliant n) &&
    optBool o.unevaluatedItems (checkV1Compliant n) &&
    optBool o.unevaluatedProperties (checkV1Compliant n) &&
    optBool o.contentSchema (checkV1Compliant n)

theorem checkV1Compliant_sound : ∀ (n : Nat) (s : V1.Schema),
    checkV1Compliant n s = true → V1MetaCompliant s := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ k ih =>
    intro s h
    cases s with
    | bool _ => rw [V1MetaCompliant.eq_def]; trivial
    | obj o =>
      rw [V1MetaCompliant.eq_def]
      unfold checkV1Compliant at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro dr hdr; rw [hdr] at h0; cases dr with | anchor a => exact ⟨a, rfl⟩ | fragmentAnchor _ => cases h0
      · intro p hp
        have ha := List.all_eq_true.mp h1 p hp
        rw [String.startsWith_string_iff]
        cases hcs : p.1.toList with
        | nil => rw [hcs] at ha; cases ha
        | cons c1 rest1 =>
          rw [hcs] at ha
          cases rest1 with
          | nil => simp at ha
          | cons c2 rest2 =>
            by_cases hc1 : c1 = 'x' <;> by_cases hc2 : c2 = '-'
            · subst hc1; subst hc2; exact ⟨rest2, rfl⟩
            · simp [hc1, hc2] at ha
            · simp [hc1] at ha
            · simp [hc1] at ha
      · intro ps hps p hp; rw [hps] at h2; exact ih p.2 (List.all_eq_true.mp h2 p hp)
      · intro nel hnel x hx; rw [hnel] at h3; exact ih x (List.all_eq_true.mp h3 x hx)
      · intro nel hnel x hx; rw [hnel] at h4; exact ih x (List.all_eq_true.mp h4 x hx)
      · intro nel hnel x hx; rw [hnel] at h5; exact ih x (List.all_eq_true.mp h5 x hx)
      · intro x hx; rw [hx] at h6; exact ih x h6
      · intro x hx; rw [hx] at h7; exact ih x h7
      · intro x hx; rw [hx] at h8; exact ih x h8
      · intro x hx; rw [hx] at h9; exact ih x h9
      · intro ps hps p hp; rw [hps] at h10; exact ih p.2 (List.all_eq_true.mp h10 p hp)
      · intro nel hnel x hx; rw [hnel] at h11; exact ih x (List.all_eq_true.mp h11 x hx)
      · intro x hx; rw [hx] at h12; exact ih x h12
      · intro x hx; rw [hx] at h13; exact ih x h13
      · intro ps hps p hp; rw [hps] at h14; exact ih p.2 (List.all_eq_true.mp h14 p hp)
      · intro ps hps p hp; rw [hps] at h15; exact ih p.2 (List.all_eq_true.mp h15 p hp)
      · intro x hx; rw [hx] at h16; exact ih x h16
      · intro x hx; rw [hx] at h17; exact ih x h17
      · intro x hx; rw [hx] at h18; exact ih x h18
      · intro x hx; rw [hx] at h19; exact ih x h19
      · intro x hx; rw [hx] at h20; exact ih x h20

/-- Helper: resolve `"$dynamicRef": "meta"` and `"$dynamicRef": "extension"` in v1 meta-schema. -/
private theorem resolveDynV1_meta {sc : DynamicScope}
    (hhead : sc.frames.head? = some ⟨v1MetaUri, Specification.v1⟩) :
    ∃ t, Registry.standardMetaschemas.resolveDynamicRef sc .v1 "meta" = some t ∧
      t.schema = v1SchemaCore ∧ t.spec = Specification.v1 ∧
      t.dynamicScope.currentBaseUri = v1MetaUri ∧
      t.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ := by
  cases hframes : sc.frames with
  | nil => rw [hframes] at hhead; cases hhead
  | cons hd tl =>
    rw [hframes] at hhead; injection hhead with hhd; subst hhd
    unfold Registry.resolveDynamicRef
    have hns : ("meta".startsWith "#") = false := by
      rw [String.startsWith_string_eq_false_iff]; decide
    have hfind := findOutermost_cons_some (f := ⟨v1MetaUri, Specification.v1⟩) (rest := tl)
      stdMeta_get?_v1 v1MetaResource_dynAnchor_meta
    simp only [hns, Bool.false_eq_true, ↓reduceIte, hframes, hfind]
    refine ⟨_, rfl, v1Schema_toCore_eq, rfl, DynamicScope.currentBaseUri_push _ _ _,
      dynamicScope_head?_push (by rw [hframes]; rfl) _ _⟩

private theorem resolveDynV1_extension {sc : DynamicScope}
    (hhead : sc.frames.head? = some ⟨v1MetaUri, Specification.v1⟩) :
    ∃ t, Registry.standardMetaschemas.resolveDynamicRef sc .v1 "extension" = some t ∧
      t.schema = v1ExtensionCore ∧ t.spec = Specification.v1 := by
  cases hframes : sc.frames with
  | nil => rw [hframes] at hhead; cases hhead
  | cons hd tl =>
    rw [hframes] at hhead; injection hhead with hhd; subst hhd
    unfold Registry.resolveDynamicRef
    have hns : ("extension".startsWith "#") = false := by
      rw [String.startsWith_string_eq_false_iff]; decide
    have hfind := findOutermost_cons_some (f := ⟨v1MetaUri, Specification.v1⟩) (rest := tl)
      stdMeta_get?_v1 v1MetaResource_dynAnchor_extension
    simp only [hns, Bool.false_eq_true, ↓reduceIte, hframes, hfind]
    exact ⟨_, rfl, v1Extension_toCore_eq, rfl⟩

/-- Reusable local-`$defs` lookup lemmas for JSON Schema v1 meta-schema. -/
private theorem resolveRef_v1_anchorString {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/anchorString" = some t ∧
      t.schema = v1AnchorStringCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/anchorString" "anchorString" v1AnchorStringCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1AnchorStringCore, v1AnchorRegex_source,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

private theorem resolveRef_v1_iriString {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/iriString" = some t ∧
      t.schema = v1IriStringCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/iriString" "iriString" v1IriStringCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1IriStringCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

private theorem resolveRef_v1_iriRefString {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/iriReferenceString" = some t ∧
      t.schema = v1IriRefStringCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/iriReferenceString" "iriReferenceString" v1IriRefStringCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1IriRefStringCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

private theorem resolveRef_v1_nonNegInt {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/nonNegativeInteger" = some t ∧
      t.schema = d2020NonNegIntCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/nonNegativeInteger" "nonNegativeInteger" d2020NonNegIntCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020NonNegIntCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

private theorem resolveRef_v1_nonNegIntDef0 {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/nonNegativeIntegerDefault0" = some t ∧
      t.schema = d2020NonNegIntDef0Core ∧ t.spec = Specification.v1 ∧
      t.dynamicScope.currentBaseUri = v1MetaUri := by
  rcases resolveRef_v1_localDef "#/$defs/nonNegativeIntegerDefault0" "nonNegativeIntegerDefault0"
    d2020NonNegIntDef0Core hcur (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020NonNegIntDef0Core,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, h4, _⟩
  exact ⟨t, h1, h2, h3, h4⟩

private theorem resolveRef_v1_schemaArray {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/schemaArray" = some t ∧
      t.schema = v1SchemaArrayCore ∧ t.spec = Specification.v1 ∧
      t.dynamicScope = sc.push v1MetaUri Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/schemaArray" "schemaArray" v1SchemaArrayCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1SchemaArrayCore, v1DynMeta,
        V1DynamicRef.toString, Option.map, List.map, Option.getD, List.find?,
        TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, h5⟩
  exact ⟨t, h1, h2, h3, h5⟩

private theorem resolveRef_v1_simpleTypes {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/simpleTypes" = some t ∧
      t.schema = d2020SimpleTypesCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/simpleTypes" "simpleTypes" d2020SimpleTypesCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020SimpleTypesCore,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

private theorem resolveRef_v1_stringArray {sc : DynamicScope} (hcur : sc.currentBaseUri = v1MetaUri) :
    ∃ t, Registry.standardMetaschemas.resolveRef sc .v1 "#/$defs/stringArray" = some t ∧
      t.schema = d2020StringArrayCore ∧ t.spec = Specification.v1 := by
  rcases resolveRef_v1_localDef "#/$defs/stringArray" "stringArray" d2020StringArrayCore hcur
    (by decide) (by decide) (by
      change (match v1SchemaTyped.toCore with | .obj o => _ | .bool _ => none) = _
      rw [v1Schema_toCore_eq]
      simp only [v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, d2020StringArrayCore, v1Type,
        Option.map, List.map, Option.getD, List.find?, TypeConstraint.toList, Option.isNone]; rfl) with
    ⟨t, h1, h2, h3, _, _⟩
  exact ⟨t, h1, h2, h3⟩

/-- `evalPatternPropertiesStep` for `patternProperties = [(v1ExtensionPrefixPattern, .bool true)]`
succeeds at any fuel `n + 1` and records every key matching `^x-` in `matchedKeys`. -/
private theorem foldStep_v1PatProps_xPrefix (reg : Registry) (ctx : EvalCtx) (n : Nat)
    (fs : List (String × Value)) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError) :
    ∃ ks an,
      foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
        if Regex.test v1ExtensionPrefixPattern k then
          let subCtx := (ctx.enterSubschema reg ["patternProperties", v1ExtensionPrefixPattern] (.bool true)).withInstanceLoc
            (ctx.instanceLocation.push k)
          (evalFuel reg (n + 1) subCtx (.bool true) val).map fun res =>
            let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
            if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
            else (false, ks2, an1, er1 ++ res.errors)
        else .ok (ok1, ks1, an1, er1)) (true, ks0, an0, er0) fs = .ok (true, ks, an, er0) ∧
      (∀ k, k ∈ ks0 ∨ (k ∈ fs.map Prod.fst ∧ Regex.test v1ExtensionPrefixPattern k = true) → k ∈ ks) := by
  induction fs generalizing ks0 an0 with
  | nil => exact ⟨ks0, an0, rfl, fun k hk => by rcases hk with h | ⟨h, _⟩; exact h; cases h⟩
  | cons p rest ih =>
    rcases p with ⟨pk, pval⟩
    by_cases hre : Regex.test v1ExtensionPrefixPattern pk = true
    · let ks2 := if ks0.contains pk then ks0 else ks0 ++ [pk]
      have hpkIn : pk ∈ ks2 := by
        dsimp only [ks2]
        by_cases hc : ks0.contains pk = true
        · simp only [hc, ↓reduceIte]; exact List.contains_iff_mem.mp hc
        · simp only [hc]; exact List.mem_append_right ks0 List.mem_cons_self
      have hks0Sub : ∀ x ∈ ks0, x ∈ ks2 := by
        intro x hx; dsimp only [ks2]
        split
        · exact hx
        · exact List.mem_append_left [pk] hx
      rcases ih ks2 (an0 ++ []) with ⟨ks, an, hfold, hcov⟩
      refine ⟨ks, an, ?_, ?_⟩
      · simp only [foldStep, hre, ↓reduceIte, evalFuel, evalNode, StepResult.map, StepResult.bind,
          EvalOutcome.pass]
        exact hfold
      · intro k hk
        rcases hk with h0 | ⟨hm, hkt⟩
        · exact hcov k (Or.inl (hks0Sub k h0))
        · simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact hcov k (Or.inl hpkIn)
          · exact hcov k (Or.inr ⟨hrest, hkt⟩)
    · have hrf : Regex.test v1ExtensionPrefixPattern pk = false := Bool.eq_false_iff.mpr hre
      rcases ih ks0 an0 with ⟨ks, an, hfold, hcov⟩
      refine ⟨ks, an, ?_, ?_⟩
      · simp only [foldStep, hrf, Bool.false_eq_true, ↓reduceIte, StepResult.bind]
        exact hfold
      · intro k hk
        rcases hk with h0 | ⟨hm, hkt⟩
        · exact hcov k (Or.inl h0)
        · simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · rw [hrf] at hkt; cases hkt
          · exact hcov k (Or.inr ⟨hrest, hkt⟩)

/-- If every property key in `fs` is already marked evaluated in `priorAnnots`, then
`evalUnevaluatedPropertiesStep` with `.bool false` skips every field and returns `valid = true`. -/
private theorem foldStep_unevalProps_covered (reg : Registry) (ctx : EvalCtx) (n : Nat)
    (priorAnnots : List Annotation) (fs : List (String × Value))
    (hcov : ∀ p ∈ fs, Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation p.1 = true) :
    foldStep (fun (ok, ks, an, er) (k, val) =>
      if Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation k then
        .ok (ok, ks, an, er)
      else
        let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] (.bool false)).withInstanceLoc
          (ctx.instanceLocation.push k)
        (evalFuel reg n subCtx (.bool false) val).map fun res =>
          if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
          else (false, ks ++ [k], an, er ++ res.errors))
      (true, [], [], []) fs = .ok (true, [], [], []) := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, val⟩
    simp only [foldStep, hcov (k, val) List.mem_cons_self, ↓reduceIte, StepResult.bind]
    exact ih (fun q hq => hcov q (List.mem_cons_of_mem _ hq))

private theorem isPropEvaluatedAt_of_mem_annot {annots : List Annotation} {loc : JsonPointer}
    {sloc kw k : String} {ks : List String}
    (hkw : kw = "properties" ∨ kw = "patternProperties")
    (hmemA : ⟨loc, sloc, kw, .arr (ks.map .str)⟩ ∈ annots)
    (hmemK : k ∈ ks) :
    Annotation.isPropEvaluatedAt annots loc k = true := by
  unfold Annotation.isPropEvaluatedAt
  refine List.any_eq_true.mpr ⟨⟨loc, sloc, kw, .arr (ks.map .str)⟩, hmemA, ?_⟩
  unfold Annotation.evaluatesPropAt
  have hneq : (loc != loc) = false := by simp [bne]
  simp only [hneq, Bool.false_eq_true, ↓reduceIte]
  rcases hkw with rfl | rfl <;>
  · exact List.any_eq_true.mpr ⟨.str k, List.mem_map_of_mem hmemK, beq_self_eq_true k⟩

private theorem v1_meta_props_cover_knownKeywords :
    ∀ k ∈ V1.knownKeywords,
      k ∈ (match v1SchemaCore with | .obj o => (o.properties.getD []).map Prod.fst | .bool _ => []) := by
  decide

private theorem lookupField_isSome_of_emitOptFields_mem {fields : List (String × Option Value)}
    {extra : List (String × Value)} {p : String × Value}
    (hdist : allDistinct (fields.map Prod.fst) = true)
    (hmem : p ∈ emitOptFields fields)
    (htail : Value.lookupField extra p.1 = none) :
    (Value.lookupField (emitOptFields fields ++ extra) p.1).isSome = true := by
  have hmemF : (p.1, some p.2) ∈ fields := by
    clear hdist htail
    induction fields with
    | nil => cases hmem
    | cons q rest ih =>
      rcases q with ⟨k', ov'⟩
      cases ov' with
      | none => exact List.mem_cons_of_mem _ (ih hmem)
      | some v' =>
        simp only [emitOptFields, List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)
  rw [lookupField_emitOptFields_mem fields hdist hmemF htail]
  rfl

private theorem v1_toValueFields_all_known (o : V1.SchemaObj) :
    (V1.Schema.toValueFields o).all (fun p => V1.knownKeywords.contains p.1) = true := by
  change (["$id", "$schema", "$anchor", "$dynamicAnchor", "$ref", "$dynamicRef",
    "$defs", "$comment", "allOf", "anyOf", "oneOf", "not", "if", "then", "else",
    "dependentSchemas", "prefixItems", "items", "contains", "maxContains", "minContains",
    "properties", "patternProperties", "additionalProperties", "propertyNames",
    "unevaluatedItems", "unevaluatedProperties", "type", "enum", "const",
    "multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum",
    "maxLength", "minLength", "pattern", "maxItems", "minItems", "uniqueItems",
    "maxProperties", "minProperties", "required", "dependentRequired", "format",
    "contentEncoding", "contentMediaType", "contentSchema",
    "title", "description", "default", "deprecated", "readOnly", "writeOnly", "examples"].all
      (fun k => V1.knownKeywords.contains k)) = true
  decide

private theorem validates_v1_dynMeta_sub {ctx : EvalCtx} {sub : V1.Schema}
    (hspec : ctx.spec = Specification.v1)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩)
    (hih : ∀ ctx' : EvalCtx, ctx'.spec = Specification.v1 →
      ctx'.dynamicScope.currentBaseUri = v1MetaUri →
      ctx'.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
      Validates Registry.standardMetaschemas ctx' v1SchemaCore sub.toValue) :
    Validates Registry.standardMetaschemas ctx (.obj { dynamicRef := some "meta" }) sub.toValue := by
  rcases resolveDynV1_meta hhead with ⟨t, hrt, htsch, htspec, htcur, hthead⟩
  refine validates_dynRef_obj (by simp [hspec]) (by rw [hspec]; exact hrt) ?_
  rw [htsch]
  exact hih (ctx.fromResolved t) htspec htcur hthead

private theorem validates_v1_schemaMap {ctx : EvalCtx}
    {fs : List (String × Value)} {pn? : Option Schema} {def? : Option Value}
    (hspec : ctx.spec = Specification.v1)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩)
    (hpn : ∀ pnS, pn? = some pnS → pnS = .obj { format := some "regex" })
    (hvals : ∀ p ∈ fs, ∃ sub : V1.Schema, p.2 = sub.toValue ∧
      ∀ ctx' : EvalCtx, ctx'.spec = Specification.v1 →
        ctx'.dynamicScope.currentBaseUri = v1MetaUri →
        ctx'.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
        Validates Registry.standardMetaschemas ctx' v1SchemaCore sub.toValue) :
    Validates Registry.standardMetaschemas ctx
      (.obj { «type» := some [.object],
              additionalProperties := some (.obj { dynamicRef := some "meta" }),
              propertyNames := pn?, default := def? })
      (.obj fs) := by
  refine validates_obj_addProps_obj (by simp [hspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
  · rw [evalValidationB_iff]; intro _
    exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro p hp
    rcases hvals p hp with ⟨sub, hpeq, hih⟩
    rw [hpeq]
    have ⟨hsp, hsc⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
      ["additionalProperties"] (.obj { dynamicRef := some "meta" }) rfl
    exact validates_v1_dynMeta_sub
      (by simp [EvalCtx.withInstanceLoc, hsp, hspec])
      (by simp [EvalCtx.withInstanceLoc, hsc, hhead]) hih
  · intro pnS hpnS p _
    rw [hpn pnS hpnS]
    refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [evalValidationB_iff]; intro _
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem validates_v1_schemaArray {ctx : EvalCtx} {nel : NonEmptyList V1.Schema}
    (hspec : ctx.spec = Specification.v1)
    (hcur : ctx.dynamicScope.currentBaseUri = v1MetaUri)
    (hhead : ctx.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩)
    (hsubs : ∀ s ∈ nel.toList, ∀ ctx' : EvalCtx, ctx'.spec = Specification.v1 →
      ctx'.dynamicScope.currentBaseUri = v1MetaUri →
      ctx'.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
      Validates Registry.standardMetaschemas ctx' v1SchemaCore s.toValue) :
    Validates Registry.standardMetaschemas ctx (.obj { ref := some "#/$defs/schemaArray" })
      (.arr (nel.toList.map V1.Schema.toValue)) := by
  rcases resolveRef_v1_schemaArray hcur with ⟨t, hrt, htsch, htspec, htsc⟩
  refine validates_ref_obj (by simp [hspec]) rfl (by rw [hspec]; exact hrt)
    (by rw [hspec]; rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [htsch]
  unfold v1SchemaArrayCore
  refine validates_arr_items_obj (by simp [EvalCtx.fromResolved, htspec]) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  · rw [evalValidationB_iff]; intro _
    exact ⟨⟨.array, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial,
      fun xs hxs => by injection hxs with h'; subst h'; simp [NonEmptyList.toList],
      trivial, trivial, trivial, trivial, trivial⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have ⟨hsp, hsc⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas)
      (ctx.fromResolved t) ["items"] (.obj { dynamicRef := some "meta" }) rfl
    exact validates_v1_dynMeta_sub
      (by rw [EvalCtx.withInstanceLoc, hsp]; simp [EvalCtx.fromResolved, htspec])
      (by rw [EvalCtx.withInstanceLoc, hsc]; simp [EvalCtx.fromResolved, htsc, dynamicScope_head?_push hhead])
      (hsubs _ (List.getElem_mem hi))

set_option maxRecDepth 16000 in
private theorem v1SchemaCore_valObj (fs : List (String × Value)) :
    evalValidationB Specification.v1.vocabularies
      (match v1SchemaCore with | .obj x => x | .bool _ => {}) (.obj fs) = true := by
  rw [evalValidationB_iff]; intro _
  exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

set_option maxRecDepth 16000 in
private theorem v1SchemaCore_valBool (b : Bool) :
    evalValidationB Specification.v1.vocabularies
      (match v1SchemaCore with | .obj x => x | .bool _ => {}) (.bool b) = true := by
  rw [evalValidationB_iff]; intro _
  exact ⟨⟨.boolean, List.mem_cons_of_mem _ List.mem_cons_self, trivial⟩, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
/--
**Theorem 4C-2 — JSON Schema v1 Typed-AST Meta-Schema Adequacy (General Context)**:
Every well-typed `V1.Schema` satisfying `V1MetaCompliant` (plain-name `$dynamicRef`s and `x-*`
extension keys) is validated by the official JSON Schema v1 meta-schema (`v1SchemaTyped`) in
`Registry.standardMetaschemas`, including full annotation-tracked verification of
`properties` + `patternProperties: { "^x-": true }` + `propertyNames` + `$dynamicRef: "extension"`
+ `unevaluatedProperties: false`.
-/
theorem v1_typed_ast_adequate_ctx :
    ∀ (s : V1.Schema), V1MetaCompliant s →
      ∀ (ctx : EvalCtx),
        ctx.spec = Specification.v1 →
        ctx.dynamicScope.currentBaseUri = v1MetaUri →
        ctx.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
        Validates Registry.standardMetaschemas ctx v1SchemaCore s.toValue := by
  have hstrong : ∀ (sz : Nat) (s : V1.Schema), sizeOf s ≤ sz → V1MetaCompliant s →
      ∀ (ctx : EvalCtx),
        ctx.spec = Specification.v1 →
        ctx.dynamicScope.currentBaseUri = v1MetaUri →
        ctx.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
        Validates Registry.standardMetaschemas ctx v1SchemaCore s.toValue := by
    intro sz
    induction sz with
    | zero => intro s hle; cases s <;> simp at hle
    | succ sz' ih =>
      intro s hsz hcomp ctx hspec hcur hhead
      cases s with
      | bool b =>
        rw [V1.Schema.toValue_bool]
        rcases resolveDynV1_extension hhead with ⟨tExt, hrtExt, htschExt, htspecExt⟩
        let vo : SchemaObj := match v1SchemaCore with | .obj x => x | .bool _ => {}
        have hv1CoreEq : v1SchemaCore = .obj vo := rfl
        have hvalB : evalValidationB Specification.v1.vocabularies vo (.bool b) = true :=
          v1SchemaCore_valBool b
        have hext : evalFuel Registry.standardMetaschemas 1 (ctx.fromResolved tExt) v1ExtensionCore (.bool b) =
            .ok (EvalOutcome.pass (collectDirectAnnotations (ctx.fromResolved tExt)
              { dynamicAnchor := some "extension" } (.bool b))) := by
          rw [v1ExtensionCore_eq]
          unfold evalFuel evalNode evalObjBody
          have hv : evalValidationB (ctx.fromResolved tExt).spec.vocabularies
              ({ dynamicAnchor := some "extension" } : SchemaObj) (.bool b) = true := by
            rw [EvalCtx.fromResolved]; dsimp only; rw [htspecExt]; rfl
          simp only [collectValidationErrors_isEmpty_iff, hv,
            evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
            evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
            evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
            evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
            evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map, ↓reduceIte,
            List.nil_append]
        have hprBool : ∀ a, evalPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas 1) ctx vo (.bool b) a = .ok a := fun a => by
          unfold evalPropertiesStep; cases vo.properties <;> simp [hspec]
        have hppBool : ∀ a, evalPatternPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas 1) ctx vo (.bool b) a = .ok a := fun a => by
          unfold evalPatternPropertiesStep; cases vo.patternProperties <;> simp [hspec]
        have hpnBool : ∀ a, evalPropertyNamesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas 1) ctx vo (.bool b) a = .ok a := fun a => by
          unfold evalPropertyNamesStep; cases vo.propertyNames <;> simp [hspec]
        have hupBool : ∀ a, evalUnevaluatedPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas 1) ctx vo (.bool b) a = .ok a := fun a => by
          unfold evalUnevaluatedPropertiesStep; cases vo.unevaluatedProperties <;> simp [hspec]
        refine ⟨EvalOutcome.pass (([] ++ collectDirectAnnotations (ctx.fromResolved tExt)
          { dynamicAnchor := some "extension" } (.bool b)) ++ collectDirectAnnotations ctx vo (.bool b)),
          ⟨2, ?_⟩, rfl⟩
        rw [hv1CoreEq]
        unfold evalFuel evalNode evalObjBody
        simp only [hprBool, hppBool, hpnBool, hupBool,
          evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalAdditionalPropertiesStep, evalUnevaluatedItemsStep,
          hspec, spec_v1_core, spec_v1_dialect, spec_v1_app, spec_v1_unev,
          collectValidationErrors_isEmpty_iff, hvalB,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show vo.ref = none from rfl,
          show vo.dynamicRef = some "extension" from rfl,
          show vo.allOf = none from rfl, show vo.anyOf = none from rfl,
          show vo.oneOf = none from rfl, show vo.«not» = none from rfl,
          show vo.«if» = none from rfl, show vo.dependentSchemas = none from rfl,
          show vo.prefixItems = none from rfl, show vo.items = none from rfl,
          show vo.contains = none from rfl,
          show vo.additionalProperties = none from rfl,
          show vo.unevaluatedItems = none from rfl,
          hrtExt, htschExt, hext, StepResult.map, StepResult.bind,
          ObjAcc.mergeOutcome, EvalOutcome.pass]
      | obj o =>
        rw [V1MetaCompliant.eq_def] at hcomp
        rcases hcomp with ⟨hplainDR, hunkX, hcDefs, hcAllOf, hcAnyOf, hcOneOf, hcNot, hcIf, hcThen, hcElse,
          hcDep, hcPre, hcItems, hcCont, hcProps, hcPatProps, hcAddProps, hcPropNames, hcUnevI, hcUnevP, hcCS⟩
        rw [V1.Schema.toValue_obj_unfold]
        let fields := V1.Schema.toValueFields o
        let fs := emitOptFields fields ++ o.unknown.entries
        have hdist : allDistinct (fields.map Prod.fst) = true := v1_toValueFields_distinct o
        have hlk : ∀ (key : String) (ov : Option Value),
            (key, ov) ∈ fields → V1.knownKeywords.contains key = true →
            Value.lookupField fs key = ov := fun key ov hm hk =>
          lookupField_emitOptFields_mem fields hdist hm (UnknownFields.lookupField_entries_none o.unknown hk)
        have ihSub : ∀ (sub : V1.Schema), sizeOf sub < sizeOf (V1.Schema.obj o) →
            V1MetaCompliant sub →
            ∀ ctx' : EvalCtx, ctx'.spec = Specification.v1 →
              ctx'.dynamicScope.currentBaseUri = v1MetaUri →
              ctx'.dynamicScope.frames.head? = some ⟨v1MetaUri, Specification.v1⟩ →
              Validates Registry.standardMetaschemas ctx' v1SchemaCore sub.toValue :=
          fun sub hlt hc => ih sub (by omega) hc
        have hnnRef : ∀ (kw : String) (n : Nat) (def? : Option Value),
            Validates Registry.standardMetaschemas
              ((ctx.enterSubschema Registry.standardMetaschemas ["properties", kw]
                (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? })).withInstanceLoc
                (ctx.instanceLocation.push kw))
              (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? })
              (.num (Decimal.ofInt (Int.ofNat n))) := by
          intro kw n def?
          have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx ["properties", kw]
            (.obj { ref := some "#/$defs/nonNegativeInteger", default := def? }) rfl
          rcases resolveRef_v1_nonNegInt hcur with ⟨t, hrt, htsch, htspec⟩
          exact validates_nonNegInt_ref (Or.inr (by simp [EvalCtx.withInstanceLoc, hs2, hspec])) rfl
            (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hspec]; exact hrt) htsch
            (by simp [EvalCtx.withInstanceLoc, hs2, hspec, htspec])
            (by simp only [EvalCtx.withInstanceLoc, hs2, hspec]; rfl)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hnnDef0Ref : ∀ (kw : String) (n : Nat),
            Validates Registry.standardMetaschemas
              ((ctx.enterSubschema Registry.standardMetaschemas ["properties", kw]
                (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" })).withInstanceLoc
                (ctx.instanceLocation.push kw))
              (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" })
              (.num (Decimal.ofInt (Int.ofNat n))) := by
          intro kw n
          have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx ["properties", kw]
            (.obj { ref := some "#/$defs/nonNegativeIntegerDefault0" }) rfl
          rcases resolveRef_v1_nonNegIntDef0 hcur with ⟨t, hrt, htsch, htspec, htcur⟩
          refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hspec]) rfl
            (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hspec]; exact hrt)
            (by simp only [EvalCtx.withInstanceLoc, hs2, hspec]; rfl)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
          rw [htsch]
          rcases resolveRef_v1_nonNegInt htcur with ⟨t2, hrt2, htsch2, htspec2⟩
          exact validates_nonNegInt_ref (Or.inr (by simp [EvalCtx.fromResolved, htspec])) rfl
            (by simp only [EvalCtx.fromResolved, htspec]; exact hrt2) htsch2
            (by simp [EvalCtx.fromResolved, htspec, htspec2])
            (by rw [EvalCtx.fromResolved]; dsimp only; rw [htspec]; rfl)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hanchorRef : ∀ (kw : String) (a : V1Anchor),
            Validates Registry.standardMetaschemas
              ((ctx.enterSubschema Registry.standardMetaschemas ["properties", kw]
                (.obj { ref := some "#/$defs/anchorString" })).withInstanceLoc (ctx.instanceLocation.push kw))
              (.obj { ref := some "#/$defs/anchorString" }) (.str a.name) := by
          intro kw a
          have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx ["properties", kw]
            (.obj { ref := some "#/$defs/anchorString" }) rfl
          rcases resolveRef_v1_anchorString hcur with ⟨t, hrt, htsch, _⟩
          refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hspec]) rfl
            (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hspec]; exact hrt)
            (by simp only [EvalCtx.withInstanceLoc, hs2, hspec]; rfl)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
          rw [htsch]
          refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rw [evalValidationB_iff]; intro _
          exact ⟨⟨.string, List.mem_cons_self, trivial⟩, trivial, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial, trivial,
            fun _ hs => by injection hs with h'; subst h'; exact regex_test_v1Anchor a.valid,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
        -- Step 1: `properties` (all 56 v1 keywords)
        let vo : SchemaObj := match v1SchemaCore with | .obj x => x | .bool _ => {}
        let v1Props : List (String × Schema) := vo.properties.getD []
        have hv1CoreEq : v1SchemaCore = .obj vo := rfl
        have hv1PropsEq : vo.properties = some v1Props := rfl
        have hpropsAll : ∀ p ∈ v1Props, ∀ val, Value.lookupField fs p.1 = some val →
            Validates Registry.standardMetaschemas
              ((ctx.enterSubschema Registry.standardMetaschemas ["properties", p.1] p.2).withInstanceLoc
                (ctx.instanceLocation.push p.1)) p.2 val := by
          intro p hp val hval
          rcases p with ⟨pk, psub⟩
          dsimp only at hval ⊢
          simp only [v1Props, vo, v1SchemaCore, v1SchemaTyped, v1ToCoreFuel, v1Ref, v1DynMeta, v1Type,
            V1DynamicRef.toString, Option.map, List.map, Option.getD, TypeConstraint.toList,
            NonEmptyList.toList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- "$id"
            rw [hlk "$id" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.id with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv
              have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
                ["properties", "$id"]
                (.obj { ref := some "#/$defs/iriReferenceString", pattern := some v1NoFragmentRegex.source }) rfl
              rcases resolveRef_v1_iriRefString hcur with ⟨t, hrt, htsch, _⟩
              refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hspec]) rfl
                (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hspec]; exact hrt) ?_
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
              · rw [evalValidationB_iff]; intro _
                exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                  fun _ hs => by injection hs with h'; subst h'; rw [v1NoFragmentRegex_source]; exact regex_test_v1NoFragment x.valid,
                  trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
          · -- "$schema"
            rw [hlk "$schema" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.schemaUri with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv
              have ⟨hs2, hd2⟩ := enterSubschema_noId (reg := Registry.standardMetaschemas) ctx
                ["properties", "$schema"]
                (.obj { ref := some "#/$defs/iriString", pattern := some v1NoFragmentRegex.source }) rfl
              rcases resolveRef_v1_iriString hcur with ⟨t, hrt, htsch, _⟩
              refine validates_ref_obj (by simp [EvalCtx.withInstanceLoc, hs2, hspec]) rfl
                (by simp only [EvalCtx.withInstanceLoc, hs2, hd2, hspec]; exact hrt) ?_
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
              · rw [evalValidationB_iff]; intro _
                exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                  fun _ hs => by injection hs with h'; subst h'; rw [v1NoFragmentRegex_source]; exact regex_test_v1NoFragment x.valid,
                  trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
          · -- "$ref"
            rw [hlk "$ref" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.ref with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              rcases resolveRef_v1_iriRefString hcur with ⟨t, hrt, htsch, _⟩
              refine validates_ref_obj (by simp [hs2, hspec]) rfl
                (by simp only [hs2, hd2, hspec]; exact hrt)
                (by rw [hs2, hspec]; rfl)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
              rw [htsch]; exact validates_simple_type_obj (t := .string) trivial
          · -- "$anchor"
            rw [hlk "$anchor" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.anchor with | none => rw [hx] at hval; cases hval | some a =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hanchorRef "$anchor" a
          · -- "$dynamicRef"
            rw [hlk "$dynamicRef" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.dynamicRef with | none => rw [hx] at hval; cases hval | some dr =>
              rw [hx] at hval; injection hval with hv; subst hv
              rcases hplainDR dr hx with ⟨a, rfl⟩
              exact hanchorRef "$dynamicRef" a
          · -- "$dynamicAnchor"
            rw [hlk "$dynamicAnchor" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.dynamicAnchor with | none => rw [hx] at hval; cases hval | some a =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hanchorRef "$dynamicAnchor" a
          · -- "$comment"
            rw [hlk "$comment" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.comment with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "$defs"
            rw [hlk "$defs" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.defs with | none => rw [hx] at hval; cases hval | some ps =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_v1_schemaMap (by rw [hs2, hspec]) (by rw [hd2, hhead]) (fun _ h => by cases h) ?_
              intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
              exact ⟨r.2, rfl, ihSub r.2 (V1.Schema.sz_defs hx hr) (hcDefs ps hx r hr)⟩
          · -- "title"
            rw [hlk "title" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.title with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "description"
            rw [hlk "description" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.description with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "default"
            exact validates_bool_true' _ _ _
          · -- "deprecated"
            rw [hlk "deprecated" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.deprecated with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
          · -- "readOnly"
            rw [hlk "readOnly" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.readOnly with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
          · -- "writeOnly"
            rw [hlk "writeOnly" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.writeOnly with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
          · -- "examples"
            rw [hlk "examples" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.examples with | none => rw [hx] at hval; cases hval | some xs =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 _ => ?_
              exact validates_arr_items_true (by simp [hs2, hspec])
          · -- "prefixItems"
            rw [hlk "prefixItems" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.prefixItems with | none => rw [hx] at hval; cases hval | some nel =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_schemaArray (by rw [hs2, hspec]) (by rw [hd2, hcur]) (by rw [hd2, hhead])
                (fun sub hsub => ihSub sub (V1.Schema.sz_prefix hx hsub) (hcPre nel hx sub hsub))
          · -- "items"
            rw [hlk "items" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.items with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_items hx) (hcItems sub hx))
          · -- "maxContains"
            rw [hlk "maxContains" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.maxContains with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxContains" n none
          · -- "minContains"
            rw [hlk "minContains" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.minContains with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "minContains" n (some (.num (Decimal.ofInt 1)))
          · -- "contains"
            rw [hlk "contains" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.contains with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_contains hx) (hcCont sub hx))
          · -- "additionalProperties"
            rw [hlk "additionalProperties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.additionalProperties with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_addProps hx) (hcAddProps sub hx))
          · -- "properties"
            rw [hlk "properties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.properties with | none => rw [hx] at hval; cases hval | some ps =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_v1_schemaMap (by rw [hs2, hspec]) (by rw [hd2, hhead]) (fun _ h => by cases h) ?_
              intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
              exact ⟨r.2, rfl, ihSub r.2 (V1.Schema.sz_props hx hr) (hcProps ps hx r hr)⟩
          · -- "patternProperties"
            rw [hlk "patternProperties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.patternProperties with | none => rw [hx] at hval; cases hval | some ps =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_v1_schemaMap (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (fun _ h => by injection h with h'; exact h'.symm) ?_
              intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
              exact ⟨r.2, rfl, ihSub r.2 (V1.Schema.sz_patProps hx hr) (hcPatProps ps hx r hr)⟩
          · -- "dependentSchemas"
            rw [hlk "dependentSchemas" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.dependentSchemas with | none => rw [hx] at hval; cases hval | some ps =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_v1_schemaMap (by rw [hs2, hspec]) (by rw [hd2, hhead]) (fun _ h => by cases h) ?_
              intro q hq; rcases List.mem_map.mp hq with ⟨r, hr, hqeq⟩; rw [← hqeq]
              exact ⟨r.2, rfl, ihSub r.2 (V1.Schema.sz_dep hx hr) (hcDep ps hx r hr)⟩
          · -- "propertyNames"
            rw [hlk "propertyNames" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.propertyNames with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_propNames hx) (hcPropNames sub hx))
          · -- "if"
            rw [hlk "if" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«if» with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_if hx) (hcIf sub hx))
          · -- "then"
            rw [hlk "then" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«then» with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_then hx) (hcThen sub hx))
          · -- "else"
            rw [hlk "else" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«else» with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_else hx) (hcElse sub hx))
          · -- "allOf"
            rw [hlk "allOf" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.allOf with | none => rw [hx] at hval; cases hval | some nel =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_schemaArray (by rw [hs2, hspec]) (by rw [hd2, hcur]) (by rw [hd2, hhead])
                (fun sub hsub => ihSub sub (V1.Schema.sz_allOf hx hsub) (hcAllOf nel hx sub hsub))
          · -- "anyOf"
            rw [hlk "anyOf" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.anyOf with | none => rw [hx] at hval; cases hval | some nel =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_schemaArray (by rw [hs2, hspec]) (by rw [hd2, hcur]) (by rw [hd2, hhead])
                (fun sub hsub => ihSub sub (V1.Schema.sz_anyOf hx hsub) (hcAnyOf nel hx sub hsub))
          · -- "oneOf"
            rw [hlk "oneOf" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.oneOf with | none => rw [hx] at hval; cases hval | some nel =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_schemaArray (by rw [hs2, hspec]) (by rw [hd2, hcur]) (by rw [hd2, hhead])
                (fun sub hsub => ihSub sub (V1.Schema.sz_oneOf hx hsub) (hcOneOf nel hx sub hsub))
          · -- "not"
            rw [hlk "not" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«not» with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_not hx) (hcNot sub hx))
          · -- "unevaluatedItems"
            rw [hlk "unevaluatedItems" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.unevaluatedItems with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_unevItems hx) (hcUnevI sub hx))
          · -- "unevaluatedProperties"
            rw [hlk "unevaluatedProperties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.unevaluatedProperties with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_unevProps hx) (hcUnevP sub hx))
          · -- "type"
            rw [hlk "type" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«type» with | none => rw [hx] at hval; cases hval | some tc =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_type_constraint tc (Or.inr (by rw [hs2, hspec])) ?_
              intro sc hsc
              rcases resolveRef_v1_simpleTypes hcur with ⟨t, hrt, htsch, htspec⟩
              exact ⟨t, by simp only [hsc, hs2, hd2, hspec]; exact hrt, htsch,
                by simp [hs2, hspec, htspec]⟩
          · -- "const"
            exact validates_bool_true' _ _ _
          · -- "enum"
            rw [hlk "enum" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.«enum» with | none => rw [hx] at hval; cases hval | some xs =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 _ => ?_
              exact validates_arr_items_true (by simp [hs2, hspec])
          · -- "multipleOf"
            rw [hlk "multipleOf" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.multipleOf with | none => rw [hx] at hval; cases hval | some pd =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rw [evalValidationB_iff]; intro _
              exact ⟨⟨.number, List.mem_cons_self, trivial⟩, trivial, trivial, trivial,
                trivial, trivial, trivial,
                fun _ h => by injection h with h'; subst h'; exact posDecimal_gt_zero pd,
                trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          · -- "maximum"
            rw [hlk "maximum" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.maximum with | none => rw [hx] at hval; cases hval | some d =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .number) trivial
          · -- "exclusiveMaximum"
            rw [hlk "exclusiveMaximum" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.exclusiveMaximum with | none => rw [hx] at hval; cases hval | some d =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .number) trivial
          · -- "minimum"
            rw [hlk "minimum" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.minimum with | none => rw [hx] at hval; cases hval | some d =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .number) trivial
          · -- "exclusiveMinimum"
            rw [hlk "exclusiveMinimum" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.exclusiveMinimum with | none => rw [hx] at hval; cases hval | some d =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .number) trivial
          · -- "maxLength"
            rw [hlk "maxLength" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.maxLength with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxLength" n none
          · -- "minLength"
            rw [hlk "minLength" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.minLength with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minLength" n
          · -- "pattern"
            rw [hlk "pattern" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.pattern with | none => rw [hx] at hval; cases hval | some rp =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "maxItems"
            rw [hlk "maxItems" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.maxItems with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxItems" n none
          · -- "minItems"
            rw [hlk "minItems" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.minItems with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minItems" n
          · -- "uniqueItems"
            rw [hlk "uniqueItems" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.uniqueItems with | none => rw [hx] at hval; cases hval | some b =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .boolean) trivial
          · -- "maxProperties"
            rw [hlk "maxProperties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.maxProperties with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnRef "maxProperties" n none
          · -- "minProperties"
            rw [hlk "minProperties" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.minProperties with | none => rw [hx] at hval; cases hval | some n =>
              rw [hx] at hval; injection hval with hv; subst hv; exact hnnDef0Ref "minProperties" n
          · -- "required"
            rw [hlk "required" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.required with | none => rw [hx] at hval; cases hval | some u =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              rcases resolveRef_v1_stringArray hcur with ⟨t, hrt, htsch, htspec⟩
              refine validates_ref_obj (by simp [hs2, hspec]) rfl
                (by simp only [hs2, hd2, hspec]; exact hrt)
                (by rw [hs2, hspec]; rfl)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
              rw [htsch]; exact validates_stringArray_core u (by simp [EvalCtx.fromResolved, htspec])
          · -- "dependentRequired"
            rw [hlk "dependentRequired" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.dependentRequired with | none => rw [hx] at hval; cases hval | some ds =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              refine validates_obj_addProps_obj (by simp [hs2, hspec]) ?_
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (fun _ h => by cases h)
              · rw [evalValidationB_iff]; intro _
                exact ⟨⟨.object, List.mem_cons_self, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                  trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
              · intro q hq
                rcases List.mem_map.mp hq with ⟨⟨k, u⟩, _, hqeq⟩; rw [← hqeq]
                refine validates_enterSubschema_noId rfl fun _ hs3 hd3 => ?_
                rcases resolveRef_v1_stringArray hcur with ⟨t, hrt, htsch, htspec⟩
                refine validates_ref_obj (by simp [hs3, hs2, hspec]) rfl
                  (by simp only [hs3, hd3, hs2, hd2, hspec]; exact hrt)
                  (by rw [hs3, hs2, hspec]; rfl)
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                rw [htsch]; exact validates_stringArray_core u (by simp [EvalCtx.fromResolved, htspec])
          · -- "format"
            rw [hlk "format" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.format with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "contentEncoding"
            rw [hlk "contentEncoding" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.contentEncoding with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "contentMediaType"
            rw [hlk "contentMediaType" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.contentMediaType with | none => rw [hx] at hval; cases hval | some x =>
              rw [hx] at hval; injection hval with hv; subst hv; exact validates_simple_type_obj (t := .string) trivial
          · -- "contentSchema"
            rw [hlk "contentSchema" _ (by simp [fields, V1.Schema.toValueFields]; rfl) rfl] at hval
            cases hx : o.contentSchema with | none => rw [hx] at hval; cases hval | some sub =>
              rw [hx] at hval; injection hval with hv; subst hv
              refine validates_enterSubschema_noId rfl fun _ hs2 hd2 => ?_
              exact validates_v1_dynMeta_sub (by rw [hs2, hspec]) (by rw [hd2, hhead])
                (ihSub sub (V1.Schema.sz_contentSchema hx) (hcCS sub hx))
        -- Step 2: lift uniform fuel across `dynamicRef: "extension"`, `properties`, `patternProperties`,
        -- `propertyNames`, and `unevaluatedProperties: false`!
        rcases foldStep_props_valid Registry.standardMetaschemas ctx fs v1Props [] [] [] hpropsAll with
          ⟨nProps, ksProps, anProps, erProps, hfProps, hcovProps⟩
        have hpnAll : ∀ p ∈ fs, Validates Registry.standardMetaschemas
            (ctx.enterSubschema Registry.standardMetaschemas ["propertyNames"]
              (.obj { pattern := some v1PropertyNamesPattern }))
            (.obj { pattern := some v1PropertyNamesPattern }) (.str p.1) := by
          intro p hp
          refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rw [evalValidationB_iff]; intro _
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            fun _ hs => by
              injection hs with h'; subst h'
              apply regex_test_v1PropNames
              rcases List.mem_append.mp hp with hkn | hunk
              · have hallK := emitOptFields_all_known fields (v1_toValueFields_all_known o)
                exact Or.inl (List.contains_iff_mem.mp (List.all_eq_true.mp hallK p hkn))
              · exact Or.inr (hunkX p hunk),
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
        rcases foldStep_propNames_valid Registry.standardMetaschemas ctx
            (.obj { pattern := some v1PropertyNamesPattern }) fs [] hpnAll with ⟨nPn, erPn, hfPn⟩
        rcases resolveDynV1_extension hhead with ⟨tExt, hrtExt, htschExt, htspecExt⟩
        let N := max (max nProps nPn) 1
        have hN1 : 1 ≤ N := Nat.le_max_right _ _
        have hNProps : nProps ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hNPn : nPn ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hextN : evalFuel Registry.standardMetaschemas N (ctx.fromResolved tExt) v1ExtensionCore (.obj fs) =
            .ok (EvalOutcome.pass (collectDirectAnnotations (ctx.fromResolved tExt)
              { dynamicAnchor := some "extension" } (.obj fs))) := by
          apply evalFuel_ok_of_le hN1
          rw [v1ExtensionCore_eq]
          unfold evalFuel evalNode evalObjBody
          have hv : evalValidationB (ctx.fromResolved tExt).spec.vocabularies
              ({ dynamicAnchor := some "extension" } : SchemaObj) (.obj fs) = true := by
            rw [EvalCtx.fromResolved]; dsimp only; rw [htspecExt]; rfl
          simp only [collectValidationErrors_isEmpty_iff, hv,
            evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
            evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
            evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
            evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
            evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map, ↓reduceIte,
            List.nil_append]
        have hfPropsN : foldStep (fun (ok, ks, an, er) (k, sub) =>
            match Value.lookupField fs k with
            | none => .ok (ok, ks, an, er)
            | some val =>
              let subCtx := (ctx.enterSubschema Registry.standardMetaschemas ["properties", k] sub).withInstanceLoc
                (ctx.instanceLocation.push k)
              (evalFuel Registry.standardMetaschemas N subCtx sub val).map fun res =>
                if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
                else (false, ks ++ [k], an, er ++ res.errors))
            (true, [], [], []) v1Props = .ok (true, ksProps, anProps, erProps) :=
          foldStep_mono_ok (fun ⟨ok, ks, an, er⟩ ⟨k, sub⟩ => by
            dsimp only
            cases Value.lookupField fs k with
            | none => rfl
            | some _ => exact stepRefines_map _ (evalFuel_mono Registry.standardMetaschemas hNProps _ _ _)) hfProps
        have hNPos : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        rcases hNPos with ⟨m, hmEq⟩
        rcases foldStep_v1PatProps_xPrefix Registry.standardMetaschemas ctx m fs [] [] [] with
          ⟨ksPat, anPat, hfPat, hcovPat⟩
        have hfPnN : foldStep (fun (ok, er) (k, _) =>
            (evalFuel Registry.standardMetaschemas N
              (ctx.enterSubschema Registry.standardMetaschemas ["propertyNames"]
                (.obj { pattern := some v1PropertyNamesPattern }))
              (.obj { pattern := some v1PropertyNamesPattern }) (.str k)).map fun res =>
              if res.valid then (ok, er) else (false, er ++ res.errors))
            (true, []) fs = .ok (true, erPn) :=
          foldStep_mono_ok (fun _ _ => stepRefines_map _ (evalFuel_mono Registry.standardMetaschemas hNPn _ _ _)) hfPn
        have hvalObj : evalValidationB ctx.spec.vocabularies vo (.obj fs) = true := by
          rw [hspec]; exact v1SchemaCore_valObj fs
        -- Build the exact `priorAnnots` reaching `evalUnevaluatedPropertiesStep` and verify EVERY key in `fs` is covered!
        let aExt : List Annotation := collectDirectAnnotations (ctx.fromResolved tExt) { dynamicAnchor := some "extension" } (.obj fs)
        let annProp : Annotation := ⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (ksProps.map .str)⟩
        let annPat : Annotation := ⟨ctx.instanceLocation, ctx.schemaLocation, "patternProperties", .arr (ksPat.map .str)⟩
        let priorAnnots : List Annotation := (((([] ++ aExt) ++ anProps) ++ [annProp]) ++ anPat) ++ [annPat]
        have hallCovered : ∀ p ∈ fs, Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation p.1 = true := by
          intro p hp
          rcases List.mem_append.mp hp with hkn | hunk
          · have hkCont : V1.knownKeywords.contains p.1 = true :=
              List.all_eq_true.mp (emitOptFields_all_known fields (v1_toValueFields_all_known o)) p hkn
            have hkMemProps : p.1 ∈ v1Props.map Prod.fst :=
              v1_meta_props_cover_knownKeywords p.1 (List.contains_iff_mem.mp hkCont)
            have hkSome : (Value.lookupField fs p.1).isSome = true :=
              lookupField_isSome_of_emitOptFields_mem hdist hkn (UnknownFields.lookupField_entries_none o.unknown hkCont)
            have hkInKs : p.1 ∈ ksProps := hcovProps p.1 (Or.inr ⟨hkMemProps, hkSome⟩)
            have hmemA : annProp ∈ priorAnnots := by simp [priorAnnots]
            exact isPropEvaluatedAt_of_mem_annot (Or.inl rfl) hmemA hkInKs
          · have hrx : Regex.test v1ExtensionPrefixPattern p.1 = true :=
              regex_test_v1ExtPrefix (hunkX p hunk)
            have hkInFs : p.1 ∈ fs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
            have hkInKs : p.1 ∈ ksPat := hcovPat p.1 (Or.inr ⟨hkInFs, hrx⟩)
            have hmemA : annPat ∈ priorAnnots := by simp [priorAnnots]
            exact isPropEvaluatedAt_of_mem_annot (Or.inr rfl) hmemA hkInKs
        have hfUnev := foldStep_unevalProps_covered Registry.standardMetaschemas ctx N priorAnnots fs hallCovered
        -- Assemble full `evalFuel` step at fuel `N + 1` via clean per-step equations!
        have hvo_patProps : vo.patternProperties = some [(v1ExtensionPrefixPattern, .bool true)] := by
          change some [(v1ExtensionPrefixRegex.source, Schema.bool true)] = _
          rw [v1ExtensionPrefixRegex_source]
        have hvo_pn : vo.propertyNames = some (.obj { pattern := some v1PropertyNamesPattern }) := by
          change some (Schema.obj { pattern := some v1PropertyNamesRegex.source }) = _
          rw [v1PropertyNamesRegex_source]
        let valErrs := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies vo (.obj fs)
        let acc0 : ObjAcc := { valid := valErrs.isEmpty, annots := [], errors := valErrs }
        have hacc0V : acc0.valid = true := by simp [acc0, valErrs, collectValidationErrors_isEmpty_iff, hvalObj]
        let acc1 : ObjAcc := { acc0 with annots := [] ++ aExt }
        have hstepDyn : evalDynamicRefStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo (.obj fs) acc0 = .ok acc1 := by
          unfold evalDynamicRefStep
          simp only [hspec, spec_v1_core, spec_v1_dialect, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show vo.dynamicRef = some "extension" from rfl, hrtExt, htschExt, hextN,
            StepResult.map, ObjAcc.mergeOutcome, EvalOutcome.pass]
          rfl
        let acc2 : ObjAcc := (acc1.addAnnots anProps).addAnnots [annProp]
        have hstepProps : evalPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo (.obj fs) acc1 = .ok acc2 := by
          unfold evalPropertiesStep
          simp only [hspec, spec_v1_app, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv1PropsEq]
          exact congrArg (StepResult.map _) hfPropsN
        let acc3 : ObjAcc := (acc2.addAnnots anPat).addAnnots [annPat]
        have hstepPat : evalPatternPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo (.obj fs) acc2 = .ok acc3 := by
          unfold evalPatternPropertiesStep
          simp only [hspec, spec_v1_app, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvo_patProps, foldStep, hmEq]
          exact congrArg (StepResult.map _) (congrArg (StepResult.bind · StepResult.ok) hfPat)
        have hstepPn : evalPropertyNamesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo (.obj fs) acc3 = .ok acc3 := by
          unfold evalPropertyNamesStep
          simp only [hspec, spec_v1_app, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvo_pn]
          exact congrArg (StepResult.map _) hfPnN
        have hacc3Ann : acc3.annots = priorAnnots := rfl
        let acc4 : ObjAcc := (acc3.addAnnots []).addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "unevaluatedProperties", .arr []⟩]
        have hstepUnev : evalUnevaluatedPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo (.obj fs) acc3 = .ok acc4 := by
          unfold evalUnevaluatedPropertiesStep
          simp only [hspec, spec_v1_unev, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show vo.unevaluatedProperties = some (.bool false) from rfl, hacc3Ann]
          exact congrArg (StepResult.map _) hfUnev
        refine ⟨EvalOutcome.pass (acc4.annots ++ collectDirectAnnotations ctx vo (.obj fs)), ⟨N + 1, ?_⟩, rfl⟩
        rw [hv1CoreEq]
        unfold evalFuel evalNode evalObjBody
        simp only [evalRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalAdditionalPropertiesStep, evalUnevaluatedItemsStep,
          show vo.ref = none from rfl, show vo.allOf = none from rfl, show vo.anyOf = none from rfl,
          show vo.oneOf = none from rfl, show vo.«not» = none from rfl, show vo.«if» = none from rfl,
          show vo.dependentSchemas = none from rfl, show vo.prefixItems = none from rfl,
          show vo.items = none from rfl, show vo.contains = none from rfl,
          show vo.additionalProperties = none from rfl, show vo.unevaluatedItems = none from rfl,
          ite_self, StepResult.bind, StepResult.map]
        rw [show evalDynamicRefStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo
            (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries))
            { valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies vo
                (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries))).isEmpty,
              errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies vo
                (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries)) } = .ok acc1 from hstepDyn]
        dsimp only
        rw [show evalPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo
            (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries)) acc1 = .ok acc2 from hstepProps]
        dsimp only
        rw [show evalPatternPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo
            (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries)) acc2 = .ok acc3 from hstepPat]
        dsimp only
        rw [show evalPropertyNamesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo
            (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries)) acc3 = .ok acc3 from hstepPn]
        dsimp only
        rw [show evalUnevaluatedPropertiesStep Registry.standardMetaschemas (evalFuel Registry.standardMetaschemas N) ctx vo
            (Value.obj (emitOptFields (V1.Schema.toValueFields o) ++ o.unknown.entries)) acc3 = .ok acc4 from hstepUnev]
        dsimp only
        have hacc4V : acc4.valid = true := hacc0V
        simp only [hacc4V, ↓reduceIte]
        rfl
  intro s hcomp
  exact hstrong (sizeOf s) s (Nat.le_refl _) hcomp

/--
**Theorem 4C-2 — JSON Schema v1 Typed-AST Meta-Schema Adequacy**:
Every well-typed `V1.Schema` whose `$dynamicRef`s use plain-name v1 anchors and whose `unknown`
extension keys start with `"x-"` is valid under the official JSON Schema v1 meta-schema in
`Registry.standardMetaschemas`.
-/
theorem v1_typed_ast_adequate (s : V1.Schema) (h : V1MetaCompliant s) :
    Validates Registry.standardMetaschemas v1MetaCtx v1SchemaTyped.toCore s.toValue := by
  rw [v1Schema_toCore_eq]
  exact v1_typed_ast_adequate_ctx s h v1MetaCtx rfl rfl rfl

/--
**Theorem 4D-3 — Official JSON Schema v1 Meta-Schema Self-Validation**:
The official JSON Schema v1 meta-schema (`https://json-schema.org/v1/2026`) validates **itself**
under `Registry.standardMetaschemas`!
-/
theorem v1_metaschema_self_validates :
    Validates Registry.standardMetaschemas v1MetaCtx
      v1SchemaTyped.toCore v1SchemaTyped.toValue :=
  v1_typed_ast_adequate v1SchemaTyped (checkV1Compliant_sound 6 _ (by decide))

/-! ### Section 5: Formal Draft 2020-12 vs JSON Schema v1 Dialect Separation Theorems -/

/-- Helper: `evalFuel` on a schema with a single unresolved `$ref` returns `.err` for every `fuel ≥ 1`. -/
private theorem evalFuel_unresolved_ref_err {reg : Registry} {ctx : EvalCtx} {refStr : String}
    {v : Value} (hcore : ctx.spec.vocabularies.core = true)
    (hnone : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = none) :
    ∀ n, evalFuel reg (n + 1) ctx (.obj { ref := some refStr }) v =
      .err s!"unresolved $ref '{refStr}' from base '{ctx.baseUri}'" := by
  intro n
  unfold evalFuel evalNode evalObjBody evalRefStep
  simp only [hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnone,
    StepResult.bind, StepResult.map]

/--
**Theorem 5A — Separation Witness 1 (`$ref` Targeting `$dynamicAnchor`)**:
On the exact same resource structure defining only `"$dynamicAnchor": "foo"` (with target
`{"type": "string"}`) and root schema `{"$ref": "#foo"}`:
- Under **Draft 2020-12**, `$ref` falls back to `$dynamicAnchor`, validating `"ok"`.
- Under **JSON Schema v1**, `$ref` NEVER resolves `$dynamicAnchor` (producing a resolution error
  with no `EvalOutcome`), so `"ok"` is NOT validated.
-/
theorem draft202012_vs_v1_ref_dynamicAnchor_separation :
    ∃ (baseUri : String) (s : Schema) (mkReg : Specification → Registry) (v : Value),
      Validates (mkReg Specification.draft202012) (singletonCtx baseUri Specification.draft202012) s v ∧
      ¬Validates (mkReg Specification.v1) (singletonCtx baseUri Specification.v1) s v := by
  let baseUri := "https://example.com/sep-ref-dyn"
  let strSch : Schema := .obj { «type» := some [.string] }
  let s : Schema := .obj { ref := some "#foo" }
  let mkRes (spec : Specification) : Resource :=
    { baseUri := baseUri
      spec := spec
      contents := .obj [("type", .str "string")]
      schema := strSch
      anchors := {}
      dynamicAnchors := ({} : Std.HashMap String AnchorTarget).insert "foo"
        ⟨JsonPointer.empty, .obj [("type", .str "string")], strSch⟩ }
  let mkReg (spec : Specification) : Registry :=
    ⟨({} : Std.HashMap String Resource).insert baseUri (mkRes spec)⟩
  refine ⟨baseUri, s, mkReg, .str "ok", ?_, ?_⟩
  · -- Draft 2020-12 resolves `#foo` to `$dynamicAnchor: "foo"` → validates `"ok"`
    have hres : (mkReg Specification.draft202012).resolveRef
        (singletonCtx baseUri Specification.draft202012).dynamicScope .draft202012 "#foo" =
        some {
          schema := strSch
          raw := .obj [("type", .str "string")]
          baseUri := baseUri
          pointer := JsonPointer.empty
          spec := Specification.draft202012
          dynamicScope := (singletonCtx baseUri Specification.draft202012).dynamicScope.push
            baseUri Specification.draft202012
        } := by
      unfold Registry.resolveRef Registry.resolveRefGeneral
      have hnh : ("#foo" == "#") = false := by decide
      have hnd : Registry.parseSimpleDefRef "#foo" = none := by decide
      have hsp : Uri.splitFragment (Uri.resolve baseUri "#foo") = (baseUri, some "foo") := by decide
      have hpd : Uri.percentDecode "foo" = "foo" := by decide
      have hns : ("foo".startsWith "/") = false := by
        rw [String.startsWith_string_eq_false_iff]; decide
      have hget : (mkReg Specification.draft202012).resources.get? baseUri =
          some (mkRes Specification.draft202012) := by
        simp [mkReg, Std.HashMap.get?_eq_getElem?]
      have hanc : (mkRes Specification.draft202012).anchors.get? "foo" = none := by
        simp [mkRes, Std.HashMap.get?_eq_getElem?]
      have hdanc : (mkRes Specification.draft202012).dynamicAnchors.get? "foo" =
          some ⟨JsonPointer.empty, .obj [("type", .str "string")], strSch⟩ := by
        simp [mkRes, Std.HashMap.get?_eq_getElem?]
      have hcur : (singletonCtx baseUri Specification.draft202012).dynamicScope.currentBaseUri = baseUri := rfl
      simp only [hnh, Bool.false_eq_true, ↓reduceIte, hnd, hcur, hsp, hget]
      split
      · cases ‹_›
      · rename_i h'; simp at h'
      · rename_i _ h'; injection h' with hf; subst hf
        simp only [hpd, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hanc, hdanc]
        rfl
    refine validates_ref_obj rfl rfl hres rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    exact validates_simple_type_obj (t := .string) trivial
  · -- JSON Schema v1 refuses to resolve `$ref: "#foo"` via `$dynamicAnchor`
    have hnone : (mkReg Specification.v1).resolveRef
        (singletonCtx baseUri Specification.v1).dynamicScope .v1 "#foo" = none := by
      unfold Registry.resolveRef Registry.resolveRefGeneral
      have hnh : ("#foo" == "#") = false := by decide
      have hnd : Registry.parseSimpleDefRef "#foo" = none := by decide
      have hsp : Uri.splitFragment (Uri.resolve baseUri "#foo") = (baseUri, some "foo") := by decide
      have hpd : Uri.percentDecode "foo" = "foo" := by decide
      have hns : ("foo".startsWith "/") = false := by
        rw [String.startsWith_string_eq_false_iff]; decide
      have hget : (mkReg Specification.v1).resources.get? baseUri = some (mkRes Specification.v1) := by
        simp [mkReg, Std.HashMap.get?_eq_getElem?]
      have hanc : (mkRes Specification.v1).anchors.get? "foo" = none := by
        simp [mkRes, Std.HashMap.get?_eq_getElem?]
      have hcur : (singletonCtx baseUri Specification.v1).dynamicScope.currentBaseUri = baseUri := rfl
      simp only [hnh, Bool.false_eq_true, ↓reduceIte, hnd, hcur, hsp, hget]
      split
      · cases ‹_›
      · rename_i h'; simp at h'
      · rename_i _ h'; injection h' with hf; subst hf
        simp only [hpd, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hanc]
        rfl
    rintro ⟨out, ⟨fuel, hfuel⟩, _⟩
    cases fuel with
    | zero => cases hfuel
    | succ k =>
      rw [evalFuel_unresolved_ref_err rfl hnone k] at hfuel
      cases hfuel

/--
**Theorem 5B — Separation Witness 2 (Unbookended `$dynamicRef` Complete Semantic Inversion)**:
Outer resource (`https://example.com/outer`) defines `"$dynamicAnchor": "node"` (`{"type": "string"}`)
and references inner resource (`https://example.com/inner`), which defines only a static
`"$anchor": "node"` (`{"type": "integer"}`) — NO bookend `"$dynamicAnchor": "node"` — and
evaluates `"$dynamicRef": "#node"`:
- Under **Draft 2020-12** (bookending required): falls back statically to `inner`'s `$anchor`
  → accepts `42` and rejects `"hello"`.
- Under **JSON Schema v1** (bookending removed): resolves dynamically to `outer`'s `$dynamicAnchor`
  → accepts `"hello"` and rejects `42`.
-/
theorem draft202012_vs_v1_dynamicRef_bookend_separation :
    ∃ (outerUri : String) (s : Schema) (mkReg : Specification → Registry) (vInt vStr : Value),
      Validates (mkReg Specification.draft202012) (singletonCtx outerUri Specification.draft202012) s vInt ∧
      ¬Validates (mkReg Specification.draft202012) (singletonCtx outerUri Specification.draft202012) s vStr ∧
      Validates (mkReg Specification.v1) (singletonCtx outerUri Specification.v1) s vStr ∧
      ¬Validates (mkReg Specification.v1) (singletonCtx outerUri Specification.v1) s vInt := by
  let outerUri := "https://example.com/outer"
  let innerUri := "https://example.com/inner"
  let strSch : Schema := .obj { «type» := some [.string] }
  let intSch : Schema := .obj { «type» := some [.integer] }
  let innerSch : Schema := .obj { dynamicRef := some "#node" }
  let outerSch : Schema := .obj { ref := some innerUri }
  let mkOuter (spec : Specification) : Resource :=
    { baseUri := outerUri
      spec := spec
      contents := .obj [("$ref", .str innerUri)]
      schema := outerSch
      anchors := {}
      dynamicAnchors := ({} : Std.HashMap String AnchorTarget).insert "node"
        ⟨JsonPointer.empty, .obj [("type", .str "string")], strSch⟩ }
  let mkInner (spec : Specification) : Resource :=
    { baseUri := innerUri
      spec := spec
      contents := .obj [("$dynamicRef", .str "#node")]
      schema := innerSch
      anchors := ({} : Std.HashMap String AnchorTarget).insert "node"
        ⟨JsonPointer.empty, .obj [("type", .str "integer")], intSch⟩
      dynamicAnchors := {} }
  let mkReg (spec : Specification) : Registry :=
    ⟨(({} : Std.HashMap String Resource).insert outerUri (mkOuter spec)).insert innerUri (mkInner spec)⟩
  have hgetInner : ∀ spec, (mkReg spec).resources.get? innerUri = some (mkInner spec) := fun spec => by
    simp [mkReg, Std.HashMap.get?_eq_getElem?]
  have hgetOuter : ∀ spec, (mkReg spec).resources.get? outerUri = some (mkOuter spec) := fun spec => by
    have hne : (innerUri == outerUri) = false := by decide
    simp only [mkReg, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  have hresRefOuter : ∀ spec,
      (mkReg spec).resolveRef (singletonCtx outerUri spec).dynamicScope spec.dialect innerUri =
      some {
        schema := innerSch
        raw := .obj [("$dynamicRef", .str "#node")]
        baseUri := innerUri
        pointer := JsonPointer.empty
        spec := spec
        dynamicScope := ⟨[⟨outerUri, spec⟩, ⟨innerUri, spec⟩]⟩
      } := fun spec => by
    unfold Registry.resolveRef Registry.resolveRefGeneral
    have hnh : (innerUri == "#") = false := by decide
    have hnd : Registry.parseSimpleDefRef innerUri = none := by decide
    have hsp : Uri.splitFragment (Uri.resolve outerUri innerUri) = (innerUri, none) := by decide
    have hcur : (singletonCtx outerUri spec).dynamicScope.currentBaseUri = outerUri := rfl
    have hpush : (singletonCtx outerUri spec).dynamicScope.push innerUri spec =
        ⟨[⟨outerUri, spec⟩, ⟨innerUri, spec⟩]⟩ := by
      have hne : (outerUri == innerUri) = false := by decide
      simp [singletonCtx, DynamicScope.singleton, DynamicScope.push, hne]
    simp only [hnh, Bool.false_eq_true, ↓reduceIte, hnd, hcur, hsp, hgetInner spec]
    show some (ResolvedTarget.mk innerSch (.obj [("$dynamicRef", .str "#node")]) innerUri
      JsonPointer.empty spec ((singletonCtx outerUri spec).dynamicScope.push innerUri spec)) = _
    rw [hpush]
  let sc2020 : DynamicScope := ⟨[⟨outerUri, Specification.draft202012⟩, ⟨innerUri, Specification.draft202012⟩]⟩
  let scV1 : DynamicScope := ⟨[⟨outerUri, Specification.v1⟩, ⟨innerUri, Specification.v1⟩]⟩
  have hdyn2020 : (mkReg Specification.draft202012).resolveDynamicRef sc2020 .draft202012 "#node" =
      some {
        schema := intSch
        raw := .obj [("type", .str "integer")]
        baseUri := innerUri
        pointer := JsonPointer.empty
        spec := Specification.draft202012
        dynamicScope := sc2020.push innerUri Specification.draft202012
      } := by
    unfold Registry.resolveDynamicRef
    have hcur : sc2020.currentBaseUri = innerUri := rfl
    have hsp : Uri.splitFragment (Uri.resolve innerUri "#node") = (innerUri, some "node") := by decide
    have hpd : Uri.percentDecode "node" = "node" := by decide
    have hpn : Uri.isPlainNameFragment "node" = true := by decide
    have hnocont : (mkInner Specification.draft202012).dynamicAnchors.contains "node" = false := by
      simp [mkInner]
    simp only [hcur, hsp, hpd, hpn, hgetInner, hnocont, Bool.false_eq_true, ↓reduceIte]
    unfold Registry.resolveRef Registry.resolveRefGeneral
    have hnh : ("#node" == "#") = false := by decide
    have hnd : Registry.parseSimpleDefRef "#node" = none := by decide
    have hns : ("node".startsWith "/") = false := by
      rw [String.startsWith_string_eq_false_iff]; decide
    have hanc : (mkInner Specification.draft202012).anchors.get? "node" =
        some ⟨JsonPointer.empty, .obj [("type", .str "integer")], intSch⟩ := by
      simp [mkInner, Std.HashMap.get?_eq_getElem?]
    simp only [hnh, Bool.false_eq_true, ↓reduceIte, hnd, hcur, hsp, hgetInner]
    split
    · cases ‹_›
    · rename_i h'; simp at h'
    · rename_i _ h'; injection h' with hf; subst hf
      simp only [hpd, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hanc]
      rfl
  have hdynV1 : (mkReg Specification.v1).resolveDynamicRef scV1 .v1 "#node" =
      some {
        schema := strSch
        raw := .obj [("type", .str "string")]
        baseUri := outerUri
        pointer := JsonPointer.empty
        spec := Specification.v1
        dynamicScope := scV1.push outerUri Specification.v1
      } := by
    unfold Registry.resolveDynamicRef
    have hst : ("#node".startsWith "#") = true := by
      rw [String.startsWith_string_iff]; exact ⟨"node".toList, rfl⟩
    have hdrop1 : ("#node".drop 1).toString = "node" := by
      have h1 : ("#node".drop 1).toString = ("#node".toSlice.drop 1).copy := by
        simp [String.drop_toSlice]
      rw [h1]
      apply String.toList_injective
      rw [String.Slice.toList_copy_drop, String.copy_toSlice]
      rfl
    have hdrop : Uri.percentDecode ("#node".drop 1).toString = "node" := by
      rw [hdrop1]; decide
    have hdanc : (mkOuter Specification.v1).dynamicAnchors.get? "node" =
        some ⟨JsonPointer.empty, .obj [("type", .str "string")], strSch⟩ := by
      simp [mkOuter, Std.HashMap.get?_eq_getElem?]
    have hfind : Registry.findOutermostDynamicAnchor (mkReg Specification.v1) scV1.frames "node" =
        some (mkOuter Specification.v1, ⟨JsonPointer.empty, .obj [("type", .str "string")], strSch⟩) :=
      findOutermost_cons_some (hgetOuter Specification.v1) hdanc
    simp only [hst, ↓reduceIte, hdrop, hfind]
    rfl
  refine ⟨outerUri, outerSch, mkReg, .num (Decimal.ofInt 42), .str "hello", ?_, ?_, ?_, ?_⟩
  · -- 1. Draft 2020-12 accepts 42
    refine validates_ref_obj rfl rfl (hresRefOuter Specification.draft202012) rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    refine validates_dynRef_obj rfl hdyn2020 ?_
    exact validates_simple_type_obj (t := .integer) (decimal_nat_isInteger 42)
  · -- 2. Draft 2020-12 rejects "hello"
    have hfalse : ∃ out, EvaluatesTo (mkReg Specification.draft202012)
        (singletonCtx outerUri Specification.draft202012) outerSch (.str "hello") out ∧ out.valid = false := by
      let ctxOuter := singletonCtx outerUri Specification.draft202012
      let ctxInner := ctxOuter.fromResolved {
        schema := innerSch, raw := .obj [("$dynamicRef", .str "#node")], baseUri := innerUri,
        pointer := JsonPointer.empty, spec := Specification.draft202012, dynamicScope := sc2020 }
      let ctxLeaf := ctxInner.fromResolved {
        schema := intSch, raw := .obj [("type", .str "integer")], baseUri := innerUri,
        pointer := JsonPointer.empty, spec := Specification.draft202012,
        dynamicScope := sc2020.push innerUri Specification.draft202012 }
      let es1 := collectValidationErrors ctxLeaf.instanceLocation ctxLeaf.schemaLocation
        Specification.draft202012.vocabularies { «type» := some [.integer] } (.str "hello")
      have hvF1 : evalValidationB ctxLeaf.spec.vocabularies
          { «type» := some [.integer] } (.str "hello") = false := by
        unfold evalValidationB; rfl
      have hf1 : evalFuel (mkReg Specification.draft202012) 1 ctxLeaf intSch (.str "hello") =
          .ok (EvalOutcome.fail es1) := by
        unfold evalFuel evalNode evalObjBody
        simp only [intSch, collectValidationErrors_isEmpty_iff, hvF1,
          evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
          evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
          evalUnevaluatedPropertiesStep, Bool.false_eq_true, ↓reduceIte, ite_self, StepResult.bind, StepResult.map]
        rfl
      have hvT2 : evalValidationB ctxInner.spec.vocabularies
          { dynamicRef := some "#node" } (.str "hello") = true := by
        unfold evalValidationB; rfl
      have hcore2 : ctxInner.spec.vocabularies.core = true := rfl
      let es2 := collectValidationErrors ctxInner.instanceLocation ctxInner.schemaLocation
        ctxInner.spec.vocabularies { dynamicRef := some "#node" } (.str "hello") ++ es1
      have hf2 : evalFuel (mkReg Specification.draft202012) 2 ctxInner innerSch (.str "hello") =
          .ok (EvalOutcome.fail es2) := by
        unfold evalFuel evalNode evalObjBody evalDynamicRefStep
        simp only [innerSch, collectValidationErrors_isEmpty_iff, hvT2, hcore2,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          evalRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
          evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
          evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
        have hdyn' : (mkReg Specification.draft202012).resolveDynamicRef ctxInner.dynamicScope
            ctxInner.spec.dialect "#node" = _ := hdyn2020
        rw [hdyn']; dsimp only
        rw [show evalFuel (mkReg Specification.draft202012) 1 (ctxInner.fromResolved _) intSch (.str "hello") =
            .ok (EvalOutcome.fail es1) from hf1]
        rfl
      have hvT3 : evalValidationB (singletonCtx outerUri Specification.draft202012).spec.vocabularies
          { ref := some innerUri } (.str "hello") = true := by
        unfold evalValidationB; rfl
      have hcore3 : (singletonCtx outerUri Specification.draft202012).spec.vocabularies.core = true := rfl
      have hdial3 : (singletonCtx outerUri Specification.draft202012).spec.dialect = Specification.draft202012.dialect := rfl
      let es3 := collectValidationErrors ctxOuter.instanceLocation ctxOuter.schemaLocation
        ctxOuter.spec.vocabularies { ref := some innerUri } (.str "hello") ++ es2
      refine ⟨EvalOutcome.fail es3, ⟨3, ?_⟩, rfl⟩
      unfold evalFuel evalNode evalObjBody evalRefStep
      simp only [outerSch, collectValidationErrors_isEmpty_iff, hvT3, hcore3, hdial3,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
        evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
        evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
        evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
        evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
      rw [hresRefOuter Specification.draft202012]; dsimp only
      rw [show evalFuel (mkReg Specification.draft202012) 2 (ctxOuter.fromResolved _) innerSch (.str "hello") =
          .ok (EvalOutcome.fail es2) from hf2]
      rfl
    rintro ⟨out1, h1, hv1⟩
    rcases hfalse with ⟨out2, h2, hv2⟩
    have heq := evaluatesTo_det h1 h2
    rw [heq, hv2] at hv1; cases hv1
  · -- 3. JSON Schema v1 accepts "hello"
    refine validates_ref_obj rfl rfl (hresRefOuter Specification.v1) rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    refine validates_dynRef_obj rfl hdynV1 ?_
    exact validates_simple_type_obj (t := .string) trivial
  · -- 4. JSON Schema v1 rejects 42
    have hfalse : ∃ out, EvaluatesTo (mkReg Specification.v1)
        (singletonCtx outerUri Specification.v1) outerSch (.num (Decimal.ofInt 42)) out ∧ out.valid = false := by
      let ctxOuter := singletonCtx outerUri Specification.v1
      let ctxInner := ctxOuter.fromResolved {
        schema := innerSch, raw := .obj [("$dynamicRef", .str "#node")], baseUri := innerUri,
        pointer := JsonPointer.empty, spec := Specification.v1, dynamicScope := scV1 }
      let ctxLeaf := ctxInner.fromResolved {
        schema := strSch, raw := .obj [("type", .str "string")], baseUri := outerUri,
        pointer := JsonPointer.empty, spec := Specification.v1,
        dynamicScope := scV1.push outerUri Specification.v1 }
      let es1 := collectValidationErrors ctxLeaf.instanceLocation ctxLeaf.schemaLocation
        Specification.v1.vocabularies { «type» := some [.string] } (.num (Decimal.ofInt 42))
      have hvF1 : evalValidationB ctxLeaf.spec.vocabularies
          { «type» := some [.string] } (.num (Decimal.ofInt 42)) = false := by
        unfold evalValidationB; rfl
      have hf1 : evalFuel (mkReg Specification.v1) 1 ctxLeaf strSch (.num (Decimal.ofInt 42)) =
          .ok (EvalOutcome.fail es1) := by
        unfold evalFuel evalNode evalObjBody
        simp only [strSch, collectValidationErrors_isEmpty_iff, hvF1,
          evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
          evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
          evalUnevaluatedPropertiesStep, Bool.false_eq_true, ↓reduceIte, ite_self, StepResult.bind, StepResult.map]
        rfl
      have hvT2 : evalValidationB ctxInner.spec.vocabularies
          { dynamicRef := some "#node" } (.num (Decimal.ofInt 42)) = true := by
        unfold evalValidationB; rfl
      have hcore2 : ctxInner.spec.vocabularies.core = true := rfl
      let es2 := collectValidationErrors ctxInner.instanceLocation ctxInner.schemaLocation
        ctxInner.spec.vocabularies { dynamicRef := some "#node" } (.num (Decimal.ofInt 42)) ++ es1
      have hf2 : evalFuel (mkReg Specification.v1) 2 ctxInner innerSch (.num (Decimal.ofInt 42)) =
          .ok (EvalOutcome.fail es2) := by
        unfold evalFuel evalNode evalObjBody evalDynamicRefStep
        simp only [innerSch, collectValidationErrors_isEmpty_iff, hvT2, hcore2,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          evalRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
          evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
          evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
          evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
          evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
        have hdyn' : (mkReg Specification.v1).resolveDynamicRef ctxInner.dynamicScope
            ctxInner.spec.dialect "#node" = _ := hdynV1
        rw [hdyn']; dsimp only
        rw [show evalFuel (mkReg Specification.v1) 1 (ctxInner.fromResolved _) strSch (.num (Decimal.ofInt 42)) =
            .ok (EvalOutcome.fail es1) from hf1]
        rfl
      have hvT3 : evalValidationB (singletonCtx outerUri Specification.v1).spec.vocabularies
          { ref := some innerUri } (.num (Decimal.ofInt 42)) = true := by
        unfold evalValidationB; rfl
      have hcore3 : (singletonCtx outerUri Specification.v1).spec.vocabularies.core = true := rfl
      have hdial3 : (singletonCtx outerUri Specification.v1).spec.dialect = Specification.v1.dialect := rfl
      let es3 := collectValidationErrors ctxOuter.instanceLocation ctxOuter.schemaLocation
        ctxOuter.spec.vocabularies { ref := some innerUri } (.num (Decimal.ofInt 42)) ++ es2
      refine ⟨EvalOutcome.fail es3, ⟨3, ?_⟩, rfl⟩
      unfold evalFuel evalNode evalObjBody evalRefStep
      simp only [outerSch, collectValidationErrors_isEmpty_iff, hvT3, hcore3, hdial3,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
        evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
        evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
        evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
        evalUnevaluatedPropertiesStep, ite_self, StepResult.bind, StepResult.map]
      rw [hresRefOuter Specification.v1]; dsimp only
      rw [show evalFuel (mkReg Specification.v1) 2 (ctxOuter.fromResolved _) innerSch (.num (Decimal.ofInt 42)) =
          .ok (EvalOutcome.fail es2) from hf2]
      rfl
    rintro ⟨out1, h1, hv1⟩
    rcases hfalse with ⟨out2, h2, hv2⟩
    have heq := evaluatesTo_det h1 h2
    rw [heq, hv2] at hv1; cases hv1

/--
**Theorem 5C — Separation Witness 3 (Custom Meta-Schema `$vocabulary` Support vs Removal)**:
Given a custom meta-schema enabling only Core (omitting the Validation vocabulary per Draft
2020-12 §8.1.2) and a schema `{"$schema": customMetaUri, "type": "string"}` evaluated on `42`:
- Under **Draft 2020-12**, `Registry.resolveSpecification` honors `$vocabulary` (disabling
  `validation`), so `42` is **accepted** (`Validates`).
- Under **JSON Schema v1**, `$vocabulary` is removed (`validation` stays enabled), so `42` is
  **rejected** (`¬Validates`).
-/
theorem draft202012_vs_v1_vocabulary_separation :
    ∃ (metaUri : String) (s : Schema) (mkReg : Specification → Registry) (v : Value),
      let spec2020 := (mkReg Specification.draft202012).resolveSpecification Specification.draft202012 (some metaUri)
      let specV1 := (mkReg Specification.v1).resolveSpecification Specification.v1 (some metaUri)
      spec2020.vocabularies.validation = false ∧
      specV1.vocabularies.validation = true ∧
      Validates (mkReg Specification.draft202012) (singletonCtx "" spec2020) s v ∧
      ¬Validates (mkReg Specification.v1) (singletonCtx "" specV1) s v := by
  let metaUri := "https://example.com/custom-no-validation-meta"
  let metaSch : Schema := .obj {
    vocabulary := some [
      ("https://json-schema.org/draft/2020-12/vocab/core", true)
    ]
  }
  let mkMeta (spec : Specification) : Resource :=
    { baseUri := metaUri
      spec := spec
      contents := .obj []
      schema := metaSch }
  let mkReg (spec : Specification) : Registry :=
    ⟨({} : Std.HashMap String Resource).insert metaUri (mkMeta spec)⟩
  let s : Schema := .obj { schemaUri := some metaUri, «type» := some [.string] }
  let v : Value := .num (Decimal.ofInt 42)
  have hends : (metaUri.endsWith "#") = false := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff, String.copy_toSlice]
    decide
  have hstd : Dialect.fromStandardUri? metaUri = none := by
    unfold Dialect.fromStandardUri? Dialect.normalizeSchemaUri
    simp only [hends, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hstrip : Uri.stripFragment metaUri = metaUri := by decide
  have hspec2020 : (mkReg Specification.draft202012).resolveSpecification Specification.draft202012 (some metaUri) =
      { dialect := .draft202012
        vocabularies := Vocabularies.fromVocabularyMap [
          ("https://json-schema.org/draft/2020-12/vocab/core", true)
        ] } := by
    unfold Registry.resolveSpecification
    have hget : (mkReg Specification.draft202012).resources.get? metaUri =
        some (mkMeta Specification.draft202012) := by
      simp [mkReg, Std.HashMap.get?_eq_getElem?]
    simp only [hstd, hstrip, hget]
    rfl
  have hspecV1 : (mkReg Specification.v1).resolveSpecification Specification.v1 (some metaUri) =
      Specification.v1 := by
    unfold Registry.resolveSpecification
    have hget : (mkReg Specification.v1).resources.get? metaUri = some (mkMeta Specification.v1) := by
      simp [mkReg, Std.HashMap.get?_eq_getElem?]
    simp only [hstd, hstrip, hget]
    rfl
  have hvFalse : ((mkReg Specification.draft202012).resolveSpecification Specification.draft202012 (some metaUri)).vocabularies.validation = false := by
    rw [hspec2020]; decide
  have hvTrue : ((mkReg Specification.v1).resolveSpecification Specification.v1 (some metaUri)).vocabularies.validation = true := by
    rw [hspecV1]; rfl
  refine ⟨metaUri, s, mkReg, v, hvFalse, hvTrue, ?_, ?_⟩
  · -- Draft 2020-12: validation disabled → accepts 42
    refine validates_pure_obj ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    unfold evalValidationB
    simp [singletonCtx, hvFalse]
  · -- JSON Schema v1: validation enabled → rejects 42
    have hfalse : ∃ out, EvaluatesTo (mkReg Specification.v1)
        (singletonCtx "" ((mkReg Specification.v1).resolveSpecification Specification.v1 (some metaUri)))
        s v out ∧ out.valid = false := by
      rw [hspecV1]
      let es := collectValidationErrors (singletonCtx "" Specification.v1).instanceLocation
        (singletonCtx "" Specification.v1).schemaLocation
        Specification.v1.vocabularies { schemaUri := some metaUri, «type» := some [.string] } v
      have hvF : evalValidationB (singletonCtx "" Specification.v1).spec.vocabularies
          { schemaUri := some metaUri, «type» := some [.string] } v = false := by
        unfold evalValidationB; rfl
      refine ⟨EvalOutcome.fail es, ⟨1, ?_⟩, rfl⟩
      unfold evalFuel evalNode evalObjBody
      simp only [s, collectValidationErrors_isEmpty_iff, hvF,
        evalRefStep, evalDynamicRefStep, evalAllOfStep, evalAnyOfStep, evalOneOfStep,
        evalNotStep, evalIfThenElseStep, evalDependentSchemasStep, evalPrefixItemsStep,
        evalItemsStep, evalContainsStep, evalPropertiesStep, evalPatternPropertiesStep,
        evalAdditionalPropertiesStep, evalPropertyNamesStep, evalUnevaluatedItemsStep,
        evalUnevaluatedPropertiesStep, Bool.false_eq_true, ↓reduceIte, ite_self, StepResult.bind, StepResult.map]
      rfl
    rintro ⟨out1, h1, hv1⟩
    rcases hfalse with ⟨out2, h2, hv2⟩
    have heq := evaluatesTo_det h1 h2
    rw [heq, hv2] at hv1; cases hv1

end Jsonschema.Spec
