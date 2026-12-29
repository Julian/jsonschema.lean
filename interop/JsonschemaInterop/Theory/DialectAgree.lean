module

public import Jsonschema.Spec.Properties

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Generalized Draft 2020-12 / JSON Schema v1 Dialect Agreement (Including Recursive & Cross-Resource `$ref`)

Generalizes `draft202012_iff_v1_of_selfContained` from ref-free schemas to **arbitrary schemas
using local `#`, `#/$defs/...`, `$anchor`, recursive, and cross-resource URI `$ref`s** (as well as
`unevaluatedProperties` and `unevaluatedItems`), as long as no reachable resource uses `$dynamicRef`,
`$dynamicAnchor` fallback, or embedded `$id`+`$schema` vocabulary switches.
-/

mutual
/-- Returns `true` iff `s` and all its subschemas contain no `$dynamicRef` keyword
(arbitrary `$ref`s — including local `#`, `#/$defs/...`, `$anchor`, recursive, and cross-resource
URI `$ref`s — as well as `unevaluatedProperties`/`unevaluatedItems` are allowed!). -/
def noDynamicRef : Schema → Bool
  | .bool _ => true
  | .obj o => objNoDynamicRef o

/-- Structural check that a `SchemaObj` contains no `$dynamicRef`. -/
def objNoDynamicRef : SchemaObj → Bool
  | { dynamicRef, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    dynamicRef.isNone &&
    optListNDR allOf && optListNDR anyOf && optListNDR oneOf &&
    optNDR «not» && optNDR «if» && optNDR «then» && optNDR «else» &&
    optAssocNDR dependentSchemas &&
    optListNDR prefixItems && optNDR items && optNDR contains &&
    optAssocNDR properties && optAssocNDR patternProperties &&
    optNDR additionalProperties && optNDR propertyNames &&
    optNDR unevaluatedItems && optNDR unevaluatedProperties

/-- Lift `noDynamicRef` to `Option Schema`. -/
def optNDR : Option Schema → Bool
  | none => true
  | some s => noDynamicRef s

/-- Lift `noDynamicRef` to `List Schema`. -/
def listNDR : List Schema → Bool
  | [] => true
  | s :: rest => noDynamicRef s && listNDR rest

/-- Lift `noDynamicRef` to `Option (List Schema)`. -/
def optListNDR : Option (List Schema) → Bool
  | none => true
  | some xs => listNDR xs

/-- Lift `noDynamicRef` to `List (String × Schema)`. -/
def assocNDR : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => noDynamicRef s && assocNDR rest

/-- Lift `noDynamicRef` to `Option (List (String × Schema))`. -/
def optAssocNDR : Option (List (String × Schema)) → Bool
  | none => true
  | some xs => assocNDR xs
end

private theorem noDynamicRef_obj_unfold (o : SchemaObj) :
    noDynamicRef (.obj o) =
      (o.dynamicRef.isNone &&
       optListNDR o.allOf && optListNDR o.anyOf && optListNDR o.oneOf &&
       optNDR o.«not» && optNDR o.«if» && optNDR o.«then» && optNDR o.«else» &&
       optAssocNDR o.dependentSchemas &&
       optListNDR o.prefixItems && optNDR o.items && optNDR o.contains &&
       optAssocNDR o.properties && optAssocNDR o.patternProperties &&
       optNDR o.additionalProperties && optNDR o.propertyNames &&
       optNDR o.unevaluatedItems && optNDR o.unevaluatedProperties) := by
  cases o; rfl

private theorem listNDR_mem {ss : List Schema} (h : listNDR ss = true) {s : Schema} (hm : s ∈ ss) :
    noDynamicRef s = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    simp only [listNDR, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem assocNDR_mem {ps : List (String × Schema)} (h : assocNDR ps = true)
    {k : String} {s : Schema} (hm : (k, s) ∈ ps) : noDynamicRef s = true := by
  induction ps with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    simp only [assocNDR, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem optNDS_some (s : Schema) : optNDS (some s) = noDialectSwitch s := by
  rw [optNDS.eq_def]

private theorem optListNDS_some (xs : List Schema) : optListNDS (some xs) = listNDS xs := by
  rw [optListNDS.eq_def]

private theorem optAssocNDS_some (xs : List (String × Schema)) : optAssocNDS (some xs) = assocNDS xs := by
  rw [optAssocNDS.eq_def]

private theorem noSubDialectSwitch_obj_unfold (o : SchemaObj) :
    noSubDialectSwitch (.obj o) =
      (optListNDS o.allOf && optListNDS o.anyOf && optListNDS o.oneOf &&
       optNDS o.«not» && optNDS o.«if» && optNDS o.«then» && optNDS o.«else» &&
       optAssocNDS o.dependentSchemas && optListNDS o.prefixItems &&
       optNDS o.items && optNDS o.contains &&
       optAssocNDS o.properties && optAssocNDS o.patternProperties &&
       optNDS o.additionalProperties && optNDS o.propertyNames &&
       optNDS o.unevaluatedItems && optNDS o.unevaluatedProperties) := by
  rw [noSubDialectSwitch, objNoSubDialectSwitch_unfold]

/-- Context agreement predicate for dialect-independent evaluation (identical instance location,
base URI, schema pointer, active vocabularies, and dynamic scope current base URI). -/
def DialectAgreeCtx (c1 c2 : EvalCtx) : Prop :=
  c1.instanceLocation = c2.instanceLocation ∧
  c1.baseUri = c2.baseUri ∧
  c1.schemaPointer = c2.schemaPointer ∧
  c1.spec.vocabularies = c2.spec.vocabularies ∧
  c1.dynamicScope.currentBaseUri = c2.dynamicScope.currentBaseUri

/-- Pointwise agreement between two resolved `$ref` targets across dialects.
Defined as an `inductive` relation so `whnf` never unfolds `$ref` resolution inside `RefTargetsAgree`. -/
inductive RefTargetsAgree : Option ResolvedTarget → Option ResolvedTarget → Prop
  | none : RefTargetsAgree none none
  | some (t1 t2 : ResolvedTarget) :
      t1.schema = t2.schema →
      t1.baseUri = t2.baseUri →
      t1.pointer = t2.pointer →
      t1.spec.vocabularies = t2.spec.vocabularies →
      t1.dynamicScope.currentBaseUri = t2.dynamicScope.currentBaseUri →
      noDynamicRef t1.schema = true →
      noSubDialectSwitch t1.schema = true →
      RefTargetsAgree (some t1) (some t2)

/-- Predicate asserting that two registries `reg1` and `reg2` (e.g. one Draft 2020-12 and one
JSON Schema v1) agree on every `$ref` resolution from matching `currentBaseUri`s, producing the
same target schema, base URI, pointer, matching vocabularies, and preserving `noDynamicRef` and
`noSubDialectSwitch`. -/
def RefDialectAgree (reg1 reg2 : Registry) : Prop :=
  ∀ (sc1 sc2 : DynamicScope) (d1 d2 : Dialect) (refStr : String),
    sc1.currentBaseUri = sc2.currentBaseUri →
    RefTargetsAgree (reg1.resolveRef sc1 d1 refStr) (reg2.resolveRef sc2 d2 refStr)

private theorem enterSubschema_preserves_agree (reg1 reg2 : Registry) {c1 c2 : EvalCtx}
    (hctx : DialectAgreeCtx c1 c2) (kws : List String) {sub : Schema}
    (hnd : noDialectSwitch sub = true) :
    DialectAgreeCtx (c1.enterSubschema reg1 kws sub) (c2.enterSubschema reg2 kws sub) := by
  rcases hctx with ⟨hloc, hbase, hptr, hvoc, hcur⟩
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => exact ⟨hloc, hbase, by simp [hptr], hvoc, hcur⟩
  | obj o =>
    rw [noDialectSwitch.eq_def] at hnd
    have ⟨hid_sc, _⟩ := (Bool.and_eq_true _ _).mp hnd
    dsimp only
    cases hid : o.id with
    | none => exact ⟨hloc, hbase, by simp [hptr], hvoc, hcur⟩
    | some idStr =>
      dsimp only
      by_cases hemp : (Url.RFC3986.stripFragment idStr).isEmpty = true
      · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hloc, hbase, by simp [hptr], hvoc, hcur⟩
      · simp only [hid] at hid_sc
        have hscNone : o.schemaUri = none := by
          cases hs : o.schemaUri with
          | none => rfl
          | some _ => simp [hs] at hid_sc
        simp only [hemp, Bool.not_false, ↓reduceIte, hscNone, Registry.resolveSpecification,
          DialectAgreeCtx, DynamicScope.currentBaseUri_push, hloc, hbase, hvoc, and_self]

private theorem withInstanceLoc_preserves_agree {c1 c2 : EvalCtx}
    (hctx : DialectAgreeCtx c1 c2) (loc : JsonPointer) :
    DialectAgreeCtx (c1.withInstanceLoc loc) (c2.withInstanceLoc loc) :=
  ⟨rfl, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩

private theorem foldStep_congr {α β : Type} {f1 f2 : α → β → StepResult α}
    (xs : List β) (init : α)
    (hf : ∀ st x, x ∈ xs → f1 st x = f2 st x) :
    foldStep f1 init xs = foldStep f2 init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [foldStep, hf init x List.mem_cons_self]
    cases f2 init x with
    | outOfFuel | err _ => rfl
    | ok mid => exact ih mid (fun st y hy => hf st y (List.mem_cons_of_mem _ hy))

private theorem foldStepIdx_congr {α β : Type} {f1 f2 : α → Nat → β → StepResult α}
    (xs : List β) (idx : Nat) (init : α)
    (hf : ∀ st i x, x ∈ xs → f1 st i x = f2 st i x) :
    foldStepIdx f1 idx init xs = foldStepIdx f2 idx init xs := by
  induction xs generalizing idx init with
  | nil => rfl
  | cons x rest ih =>
    simp only [foldStepIdx, hf init idx x List.mem_cons_self]
    cases f2 init idx x with
    | outOfFuel | err _ => rfl
    | ok mid => exact ih (idx + 1) mid (fun st i y hy => hf st i y (List.mem_cons_of_mem _ hy))

private theorem step_bind_congr {α β : Type} {r1 r2 : StepResult α}
    {f1 f2 : α → StepResult β} (hr : r1 = r2) (hf : ∀ a, f1 a = f2 a) :
    r1.bind f1 = r2.bind f2 := by
  rw [hr]; congr 1; funext a; exact hf a

/-- Abstract oracle equality invariant for single-node dialect agreement. -/
abbrev OracleAgree (r1 r2 : EvalOracle) : Prop :=
  ∀ c1 c2 s v, DialectAgreeCtx c1 c2 → noDynamicRef s = true → noSubDialectSwitch s = true →
    r1 c1 s v = r2 c2 s v

private theorem evalNode_dialect_irrel (reg1 reg2 : Registry) (hagree : RefDialectAgree reg1 reg2)
    (r1 r2 : EvalOracle) (hrec : OracleAgree r1 r2)
    (c1 c2 : EvalCtx) (s : Schema) (v : Value)
    (hctx : DialectAgreeCtx c1 c2)
    (hndr : noDynamicRef s = true) (hnds : noSubDialectSwitch s = true) :
    evalNode reg1 r1 c1 s v = evalNode reg2 r2 c2 s v := by
  have hloc := hctx.1
  have hbase := hctx.2.1
  have hptr := hctx.2.2.1
  have hvoc := hctx.2.2.2.1
  have hcur := hctx.2.2.2.2
  have hsloc : c1.schemaLocation = c2.schemaLocation := by
    unfold EvalCtx.schemaLocation; rw [hbase, hptr]
  cases s with
  | bool b => cases b <;> simp [evalNode, hloc, hsloc]
  | obj o =>
    rw [noDynamicRef_obj_unfold] at hndr
    rw [noSubDialectSwitch_obj_unfold] at hnds
    simp only [Bool.and_eq_true] at hndr hnds
    rcases hndr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdref, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩, hth⟩, hel⟩, hdep⟩, hpre⟩, hit⟩, hcont⟩, hprop⟩, hpat⟩, hadd⟩, hpn⟩, hui⟩, hup⟩
    rcases hnds with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallN, hanyN⟩, honeN⟩, hnotN⟩, hifN⟩, hthN⟩, helN⟩, hdepN⟩, hpreN⟩, hitN⟩, hcontN⟩, hpropN⟩, hpatN⟩, haddN⟩, hpnN⟩, huiN⟩, hupN⟩
    have hsub : ∀ kws sub val loc, noDynamicRef sub = true → noDialectSwitch sub = true →
        r1 ((c1.enterSubschema reg1 kws sub).withInstanceLoc loc) sub val =
        r2 ((c2.enterSubschema reg2 kws sub).withInstanceLoc loc) sub val := fun kws sub val loc h1 h2 =>
      hrec _ _ sub val (withInstanceLoc_preserves_agree (enterSubschema_preserves_agree reg1 reg2 hctx kws h2) loc)
        h1 (noDialectSwitch_imp_noSub sub h2)
    have hsubSame : ∀ kws sub val, noDynamicRef sub = true → noDialectSwitch sub = true →
        r1 (c1.enterSubschema reg1 kws sub) sub val =
        r2 (c2.enterSubschema reg2 kws sub) sub val := fun kws sub val h1 h2 =>
      hrec _ _ sub val (enterSubschema_preserves_agree reg1 reg2 hctx kws h2)
        h1 (noDialectSwitch_imp_noSub sub h2)
    have hmeta : collectDirectAnnotations c1 o v = collectDirectAnnotations c2 o v := by
      unfold collectDirectAnnotations; rw [hvoc, hloc, hsloc]
    have hbody : evalObjBody reg1 r1 c1 o v = evalObjBody reg2 r2 c2 o v := by
      unfold evalObjBody
      have hvalE : collectValidationErrors c1.instanceLocation c1.schemaLocation c1.spec.vocabularies o v =
          collectValidationErrors c2.instanceLocation c2.schemaLocation c2.spec.vocabularies o v := by
        rw [hloc, hsloc, hvoc]
      rw [hvalE]
      refine step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ =>
        step_bind_congr ?_ fun _ => ?_
      · -- 1. $ref
        unfold evalRefStep; rw [hvoc, hbase]
        split
        · rfl
        · cases o.ref with
          | none => rfl
          | some refStr =>
            dsimp only
            have hr := hagree c1.dynamicScope c2.dynamicScope c1.spec.dialect c2.spec.dialect refStr hcur
            cases h1 : reg1.resolveRef c1.dynamicScope c1.spec.dialect refStr with
            | none =>
              cases h2 : reg2.resolveRef c2.dynamicScope c2.spec.dialect refStr with
              | none => rfl
              | some _ => rw [h1, h2] at hr; cases hr
            | some t1 =>
              cases h2 : reg2.resolveRef c2.dynamicScope c2.spec.dialect refStr with
              | none => rw [h1, h2] at hr; cases hr
              | some t2 =>
                rw [h1, h2] at hr
                cases hr with
                | some _ _ ht_s ht_b ht_p ht_v ht_c ht_nd ht_ns =>
                  dsimp only; congr 1; rw [ht_s]
                  exact hrec _ _ _ v ⟨hloc, ht_b, ht_p, ht_v, ht_c⟩ (ht_s ▸ ht_nd) (ht_s ▸ ht_ns)
      · -- 2. $dynamicRef
        unfold evalDynamicRefStep; rw [hvoc]
        cases h : o.dynamicRef with
        | none => split <;> rfl
        | some _ => simp [h] at hdref
      · -- 3. allOf
        unfold evalAllOfStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.allOf with
          | none => rfl
          | some subs =>
            dsimp only; rw [h] at hall hallN; rw [optListNDS_some] at hallN
            congr 1; apply foldStepIdx_congr; intro _ i sub hm
            rw [hsubSame ["allOf", toString i] sub v (listNDR_mem hall hm) (listNDS_mem hallN hm)]
      · -- 4. anyOf
        unfold evalAnyOfStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.anyOf with
          | none => rfl
          | some subs =>
            dsimp only; rw [h] at hany hanyN; rw [optListNDS_some] at hanyN
            congr 1; apply foldStepIdx_congr; intro _ i sub hm
            rw [hsubSame ["anyOf", toString i] sub v (listNDR_mem hany hm) (listNDS_mem hanyN hm)]
      · -- 5. oneOf
        unfold evalOneOfStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.oneOf with
          | none => rfl
          | some subs =>
            dsimp only; rw [h] at hone honeN; rw [optListNDS_some] at honeN
            congr 1; apply foldStepIdx_congr; intro _ i sub hm
            rw [hsubSame ["oneOf", toString i] sub v (listNDR_mem hone hm) (listNDS_mem honeN hm)]
      · -- 6. not
        unfold evalNotStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.«not» with
          | none => rfl
          | some notS =>
            dsimp only; rw [h] at hnot hnotN; rw [optNDS_some] at hnotN
            rw [hsubSame ["not"] notS v hnot hnotN]
      · -- 7. if/then/else
        unfold evalIfThenElseStep; rw [hvoc]
        split
        · rfl
        · cases h : o.«if» with
          | none => rfl
          | some ifS =>
            dsimp only; rw [h] at hif hifN; rw [optNDS_some] at hifN
            rw [hsubSame ["if"] ifS v hif hifN]
            cases r2 (c2.enterSubschema reg2 ["if"] ifS) ifS v with
            | outOfFuel | err _ => rfl
            | ok ifRes =>
              simp only [StepResult.bind]
              cases ifRes.valid with
              | true =>
                simp only [↓reduceIte]
                cases ht : o.«then» with
                | none => rfl
                | some thenS =>
                  dsimp only; rw [ht] at hth hthN; rw [optNDS_some] at hthN
                  rw [hsubSame ["then"] thenS v hth hthN]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases he : o.«else» with
                | none => rfl
                | some elseS =>
                  dsimp only; rw [he] at hel helN; rw [optNDS_some] at helN
                  rw [hsubSame ["else"] elseS v hel helN]
      · -- 8. dependentSchemas
        unfold evalDependentSchemasStep; rw [hvoc]
        split
        · rfl
        · cases h : o.dependentSchemas <;> cases v <;> try rfl
          rename_i deps fs; dsimp only
          rw [h] at hdep hdepN; rw [optAssocNDS_some] at hdepN
          congr 1; apply foldStep_congr; intro _ ⟨prop, sub⟩ hm
          split
          · rw [hsubSame ["dependentSchemas", prop] sub (.obj fs) (assocNDR_mem hdep hm) (assocNDS_mem hdepN hm)]
          · rfl
      · -- 9. prefixItems
        unfold evalPrefixItemsStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.prefixItems <;> cases v <;> try rfl
          rename_i ps xs; dsimp only
          rw [h] at hpre hpreN; rw [optListNDS_some] at hpreN
          congr 1; apply foldStepIdx_congr; intro _ i sub hm
          cases xs[i]? with
          | none => rfl
          | some item =>
            dsimp only
            rw [hsub ["prefixItems", toString i] sub item (c2.instanceLocation.pushIndex i) (listNDR_mem hpre hm) (listNDS_mem hpreN hm)]
      · -- 10. items
        unfold evalItemsStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.items <;> cases v <;> try rfl
          rename_i itemsS xs; dsimp only
          rw [h] at hit hitN; rw [optNDS_some] at hitN
          congr 1; apply foldStepIdx_congr; intro _ i item _
          rw [hsub ["items"] itemsS item (c2.instanceLocation.pushIndex i) hit hitN]
      · -- 11. contains
        unfold evalContainsStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.contains <;> cases v <;> try rfl
          rename_i contS xs; dsimp only
          rw [h] at hcont hcontN; rw [optNDS_some] at hcontN
          congr 1; apply foldStepIdx_congr; intro _ i item _
          rw [hsub ["contains"] contS item (c2.instanceLocation.pushIndex i) hcont hcontN]
      · -- 12. properties
        unfold evalPropertiesStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.properties <;> cases v <;> try rfl
          rename_i props fs; dsimp only
          rw [h] at hprop hpropN; rw [optAssocNDS_some] at hpropN
          congr 1; apply foldStep_congr; intro _ ⟨pk, sub⟩ hm
          cases Value.lookupField fs pk with
          | none => rfl
          | some val =>
            dsimp only
            rw [hsub ["properties", pk] sub val (c2.instanceLocation.push pk) (assocNDR_mem hprop hm) (assocNDS_mem hpropN hm)]
      · -- 13. patternProperties
        unfold evalPatternPropertiesStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.patternProperties <;> cases v <;> try rfl
          rename_i patProps fs; dsimp only
          rw [h] at hpat hpatN; rw [optAssocNDS_some] at hpatN
          congr 1; apply foldStep_congr; intro _ ⟨pat, sub⟩ hm
          apply foldStep_congr; intro _ ⟨pk, val⟩ _
          split
          · rw [hsub ["patternProperties", pat] sub val (c2.instanceLocation.push pk) (assocNDR_mem hpat hm) (assocNDS_mem hpatN hm)]
          · rfl
      · -- 14. additionalProperties
        unfold evalAdditionalPropertiesStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.additionalProperties <;> cases v <;> try rfl
          rename_i addS fs; dsimp only
          rw [h] at hadd haddN; rw [optNDS_some] at haddN
          congr 1; apply foldStep_congr; intro _ ⟨pk, val⟩ _
          split
          · rfl
          · rw [hsub ["additionalProperties"] addS val (c2.instanceLocation.push pk) hadd haddN]
      · -- 15. propertyNames
        unfold evalPropertyNamesStep; rw [hvoc]
        split
        · rfl
        · cases h : o.propertyNames <;> cases v <;> try rfl
          rename_i pnS fs; dsimp only
          rw [h] at hpn hpnN; rw [optNDS_some] at hpnN
          congr 1; apply foldStep_congr; intro _ ⟨pk, _⟩ _
          rw [hsubSame ["propertyNames"] pnS (.str pk) hpn hpnN]
      · -- 16. unevaluatedItems
        unfold evalUnevaluatedItemsStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.unevaluatedItems <;> cases v <;> try rfl
          rename_i uiS xs; dsimp only
          rw [h] at hui huiN; rw [optNDS_some] at huiN
          congr 1; apply foldStepIdx_congr; intro _ i item _
          split
          · rfl
          · rw [hsub ["unevaluatedItems"] uiS item (c2.instanceLocation.pushIndex i) hui huiN]
      · -- 17. unevaluatedProperties
        unfold evalUnevaluatedPropertiesStep; rw [hvoc, hloc, hsloc]
        split
        · rfl
        · cases h : o.unevaluatedProperties <;> cases v <;> try rfl
          rename_i upS fs; dsimp only
          rw [h] at hup hupN; rw [optNDS_some] at hupN
          congr 1; apply foldStep_congr; intro _ ⟨pk, val⟩ _
          split
          · rfl
          · rw [hsub ["unevaluatedProperties"] upS val (c2.instanceLocation.push pk) hup hupN]
    simp only [evalNode, hbody, hmeta]

/-- **Generalized Step-Indexed Dialect Agreement (Supports Recursive & Cross-Resource `$ref`!)**:
For any two registries satisfying `RefDialectAgree reg1 reg2`, `evalFuel` produces the *exact* same
`StepResult EvalOutcome` (validity, annotations, and errors) for any schema without `$dynamicRef`
or embedded `$id`+`$schema` switches! -/
theorem evalFuel_dialect_irrel_of_refAgree (reg1 reg2 : Registry)
    (hagree : RefDialectAgree reg1 reg2) (n : Nat) :
    OracleAgree (evalFuel reg1 n) (evalFuel reg2 n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro c1 c2 s v hctx hndr hnds
    exact evalNode_dialect_irrel reg1 reg2 hagree (evalFuel reg1 k) (evalFuel reg2 k) ih
      c1 c2 s v hctx hndr hnds

/-- **Generalized Dialect Agreement Theorem (Recursive & Cross-Resource `$ref`s)**:
Under any two registries `reg1`, `reg2` satisfying `RefDialectAgree reg1 reg2` (such as a suite of
mutually recursive or cross-resource schemas registered under Draft 2020-12 vs JSON Schema v1),
any schema `s` without `$dynamicRef` or embedded `$id`+`$schema` switches validates the exact same
JSON instances in both dialects! -/
theorem validates_dialect_irrel_of_refAgree {reg1 reg2 : Registry}
    (hagree : RefDialectAgree reg1 reg2)
    {c1 c2 : EvalCtx} (s : Schema) (v : Value)
    (hctx : DialectAgreeCtx c1 c2)
    (hndr : noDynamicRef s = true) (hnds : noSubDialectSwitch s = true) :
    Validates reg1 c1 s v ↔ Validates reg2 c2 s v := by
  have heq : ∀ n, evalFuel reg1 n c1 s v = evalFuel reg2 n c2 s v :=
    fun n => evalFuel_dialect_irrel_of_refAgree reg1 reg2 hagree n c1 c2 s v hctx hndr hnds
  unfold Validates EvaluatesTo
  simp only [heq]

/-- Check that all `$defs` entries of a schema object satisfy `noDynamicRef` and `noSubDialectSwitch`. -/
def defsDialectSafe : Schema → Bool
  | .bool _ => true
  | .obj o => o.defs.all fun (_, d) => noDynamicRef d && noSubDialectSwitch d

private theorem defsDialectSafe_find {o : SchemaObj} (h : defsDialectSafe (.obj o) = true)
    {k k' : String} {sub : Schema} (hf : o.defs.find? (fun p => p.1 == k) = some (k', sub)) :
    noDynamicRef sub = true ∧ noSubDialectSwitch sub = true := by
  have hm : (k', sub) ∈ o.defs := List.mem_of_find?_eq_some hf
  have hall := List.all_eq_true.mp h (k', sub) hm
  exact (Bool.and_eq_true _ _).mp hall

/-- Predicate characterizing primitive JSON values (neither array nor object), for which
JSON Pointer traversal in `Registry.walkPointer` is completely dialect-independent. -/
def Value.IsPrimitive : Value → Prop
  | .null | .bool _ | .num _ | .str _ => True
  | .arr _ | .obj _ => False

private theorem walkPointer_primitive_agree (reg1 reg2 : Registry)
    (r1 r2 : Resource) (raw : Value) (hprim : Value.IsPrimitive raw)
    (hc1 : r1.contents = raw) (hc2 : r2.contents = raw)
    (hb : r1.baseUri = r2.baseUri) (hv : r1.spec.vocabularies = r2.spec.vocabularies)
    (ptr : JsonPointer) (sc1 sc2 : DynamicScope) :
    RefTargetsAgree (Registry.walkPointer reg1 r1 ptr sc1)
                    (Registry.walkPointer reg2 r2 ptr sc2) := by
  unfold Registry.walkPointer
  rw [hc1, hc2]
  cases raw with
  | arr _ => exact False.elim hprim
  | obj _ => exact False.elim hprim
  | null =>
    cases ptr.tokens with
    | nil =>
      dsimp only [Registry.walkPointer.go]
      have hfl : (!JsonPointer.empty.tokens.isEmpty) = false := rfl
      have hfv1 : Schema.fromValueForDialect? r1.spec.dialect Value.null = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      have hfv2 : Schema.fromValueForDialect? r2.spec.dialect Value.null = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      simp only [hfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfv1, hfv2]
      exact RefTargetsAgree.none
    | cons _ _ => exact RefTargetsAgree.none
  | num n =>
    cases ptr.tokens with
    | nil =>
      dsimp only [Registry.walkPointer.go]
      have hfl : (!JsonPointer.empty.tokens.isEmpty) = false := rfl
      have hfv1 : Schema.fromValueForDialect? r1.spec.dialect (Value.num n) = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      have hfv2 : Schema.fromValueForDialect? r2.spec.dialect (Value.num n) = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      simp only [hfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfv1, hfv2]
      exact RefTargetsAgree.none
    | cons _ _ => exact RefTargetsAgree.none
  | str s =>
    cases ptr.tokens with
    | nil =>
      dsimp only [Registry.walkPointer.go]
      have hfl : (!JsonPointer.empty.tokens.isEmpty) = false := rfl
      have hfv1 : Schema.fromValueForDialect? r1.spec.dialect (Value.str s) = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      have hfv2 : Schema.fromValueForDialect? r2.spec.dialect (Value.str s) = none := by
        rw [Schema.fromValueForDialect?.eq_def]
      simp only [hfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfv1, hfv2]
      exact RefTargetsAgree.none
    | cons _ _ => exact RefTargetsAgree.none
  | bool b =>
    cases ptr.tokens with
    | nil =>
      dsimp only [Registry.walkPointer.go]
      have hfl : (!JsonPointer.empty.tokens.isEmpty) = false := rfl
      have hfv1 : Schema.fromValueForDialect? r1.spec.dialect (Value.bool b) = some (.bool b) := by
        rw [Schema.fromValueForDialect?.eq_def]
      have hfv2 : Schema.fromValueForDialect? r2.spec.dialect (Value.bool b) = some (.bool b) := by
        rw [Schema.fromValueForDialect?.eq_def]
      simp only [hfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfv1, hfv2]
      exact RefTargetsAgree.some _ _ rfl hb rfl hv
        (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) rfl rfl
    | cons _ _ => exact RefTargetsAgree.none

private theorem match_frag_ne_empty {α : Type} {frag : String} (hne : frag ≠ "")
    (a : α) (f : String → α) :
    (match some frag with | none => a | some "" => a | some s => f s) = f frag := by
  split <;> simp_all

/-- Build a single-resource registry containing `s` at `uri` under `spec` (with `contents := .bool true`,
unified with `Guarded.singletonRegistry` so `Guarded.of_singleton` / `jsonschema_wf` and
`draft202012_iff_v1_recursive` compose on the exact same registry!).
Supports `"#"`, top-level simple `"#/$defs/<simpleName>"` (no `/`, `~`, `%`, target `id = none`),
and empty-fragment URI `$ref`s. -/
def mkRecursiveRegistry (uri : String) (spec : Specification) (s : Schema) : Registry :=
  { resources := Std.HashMap.emptyWithCapacity.insert uri
      { baseUri := uri, contents := .bool true, schema := s, spec := spec,
        anchors := ∅, dynamicAnchors := ∅ } }

/-- Root evaluation context for `mkRecursiveRegistry uri spec s` (identical to `singletonCtx`). -/
def mkRecursiveCtx (uri : String) (spec : Specification) : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := uri
    schemaPointer := JsonPointer.empty
    spec := spec
    dynamicScope := DynamicScope.singleton uri spec }

private theorem mkRecursiveRegistry_get? (uri u : String) (spec : Specification) (s : Schema) :
    (mkRecursiveRegistry uri spec s).resources.get? u =
      if uri = u then
        some { baseUri := uri, contents := .bool true, schema := s, spec := spec,
               anchors := ∅, dynamicAnchors := ∅ }
      else none := by
  by_cases hu : uri = u
  · subst hu
    simp [mkRecursiveRegistry, Std.HashMap.get?_eq_getElem?]
  · have hb : (uri == u) = false := beq_false_of_ne hu
    simp [mkRecursiveRegistry, Std.HashMap.get?_eq_getElem?, hu, hb]

private theorem resolveRef_hash_some (reg : Registry) (sc : DynamicScope) (d : Dialect)
    {r : Resource} (h : reg.resources.get? sc.currentBaseUri = some r) :
    reg.resolveRef sc d "#" =
      some {
        schema := r.schema
        raw := r.contents
        baseUri := r.baseUri
        pointer := JsonPointer.empty
        spec := r.spec
        dynamicScope := sc.push r.baseUri r.spec
      } := by
  unfold Registry.resolveRef
  have h1 : ("#" == "#") = true := rfl
  simp only [h1, ↓reduceIte, h]

private theorem resolveRef_hash_none (reg : Registry) (sc : DynamicScope) (d : Dialect)
    (h : reg.resources.get? sc.currentBaseUri = none) :
    reg.resolveRef sc d "#" = reg.resolveRefGeneral sc d "#" := by
  unfold Registry.resolveRef
  have h1 : ("#" == "#") = true := rfl
  simp only [h1, ↓reduceIte, h]

private theorem resolveRef_ne_hash_eq (reg : Registry) (sc : DynamicScope) (d : Dialect)
    {refStr : String} (hne : refStr ≠ "#") :
    reg.resolveRef sc d refStr =
      match Registry.parseSimpleDefRef refStr with
      | some defName =>
        match reg.resources.get? sc.currentBaseUri with
        | some targetRes =>
          match targetRes.schema with
          | .obj o =>
            match o.defs.find? (fun p => p.1 == defName) with
            | some (_, sub) =>
              if (match sub with | .obj so => so.id.isNone | .bool _ => true) then
                some {
                  schema := sub
                  raw :=
                    match targetRes.contents with
                    | .obj fs =>
                      match Value.lookupField fs "$defs" with
                      | some (.obj defsFs) => (Value.lookupField defsFs defName).getD targetRes.contents
                      | _ => targetRes.contents
                    | _ => targetRes.contents
                  baseUri := targetRes.baseUri
                  pointer := JsonPointer.mk ["$defs", defName]
                  spec := targetRes.spec
                  dynamicScope := sc.push targetRes.baseUri targetRes.spec
                }
              else reg.resolveRefGeneral sc d refStr
            | none => reg.resolveRefGeneral sc d refStr
          | .bool _ => reg.resolveRefGeneral sc d refStr
        | none => reg.resolveRefGeneral sc d refStr
      | none => reg.resolveRefGeneral sc d refStr := by
  unfold Registry.resolveRef
  have h : (refStr == "#") = false := beq_false_of_ne hne
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Pointwise resource-level agreement between two registries `reg1` and `reg2` (supporting
multi-resource registries, `$defs`, and plain-name `$anchor`s with empty `dynamicAnchors`). -/
inductive ResourceDialectAgree : Option Resource → Option Resource → Prop
  | none : ResourceDialectAgree none none
  | some (r1 r2 : Resource) :
      r1.schema = r2.schema →
      r1.baseUri = r2.baseUri →
      r1.contents = r2.contents →
      Value.IsPrimitive r1.contents →
      r1.spec.vocabularies = r2.spec.vocabularies →
      r1.anchors = r2.anchors →
      r1.dynamicAnchors = ∅ →
      r2.dynamicAnchors = ∅ →
      noDynamicRef r1.schema = true →
      noSubDialectSwitch r1.schema = true →
      defsDialectSafe r1.schema = true →
      (∀ name t, r1.anchors.get? name = some t →
        noDynamicRef t.schema = true ∧ noSubDialectSwitch t.schema = true) →
      ResourceDialectAgree (some r1) (some r2)

private theorem resolveRefGeneral_some_frag_ne_empty (reg : Registry) (sc : DynamicScope)
    (d : Dialect) (refStr targetBase frag : String) (r : Resource)
    (hsp : Url.RFC3986.splitFragment (Url.RFC3986.resolve sc.currentBaseUri refStr) = (targetBase, some frag))
    (hg : reg.resources.get? targetBase = some r)
    (hemp : frag ≠ "") :
    Registry.resolveRefGeneral reg sc d refStr =
      if frag.startsWith "/" || (Url.percentDecode frag).startsWith "/" then
        match JsonPointer.fromUriFragment frag with
        | .ok ptr => reg.walkPointer r ptr sc
        | .error _ => none
      else
        (match r.anchors.get? (Url.percentDecode frag) with
        | some t => some t
        | none =>
          match r.spec.dialect with
          | .draft202012 => r.dynamicAnchors.get? (Url.percentDecode frag)
          | .v1 => none).map fun (t : AnchorTarget) => {
            schema := t.schema, raw := t.raw, baseUri := r.baseUri, pointer := t.pointer,
            spec := r.spec, dynamicScope := sc.push r.baseUri r.spec
          } := by
  unfold Registry.resolveRefGeneral
  dsimp only
  rw [hsp, hg]
  dsimp only
  split
  · rename_i h; cases h
  · rename_i h; cases h; exact absurd rfl hemp
  · rename_i frag' _ h; cases h; rfl

private theorem refTargetsAgree_resolveRefGeneral_of_multi
    (reg1 reg2 : Registry)
    (hres : ∀ u, ResourceDialectAgree (reg1.resources.get? u) (reg2.resources.get? u))
    (sc1 sc2 : DynamicScope) (d1 d2 : Dialect) (refStr : String)
    (hcur : sc1.currentBaseUri = sc2.currentBaseUri) :
    RefTargetsAgree (Registry.resolveRefGeneral reg1 sc1 d1 refStr)
                    (Registry.resolveRefGeneral reg2 sc2 d2 refStr) := by
  cases hsp : Url.RFC3986.splitFragment (Url.RFC3986.resolve sc2.currentBaseUri refStr) with
  | mk targetBase frag? =>
    have hsp1 : Url.RFC3986.splitFragment (Url.RFC3986.resolve sc1.currentBaseUri refStr) = (targetBase, frag?) := by
      rw [hcur, hsp]
    have hr := hres targetBase
    cases hg1 : reg1.resources.get? targetBase with
    | none =>
      rw [hg1] at hr
      cases hg2 : reg2.resources.get? targetBase with
      | none =>
        unfold Registry.resolveRefGeneral; dsimp only
        rw [hsp1, hsp, hg1, hg2]
        exact RefTargetsAgree.none
      | some r2 => rw [hg2] at hr; cases hr
    | some r1 =>
      rw [hg1] at hr
      cases hg2 : reg2.resources.get? targetBase with
      | none => rw [hg2] at hr; cases hr
      | some r2 =>
        rw [hg2] at hr
        cases hr with
        | some _ _ hs hb hc hprim hv hanc hd1 hd2 hndr hnds _ hancSafe =>
          cases frag? with
          | none =>
            unfold Registry.resolveRefGeneral; dsimp only
            rw [hsp1, hsp, hg1, hg2]
            exact RefTargetsAgree.some _ _ hs hb rfl hv
              (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndr hnds
          | some frag =>
            by_cases hemp : frag = ""
            · subst hemp
              unfold Registry.resolveRefGeneral; dsimp only
              rw [hsp1, hsp, hg1, hg2]
              exact RefTargetsAgree.some _ _ hs hb rfl hv
                (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndr hnds
            · rw [resolveRefGeneral_some_frag_ne_empty reg1 sc1 d1 refStr targetBase frag r1 hsp1 hg1 hemp,
                  resolveRefGeneral_some_frag_ne_empty reg2 sc2 d2 refStr targetBase frag r2 hsp hg2 hemp]
              by_cases hst : (frag.startsWith "/" || (Url.percentDecode frag).startsWith "/") = true
              · simp only [hst, ↓reduceIte]
                cases JsonPointer.fromUriFragment frag with
                | error _ => exact RefTargetsAgree.none
                | ok ptr =>
                  exact walkPointer_primitive_agree reg1 reg2 r1 r2 r1.contents hprim rfl hc.symm hb hv ptr sc1 sc2
              · simp only [hst, Bool.false_eq_true, ↓reduceIte]
                rw [← hanc]
                cases hga : r1.anchors.get? (Url.percentDecode frag) with
                | some atarg =>
                  dsimp only [Option.map]
                  have ⟨hndA, hnsA⟩ := hancSafe (Url.percentDecode frag) atarg hga
                  exact RefTargetsAgree.some _ _ rfl hb rfl hv
                    (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndA hnsA
                | none =>
                  dsimp only
                  have h1 : (match r1.spec.dialect with
                      | .draft202012 => r1.dynamicAnchors.get? (Url.percentDecode frag)
                      | .v1 => none) = none := by
                    rw [hd1]; cases r1.spec.dialect <;> simp [Std.HashMap.get?_eq_getElem?]
                  have h2 : (match r2.spec.dialect with
                      | .draft202012 => r2.dynamicAnchors.get? (Url.percentDecode frag)
                      | .v1 => none) = none := by
                    rw [hd2]; cases r2.spec.dialect <;> simp [Std.HashMap.get?_eq_getElem?]
                  rw [h1, h2]
                  exact RefTargetsAgree.none

/-- **General Multi-Resource & `$anchor` `RefDialectAgree` Constructor**:
Whenever two registries `reg1` and `reg2` store matching resources (same schemas, base URIs,
primitive raw contents, vocabularies, and plain-name `$anchor` tables, with empty `dynamicAnchors`
and dialect-safe schemas/`$defs`/`$anchor` targets), EVERY `$ref` resolution agrees across both
registries (including `"#"`, `"#/$defs/<name>"`, cross-resource URIs, and plain-name `$anchor`s)! -/
theorem refDialectAgree_of_multi (reg1 reg2 : Registry)
    (hres : ∀ u, ResourceDialectAgree (reg1.resources.get? u) (reg2.resources.get? u)) :
    RefDialectAgree reg1 reg2 := by
  intro sc1 sc2 d1 d2 refStr hcur
  have hgen := refTargetsAgree_resolveRefGeneral_of_multi reg1 reg2 hres sc1 sc2 d1 d2 refStr hcur
  by_cases hhash : refStr = "#"
  · subst hhash
    have hlookup : ResourceDialectAgree (reg1.resources.get? sc1.currentBaseUri) (reg2.resources.get? sc2.currentBaseUri) := by
      rw [hcur]; exact hres sc2.currentBaseUri
    cases h1 : reg1.resources.get? sc1.currentBaseUri with
    | none =>
      rw [h1] at hlookup
      cases h2 : reg2.resources.get? sc2.currentBaseUri with
      | none =>
        rw [resolveRef_hash_none reg1 sc1 d1 h1, resolveRef_hash_none reg2 sc2 d2 h2]
        exact hgen
      | some r2 => rw [h2] at hlookup; cases hlookup
    | some r1 =>
      rw [h1] at hlookup
      cases h2 : reg2.resources.get? sc2.currentBaseUri with
      | none => rw [h2] at hlookup; cases hlookup
      | some r2 =>
        rw [h2] at hlookup
        cases hlookup with
        | some _ _ hs hb _ _ hv _ _ _ hndr hnds _ _ =>
          rw [resolveRef_hash_some reg1 sc1 d1 h1, resolveRef_hash_some reg2 sc2 d2 h2]
          exact RefTargetsAgree.some _ _ hs hb rfl hv
            (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndr hnds
  · rw [resolveRef_ne_hash_eq reg1 sc1 d1 hhash, resolveRef_ne_hash_eq reg2 sc2 d2 hhash]
    cases Registry.parseSimpleDefRef refStr with
    | none => exact hgen
    | some defName =>
      dsimp only
      have hlookup : ResourceDialectAgree (reg1.resources.get? sc1.currentBaseUri) (reg2.resources.get? sc2.currentBaseUri) := by
        rw [hcur]; exact hres sc2.currentBaseUri
      cases h1 : reg1.resources.get? sc1.currentBaseUri with
      | none =>
        rw [h1] at hlookup
        cases h2 : reg2.resources.get? sc2.currentBaseUri with
        | none => exact hgen
        | some r2 => rw [h2] at hlookup; cases hlookup
      | some r1 =>
        rw [h1] at hlookup
        cases h2 : reg2.resources.get? sc2.currentBaseUri with
        | none => rw [h2] at hlookup; cases hlookup
        | some r2 =>
          rw [h2] at hlookup
          cases hlookup with
          | some _ _ hs hb _ _ hv _ _ _ _ _ hdefs _ =>
            dsimp only
            rw [← hs]
            cases hs1 : r1.schema with
            | bool _ => exact hgen
            | obj o =>
              dsimp only
              cases hfind : o.defs.find? (fun p => p.1 == defName) with
              | none => exact hgen
              | some pair =>
                rcases pair with ⟨k', sub⟩
                dsimp only
                cases hsub : sub with
                | bool _ =>
                  dsimp only
                  have ⟨hndSub, hnsSub⟩ := defsDialectSafe_find (hs1 ▸ hdefs) (hsub ▸ hfind)
                  exact RefTargetsAgree.some _ _ rfl hb rfl hv
                    (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndSub hnsSub
                | obj so =>
                  dsimp only
                  by_cases hid : so.id.isNone = true
                  · simp only [hid, ↓reduceIte]
                    have ⟨hndSub, hnsSub⟩ := defsDialectSafe_find (hs1 ▸ hdefs) (hsub ▸ hfind)
                    exact RefTargetsAgree.some _ _ rfl hb rfl hv
                      (by rw [DynamicScope.currentBaseUri_push, DynamicScope.currentBaseUri_push, hb]) hndSub hnsSub
                  · simp only [hid, Bool.false_eq_true, ↓reduceIte]
                    exact hgen

/-- General single-resource `RefDialectAgree` theorem (works for ANY single-resource registries
storing `s` at `uri` with arbitrary primitive `raw` — including `Guarded.singletonRegistry`
with `raw := .bool true` AND `mkRecursiveRegistry`!). -/
theorem refDialectAgree_of_single (reg1 reg2 : Registry) (uri : String) (s : Schema)
    (raw : Value := .bool true) (hprim : Value.IsPrimitive raw := by simp [Value.IsPrimitive])
    (hget1 : ∀ u, reg1.resources.get? u =
      if uri = u then
        some { baseUri := uri, contents := raw, schema := s, spec := Specification.draft202012,
               anchors := ∅, dynamicAnchors := ∅ }
      else none)
    (hget2 : ∀ u, reg2.resources.get? u =
      if uri = u then
        some { baseUri := uri, contents := raw, schema := s, spec := Specification.v1,
               anchors := ∅, dynamicAnchors := ∅ }
      else none)
    (hndr : noDynamicRef s = true) (hnds : noSubDialectSwitch s = true)
    (hdefs : defsDialectSafe s = true) :
    RefDialectAgree reg1 reg2 := by
  apply refDialectAgree_of_multi
  intro u
  rw [hget1 u, hget2 u]
  by_cases hu : uri = u
  · simp only [hu, ↓reduceIte]
    exact ResourceDialectAgree.some _ _ rfl rfl rfl hprim rfl rfl rfl rfl hndr hnds hdefs
      (fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h)
  · simp only [hu, ↓reduceIte]
    exact ResourceDialectAgree.none

/-- Any recursive / `$defs` schema without `$dynamicRef` or embedded dialect switches satisfies
`RefDialectAgree` across Draft 2020-12 and JSON Schema v1! -/
theorem refDialectAgree_mkRecursiveRegistry (uri : String) (s : Schema)
    (hndr : noDynamicRef s = true) (hnds : noSubDialectSwitch s = true)
    (hdefs : defsDialectSafe s = true) :
    RefDialectAgree (mkRecursiveRegistry uri Specification.draft202012 s)
                    (mkRecursiveRegistry uri Specification.v1 s) :=
  refDialectAgree_of_single _ _ uri s (.bool true) trivial
    (fun u => mkRecursiveRegistry_get? uri u Specification.draft202012 s)
    (fun u => mkRecursiveRegistry_get? uri u Specification.v1 s)
    hndr hnds hdefs

/-- **Generalized Draft 2020-12 / v1 Agreement for Recursive & `$defs` Schemas**:
ANY schema `s` — including self-recursive `"$ref": "#"` linked lists, mutually recursive
`#/$defs/...` binary trees, AND schemas with `unevaluatedProperties`/`unevaluatedItems` — validates
the exact same JSON instances under Draft 2020-12 and JSON Schema v1!
(Note: `mkRecursiveRegistry` is unified with `singletonRegistry` and resolves `"#"`, top-level
simple `"#/$defs/<name>"` with target `id = none`, and empty-fragment URI `$ref`s; for general
multi-resource or `$anchor` registries, use `validates_dialect_irrel_of_refAgree` +
`refDialectAgree_of_multi`.) -/
theorem draft202012_iff_v1_recursive (uri : String) (s : Schema) (v : Value)
    (hndr : noDynamicRef s = true) (hnds : noSubDialectSwitch s = true)
    (hdefs : defsDialectSafe s = true) :
    Validates (mkRecursiveRegistry uri Specification.draft202012 s)
              (mkRecursiveCtx uri Specification.draft202012) s v ↔
    Validates (mkRecursiveRegistry uri Specification.v1 s)
              (mkRecursiveCtx uri Specification.v1) s v :=
  validates_dialect_irrel_of_refAgree
    (refDialectAgree_mkRecursiveRegistry uri s hndr hnds hdefs) s v
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hndr hnds

end Jsonschema.Spec
