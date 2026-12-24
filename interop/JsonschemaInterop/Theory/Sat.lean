module

public import JsonschemaInterop.Theory.Theorems

@[expose] public section

namespace Jsonschema.Decide

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Optimize Jsonschema.Theorems

/-!
# Verified JSON Schema Satisfiability, Witness Generation, Subsumption & Equivalence Decider

Implements a **sound and complete** decision procedure (`decideSat`, `decideSubsumes`, `decideEquiv`)
with certified well-formed witness generation for a rich 28-keyword decidable fragment of JSON Schema
(Draft 2020-12 and v1):

- Booleans: `true`, `false`
- Arbitrary Boolean combinators (including arbitrary nesting under `not`):
  `allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else`
- General validation: `type`, `const`, `enum`
- Exact arbitrary-precision `Decimal` arithmetic (positive AND negated combinations):
  `minimum`, `exclusiveMinimum`, `maximum`, `exclusiveMaximum`, `multipleOf`, `integer`
- String lengths (positive AND negated, with excluded constants): `minLength`, `maxLength`
- Arrays (positive AND negated, arbitrary nesting): `prefixItems`, `items`, `minItems`, `maxItems`
- Objects (positive AND negated, arbitrary nesting):
  `properties`, `required`, `dependentRequired`, `dependentSchemas`, `additionalProperties`,
  `minProperties`, `maxProperties`

Every synthesized witness `w` is machine-checked to satisfy `w.WellFormed ∧ ValidatesClosed spec s w`,
and every `.unsat` answer is machine-checked to imply `∀ v, v.WellFormed → ¬ValidatesClosed spec s v`
(and hence `∀ j : Lean.Json, ¬ValidatesClosed spec s (Value.ofJson j)`).
-/

/-! ### Section 1: Decidable Fragment, Well-Formed Canonicalization, and Formula AST -/

mutual
/-- Structural predicate identifying schemas in the verified decidable fragment (28 keywords,
no `$ref`/`$dynamicRef`/`unevaluated*`/`$id`/`$schema`/regex/`contains`/`uniqueItems`). -/
def isDecidableFragment : Schema → Bool
  | .bool _ => true
  | .obj o => objIsDecidable o

/-- Structural decidable-fragment predicate on a `SchemaObj`. -/
def objIsDecidable : SchemaObj → Bool
  | { id, schemaUri, ref, dynamicRef, pattern, patternProperties, propertyNames,
      contains, minContains, maxContains, uniqueItems,
      unevaluatedItems, unevaluatedProperties,
      allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, properties, additionalProperties, .. } =>
    id.isNone && schemaUri.isNone &&
    ref.isNone && dynamicRef.isNone &&
    pattern.isNone && patternProperties.isNone && propertyNames.isNone &&
    contains.isNone && minContains.isNone && maxContains.isNone && uniqueItems.isNone &&
    unevaluatedItems.isNone && unevaluatedProperties.isNone &&
    optListDec allOf && optListDec anyOf && optListDec oneOf &&
    optDec «not» && optDec «if» && optDec «then» && optDec «else» &&
    optAssocDec dependentSchemas &&
    optListDec prefixItems && optDec items &&
    optAssocDec properties && optDec additionalProperties

/-- Lift `isDecidableFragment` to `Option Schema`. -/
def optDec : Option Schema → Bool
  | none => true
  | some s => isDecidableFragment s

/-- Lift `isDecidableFragment` to `List Schema`. -/
def listDec : List Schema → Bool
  | [] => true
  | s :: rest => isDecidableFragment s && listDec rest

/-- Lift `isDecidableFragment` to `Option (List Schema)`. -/
def optListDec : Option (List Schema) → Bool
  | none => true
  | some ss => listDec ss

/-- Lift `isDecidableFragment` to `List (String × Schema)`. -/
def assocDec : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => isDecidableFragment s && assocDec rest

/-- Lift `isDecidableFragment` to `Option (List (String × Schema))`. -/
def optAssocDec : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => assocDec ps
end

theorem objIsDecidable_unfold (o : SchemaObj) :
    objIsDecidable o =
      (o.id.isNone && o.schemaUri.isNone &&
       o.ref.isNone && o.dynamicRef.isNone &&
       o.pattern.isNone && o.patternProperties.isNone && o.propertyNames.isNone &&
       o.contains.isNone && o.minContains.isNone && o.maxContains.isNone && o.uniqueItems.isNone &&
       o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone &&
       optListDec o.allOf && optListDec o.anyOf && optListDec o.oneOf &&
       optDec o.«not» && optDec o.«if» && optDec o.«then» && optDec o.«else» &&
       optAssocDec o.dependentSchemas &&
       optListDec o.prefixItems && optDec o.items &&
       optAssocDec o.properties && optDec o.additionalProperties) := by
  cases o; rfl

theorem isDecidableFragment_obj_unfold (o : SchemaObj) :
    isDecidableFragment (.obj o) = objIsDecidable o := rfl

private theorem listDec_mem {ss : List Schema} (h : listDec ss = true) {s : Schema} (hm : s ∈ ss) :
    isDecidableFragment s = true := by
  induction ss with
  | nil => cases hm
  | cons x rest ih =>
    simp only [listDec, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem assocDec_mem {ps : List (String × Schema)} (h : assocDec ps = true)
    {k : String} {s : Schema} (hm : (k, s) ∈ ps) : isDecidableFragment s = true := by
  induction ps with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨k', s'⟩
    simp only [assocDec, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 hm'

private theorem objMayNeedAnnotations_unfold (o : SchemaObj) :
    Schema.objMayNeedAnnotations o =
      (o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome ||
       o.ref.isSome || o.dynamicRef.isSome ||
       Schema.optListMayNeed o.allOf || Schema.optListMayNeed o.anyOf || Schema.optListMayNeed o.oneOf ||
       Schema.optMayNeed o.«not» || Schema.optMayNeed o.«if» || Schema.optMayNeed o.«then» || Schema.optMayNeed o.«else» ||
       Schema.optAssocMayNeed o.dependentSchemas ||
       Schema.optListMayNeed o.prefixItems || Schema.optMayNeed o.items || Schema.optMayNeed o.contains ||
       Schema.optAssocMayNeed o.properties || Schema.optAssocMayNeed o.patternProperties ||
       Schema.optMayNeed o.additionalProperties || Schema.optMayNeed o.propertyNames) := by
  cases o; rfl

/-- Every schema in the decidable fragment has `mayNeedAnnotations = false` and `noVocabSwitch = true`. -/
theorem isDecidableFragment_props (s : Schema) (h : isDecidableFragment s = true) :
    s.mayNeedAnnotations = false ∧ noVocabSwitch s = true := by
  have hstrong : ∀ n (s : Schema), s.size ≤ n → isDecidableFragment s = true →
      s.mayNeedAnnotations = false ∧ noVocabSwitch s = true := by
    intro n
    induction n with
    | zero =>
      intro s hsz; have := Schema.size_pos s; omega
    | succ k ih =>
      intro s hsz hdec
      cases s with
      | bool b => exact ⟨rfl, noVocabSwitch_bool b⟩
      | obj o =>
        rw [isDecidableFragment_obj_unfold, objIsDecidable_unfold] at hdec
        simp only [Bool.and_eq_true] at hdec
        rcases hdec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hsu⟩, href⟩, hdref⟩, _⟩, hpat⟩, hpn⟩,
          hcont⟩, _⟩, _⟩, _⟩, hui⟩, hup⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩, hth⟩, hel⟩,
          hdep⟩, hpre⟩, hit⟩, hprop⟩, hadd⟩
        have hopt : ∀ (os : Option Schema),
            (∀ sub, os = some sub → sub.size < (Schema.obj o).size) →
            optDec os = true →
            Schema.optMayNeed os = false ∧ optBool os noVocabSwitch = true := by
          intro os hlt ho
          cases os with
          | none => exact ⟨rfl, rfl⟩
          | some sub =>
            have ⟨h1, h2⟩ := ih sub (by have := hlt sub rfl; omega) ho
            exact ⟨by simp [Schema.optMayNeed, h1], by simp [optBool, h2]⟩
        have hlist : ∀ (oss : Option (List Schema)),
            (∀ subs sub, oss = some subs → sub ∈ subs → sub.size < (Schema.obj o).size) →
            optListDec oss = true →
            Schema.optListMayNeed oss = false ∧
            optBool oss (fun subs => subs.all noVocabSwitch) = true := by
          intro oss hlt ho
          cases oss with
          | none => exact ⟨rfl, rfl⟩
          | some subs =>
            have hmem : ∀ sub ∈ subs, sub.mayNeedAnnotations = false ∧ noVocabSwitch sub = true :=
              fun sub hm => ih sub (by have := hlt subs sub rfl hm; omega) (listDec_mem ho hm)
            have hm1 : Schema.listMayNeed subs = false := by
              clear hlt ho
              induction subs with
              | nil => rfl
              | cons x rest ihr =>
                simp [Schema.listMayNeed, (hmem x List.mem_cons_self).1,
                  ihr (fun y hy => hmem y (List.mem_cons_of_mem _ hy))]
            have hm2 : subs.all noVocabSwitch = true :=
              List.all_eq_true.mpr fun sub hm => (hmem sub hm).2
            exact ⟨by simp [Schema.optListMayNeed, hm1], by simp [optBool, hm2]⟩
        have hassoc : ∀ (ops : Option (List (String × Schema))),
            (∀ ps p, ops = some ps → p ∈ ps → p.2.size < (Schema.obj o).size) →
            optAssocDec ops = true →
            Schema.optAssocMayNeed ops = false ∧
            optBool ops (fun ps => ps.all fun p => noVocabSwitch p.2) = true := by
          intro ops hlt ho
          cases ops with
          | none => exact ⟨rfl, rfl⟩
          | some ps =>
            have hmem : ∀ p ∈ ps, p.2.mayNeedAnnotations = false ∧ noVocabSwitch p.2 = true :=
              fun p hm => ih p.2 (by have := hlt ps p rfl hm; omega) (assocDec_mem ho hm)
            have hm1 : Schema.assocMayNeed ps = false := by
              clear hlt ho
              induction ps with
              | nil => rfl
              | cons x rest ihr =>
                rcases x with ⟨k', s'⟩
                simp [Schema.assocMayNeed, (hmem (k', s') List.mem_cons_self).1,
                  ihr (fun y hy => hmem y (List.mem_cons_of_mem _ hy))]
            have hm2 : ps.all (fun p => noVocabSwitch p.2) = true :=
              List.all_eq_true.mpr fun p hm => (hmem p hm).2
            exact ⟨by simp [Schema.optAssocMayNeed, hm1], by simp [optBool, hm2]⟩
        have ⟨mAll, vAll⟩ := hlist o.allOf (fun _ _ ha hm => obj_size_allOf_lt ha hm) hall
        have ⟨mAny, vAny⟩ := hlist o.anyOf (fun _ _ ha hm => obj_size_anyOf_lt ha hm) hany
        have ⟨mOne, vOne⟩ := hlist o.oneOf (fun _ _ ha hm => obj_size_oneOf_lt ha hm) hone
        have ⟨mNot, vNot⟩ := hopt o.«not» (fun _ ha => obj_size_not_lt ha) hnot
        have ⟨mIf, vIf⟩ := hopt o.«if» (fun _ ha => obj_size_if_lt ha) hif
        have ⟨mTh, vTh⟩ := hopt o.«then» (fun _ ha => obj_size_then_lt ha) hth
        have ⟨mEl, vEl⟩ := hopt o.«else» (fun _ ha => obj_size_else_lt ha) hel
        have ⟨mDep, vDep⟩ := hassoc o.dependentSchemas (fun _ _ ha hm => obj_size_dep_lt ha hm) hdep
        have ⟨mPre, vPre⟩ := hlist o.prefixItems (fun _ _ ha hm => obj_size_prefix_lt ha hm) hpre
        have ⟨mIt, vIt⟩ := hopt o.items (fun _ ha => obj_size_items_lt ha) hit
        have ⟨mProp, vProp⟩ := hassoc o.properties (fun _ _ ha hm => obj_size_props_lt ha hm) hprop
        have ⟨mAdd, vAdd⟩ := hopt o.additionalProperties (fun _ ha => obj_size_addProps_lt ha) hadd
        have hpatN : o.patternProperties = none := Option.isNone_iff_eq_none.mp hpat
        have hpnN : o.propertyNames = none := Option.isNone_iff_eq_none.mp hpn
        have hcontN : o.contains = none := Option.isNone_iff_eq_none.mp hcont
        have hrefN : o.ref = none := Option.isNone_iff_eq_none.mp href
        have hdrefN : o.dynamicRef = none := Option.isNone_iff_eq_none.mp hdref
        have huiN : o.unevaluatedItems = none := Option.isNone_iff_eq_none.mp hui
        have hupN : o.unevaluatedProperties = none := Option.isNone_iff_eq_none.mp hup
        have hidN : o.id = none := Option.isNone_iff_eq_none.mp hid
        have hsuN : o.schemaUri = none := Option.isNone_iff_eq_none.mp hsu
        constructor
        · simp only [Schema.mayNeedAnnotations, objMayNeedAnnotations_unfold,
            hrefN, hdrefN, huiN, hupN, hcontN, hpatN, hpnN, Option.isSome_none,
            Schema.optMayNeed, Schema.optAssocMayNeed,
            mAll, mAny, mOne, mNot, mIf, mTh, mEl, mDep, mPre, mIt, mProp, mAdd, Bool.or_false]
        · rw [noVocabSwitch_obj_unfold]
          unfold noSubVocabSwitch
          simp only [optBool] at vAll vAny vOne vNot vIf vTh vEl vDep vPre vIt vProp vAdd
          simp only [hidN, hsuN, Option.isSome_none, Bool.false_and, Bool.not_false,
            hcontN, hpatN, hpnN, optBool, vAll, vAny, vOne, vNot, vIf, vTh, vEl,
            vDep, vPre, vIt, vProp, vAdd, Bool.and_true]
  exact hstrong s.size s (Nat.le_refl _) h

theorem isDecidableFragment_mayNeedAnnotations {s : Schema} (h : isDecidableFragment s = true) :
    s.mayNeedAnnotations = false :=
  (isDecidableFragment_props s h).1

theorem isDecidableFragment_noSubVocabSwitch {s : Schema} (h : isDecidableFragment s = true) :
    noSubVocabSwitch s = true :=
  noVocabSwitch_imp_noSub s (isDecidableFragment_props s h).2

/-! #### Well-Formed Value Deduplication (`canonicalWF`) -/

/-- Keep the first occurrence of each key in an object field list (preserving `lookupField`). -/
def dedupFields : List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: rest => (k, v) :: (dedupFields rest).filter (fun p => p.1 != k)

theorem dedupFields_mem_subset {fs : List (String × Value)} {p : String × Value}
    (h : p ∈ dedupFields fs) : p ∈ fs := by
  induction fs with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [dedupFields, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp hrest).1)

theorem dedupFields_uniqueKeys (fs : List (String × Value)) : Value.UniqueKeys (dedupFields fs) := by
  induction fs with
  | nil => trivial
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [dedupFields, Value.UniqueKeys]
    refine ⟨fun v' hm => ?_, ?_⟩
    · have hne := (List.mem_filter.mp hm).2
      simp at hne
    · have hsub : ∀ {xs : List (String × Value)} (p : String × Value → Bool),
          Value.UniqueKeys xs → Value.UniqueKeys (xs.filter p) := by
        intro xs p hu
        induction xs with
        | nil => trivial
        | cons x r ihr =>
          rcases x with ⟨xk, xv⟩
          simp only [Value.UniqueKeys] at hu
          simp only [List.filter_cons]
          split
          · exact ⟨fun v' hm => hu.1 v' (List.mem_filter.mp hm).1, ihr hu.2⟩
          · exact ihr hu.2
      exact hsub _ ih

theorem lookupField_filter_ne (fs : List (String × Value)) (bad k : String) (hne : k ≠ bad) :
    Value.lookupField (fs.filter fun p => p.1 != bad) k = Value.lookupField fs k := by
  induction fs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.filter_cons]
    by_cases hb : k' = bad
    · subst hb
      simp only [bne_self_eq_false, Value.lookupField, beq_false_of_ne (Ne.symm hne),
        Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hbt : (k' != bad) = true := bne_iff_ne.mpr hb
      simp only [hbt, ↓reduceIte, Value.lookupField]
      split
      · rfl
      · exact ih

theorem dedupFields_lookupField (fs : List (String × Value)) (k : String) :
    Value.lookupField (dedupFields fs) k = Value.lookupField fs k := by
  induction fs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [dedupFields, Value.lookupField]
    by_cases hk : k' = k
    · subst hk; simp
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
      rw [lookupField_filter_ne _ k' k (Ne.symm hk), ih]

/-- Recursively deduplicate object keys in any `Value`, yielding a `WellFormed` representative
that is `Value.eqv` to the input. -/
def canonicalWF : Value → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (xs.attach.map fun ⟨x, hx⟩ =>
      have := Value.size_lt_arr hx
      canonicalWF x)
  | .obj fs =>
    let dfs := dedupFields fs
    .obj (dfs.attach.map fun ⟨(k, v), hmem⟩ =>
      have := Value.size_lt_obj_val (dedupFields_mem_subset hmem)
      (k, canonicalWF v))
termination_by v => v.size

private theorem lookupField_map_snd {α : Type} (f : α → Value) (xs : List (String × α)) (k : String) :
    Value.lookupField (xs.map fun p => (p.1, f p.2)) k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, Value.lookupField, List.lookup]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk), ih]

theorem canonicalWF_wellFormed (v : Value) : (canonicalWF v).WellFormed := by
  match v with
  | .null | .bool _ | .num _ | .str _ => simp [canonicalWF, Value.WellFormed]
  | .arr xs =>
    rw [canonicalWF, Value.wellFormed_arr_iff]
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨x, hx⟩, _, rfl⟩
    have := Value.size_lt_arr hx
    exact canonicalWF_wellFormed x
  | .obj fs =>
    rw [canonicalWF, Value.wellFormed_obj_iff]
    let dfs := dedupFields fs
    constructor
    · rw [Value.uniqueKeys_iff_nodup_keys]
      have hkeys : ((dfs.attach.map fun ⟨(k, v), hmem⟩ =>
          (k, have := Value.size_lt_obj_val (dedupFields_mem_subset hmem); canonicalWF v)).map Prod.fst) =
          dfs.map Prod.fst := by
        rw [List.map_map]
        have hcomp : (Prod.fst ∘ fun (x : { p // p ∈ dfs }) =>
            (x.1.1, have := Value.size_lt_obj_val (dedupFields_mem_subset x.2); canonicalWF x.1.2)) =
            (fun x : { p // p ∈ dfs } => x.1.1) := rfl
        rw [hcomp]
        exact List.attach_map_val (l := dfs) (f := Prod.fst)
      rw [hkeys]
      exact Value.uniqueKeys_nodup_keys (dedupFields_uniqueKeys fs)
    · intro kv hkv
      rcases List.mem_map.mp hkv with ⟨⟨⟨k, val⟩, hm⟩, _, rfl⟩
      have := Value.size_lt_obj_val (dedupFields_mem_subset hm)
      exact canonicalWF_wellFormed val
termination_by v.size

theorem canonicalWF_eqv (v : Value) : (canonicalWF v).eqv v := by
  match v with
  | .null => rw [canonicalWF]; exact Value.eqv_refl .null
  | .bool b => rw [canonicalWF]; exact Value.eqv_refl (.bool b)
  | .num n => rw [canonicalWF]; exact Value.eqv_refl (.num n)
  | .str s => rw [canonicalWF]; exact Value.eqv_refl (.str s)
  | .arr xs =>
    rw [canonicalWF, Value.eqv.eq_def]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.getElem_map, List.getElem_attach]
    have := Value.size_lt_arr (List.getElem_mem h2)
    exact canonicalWF_eqv xs[i]
  | .obj fs =>
    rw [canonicalWF, Value.eqv_obj_iff]
    intro k
    let dfs := dedupFields fs
    rw [← dedupFields_lookupField fs k]
    have hlu : ∀ (ys : List (String × Value)) (hsub : ∀ p ∈ ys, p.2.size < (Value.obj fs).size),
        match Value.lookupField (ys.attach.map fun ⟨(k', val), hm⟩ =>
          have := hsub (k', val) hm; (k', canonicalWF val)) k, Value.lookupField ys k with
        | none, none => True
        | some v1, some v2 => v1.eqv v2
        | _, _ => False := by
      intro ys hsub
      induction ys with
      | nil => trivial
      | cons p rest ih =>
        rcases p with ⟨k', val⟩
        simp only [List.attach_cons, List.map_cons, Value.lookupField]
        by_cases hk : k' = k
        · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
          have := hsub (k', val) List.mem_cons_self
          exact canonicalWF_eqv val
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          have hmapEq : (List.map (fun x : { p // p ∈ rest } =>
              (x.1.1, have := hsub x.1 (List.mem_cons_of_mem _ x.2); canonicalWF x.1.2)) rest.attach) =
            (List.map (fun x : { p // p ∈ (k', val) :: rest } =>
              (x.1.1, have := hsub x.1 x.2; canonicalWF x.1.2))
              (List.map (fun x : { p // p ∈ rest } => ⟨x.1, List.mem_cons_of_mem _ x.2⟩) rest.attach)) := by
            rw [List.map_map]; rfl
          rw [← hmapEq]
          exact ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
    exact hlu dfs (fun p hp => Value.size_lt_obj_val (dedupFields_mem_subset hp))
termination_by v.size

/-- Nesting depth of a JSON value (0 for scalars, `1 + max child depth` for arrays/objects). -/
def valueDepth : Value → Nat
  | .null | .bool _ | .num _ | .str _ => 0
  | .arr xs => 1 + xs.attach.foldl (fun acc p =>
      have := Value.size_lt_arr p.2; max acc (valueDepth p.1)) 0
  | .obj fs => 1 + fs.attach.foldl (fun acc p =>
      have := Value.size_lt_obj_val p.2; max acc (valueDepth p.1.2)) 0
termination_by v => v.size

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have ⟨hinit, hrest⟩ := ih (max init (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hinit, fun x hx => ?_⟩
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) hinit
    | tail _ hm => exact hrest x hm

theorem valueDepth_lt_arr {x : Value} {xs : List Value} (h : x ∈ xs) :
    valueDepth x < valueDepth (.arr xs) := by
  rw [valueDepth]
  have hle := (foldl_max_le (fun p : { y // y ∈ xs } =>
    have := Value.size_lt_arr p.2; valueDepth p.1) xs.attach 0).2 ⟨x, h⟩ (List.mem_attach _ _)
  dsimp only at hle
  omega

theorem valueDepth_lt_obj {k : String} {val : Value} {fs : List (String × Value)}
    (h : (k, val) ∈ fs) : valueDepth val < valueDepth (.obj fs) := by
  rw [valueDepth]
  have hle := (foldl_max_le (fun p : { q // q ∈ fs } =>
    have := Value.size_lt_obj_val p.2; valueDepth p.1.2) fs.attach 0).2 ⟨(k, val), h⟩ (List.mem_attach _ _)
  dsimp only at hle
  omega

/-! #### Intermediate Boolean-Constraint Formula AST (`Form`) -/

/-- Exact intermediate constraint language for the 28-keyword decidable JSON Schema fragment. -/
inductive Form where
  | top
  | bot
  | and (a b : Form)
  | or (a b : Form)
  | not (a : Form)
  | hasType (t : SimpleType)
  | isConst (v : Value)
  | numGe (d : Decimal)
  | numGt (d : Decimal)
  | numLe (d : Decimal)
  | numLt (d : Decimal)
  | numMult (d : Decimal)
  | strMinLen (k : Nat)
  | strMaxLen (k : Nat)
  | arrMinLen (k : Nat)
  | arrMaxLen (k : Nat)
  | arrElem (i : Nat) (f : Form)
  | arrTail (start : Nat) (f : Form)
  | arrExistsTail (start : Nat) (f : Form)
  | objMinProps (k : Nat)
  | objMaxProps (k : Nat)
  | objHasKey (k : String)
  | objProp (k : String) (f : Form)
  | objAddProps (covered : List String) (f : Form)
  | objExistsAdd (covered : List String) (f : Form)
  deriving Repr, Inhabited

namespace Form

/-- Container-nesting depth of a formula (strictly decreases when descending into array elements
or object property values). -/
def depth : Form → Nat
  | .top | .bot | .hasType _ | .numGe _ | .numGt _ | .numLe _ | .numLt _ | .numMult _
  | .strMinLen _ | .strMaxLen _ | .arrMinLen _ | .arrMaxLen _
  | .objMinProps _ | .objMaxProps _ | .objHasKey _ => 0
  | .isConst v => valueDepth v
  | .not a => a.depth
  | .and a b | .or a b => max a.depth b.depth
  | .arrElem _ f | .arrTail _ f | .arrExistsTail _ f
  | .objProp _ f | .objAddProps _ f | .objExistsAdd _ f => 1 + f.depth

/-- Exact executable semantics of `Form` on any JSON `Value`. -/
def eval : Form → Value → Bool
  | .top, _ => true
  | .bot, _ => false
  | .and a b, v => a.eval v && b.eval v
  | .or a b, v => a.eval v || b.eval v
  | .not a, v => !(a.eval v)
  | .hasType t, v => t.matchesB v
  | .isConst c, v => v.eqvB c
  | .numGe d, v => match v with | .num n => d.bleFast n | _ => true
  | .numGt d, v => match v with | .num n => d.bltFast n | _ => true
  | .numLe d, v => match v with | .num n => n.bleFast d | _ => true
  | .numLt d, v => match v with | .num n => n.bltFast d | _ => true
  | .numMult d, v => match v with | .num n => n.isMultipleOfB d | _ => true
  | .strMinLen k, v => match v with | .str s => decide (k ≤ s.length) | _ => true
  | .strMaxLen k, v => match v with | .str s => decide (s.length ≤ k) | _ => true
  | .arrMinLen k, v => match v with | .arr xs => decide (k ≤ xs.length) | _ => true
  | .arrMaxLen k, v => match v with | .arr xs => decide (xs.length ≤ k) | _ => true
  | .arrElem i f, v =>
    match v with
    | .arr xs => match xs[i]? with | none => true | some x => f.eval x
    | _ => true
  | .arrTail start f, v =>
    match v with
    | .arr xs => (xs.drop start).all f.eval
    | _ => true
  | .arrExistsTail start f, v =>
    match v with
    | .arr xs => (xs.drop start).any f.eval
    | _ => false
  | .objMinProps k, v => match v with | .obj fs => decide (k ≤ fs.length) | _ => true
  | .objMaxProps k, v => match v with | .obj fs => decide (fs.length ≤ k) | _ => true
  | .objHasKey k, v => match v with | .obj fs => (Value.lookupField fs k).isSome | _ => true
  | .objProp k f, v =>
    match v with
    | .obj fs => match Value.lookupField fs k with | none => true | some val => f.eval val
    | _ => true
  | .objAddProps cov f, v =>
    match v with
    | .obj fs => fs.all fun (k, val) => if cov.contains k then true else f.eval val
    | _ => true
  | .objExistsAdd cov f, v =>
    match v with
    | .obj fs => fs.any fun (k, val) => !cov.contains k && f.eval val
    | _ => false

/-- Conjunction of a list of formulas (`true` for empty list). -/
def bigAnd : List Form → Form
  | [] => .top
  | [f] => f
  | f :: rest => .and f (bigAnd rest)

/-- Disjunction of a list of formulas (`false` for empty list). -/
def bigOr : List Form → Form
  | [] => .bot
  | [f] => f
  | f :: rest => .or f (bigOr rest)

theorem eval_bigAnd (fs : List Form) (v : Value) :
    (bigAnd fs).eval v = fs.all (·.eval v) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases rest with
    | nil => simp [bigAnd]
    | cons g rs => simp [bigAnd, eval, ih]

theorem eval_bigOr (fs : List Form) (v : Value) :
    (bigOr fs).eval v = fs.any (·.eval v) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases rest with
    | nil => simp [bigOr]
    | cons g rs => simp [bigOr, eval, ih]

theorem depth_bigAnd_le (fs : List Form) (d : Nat) (h : ∀ f ∈ fs, f.depth ≤ d) :
    (bigAnd fs).depth ≤ d := by
  induction fs with
  | nil => simp [bigAnd, depth]
  | cons f rest ih =>
    cases rest with
    | nil => exact h f List.mem_cons_self
    | cons g rs =>
      simp only [bigAnd, depth, Nat.max_le]
      exact ⟨h f List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- `Form.eval` is invariant under `Value.eqv` on well-formed values. -/
theorem eval_of_eqv (f : Form) {v1 v2 : Value}
    (hw1 : v1.WellFormed) (hw2 : v2.WellFormed) (heqv : v1.eqv v2) :
    f.eval v1 = f.eval v2 := by
  induction f generalizing v1 v2 with
  | top | bot => rfl
  | and a b iha ihb => simp [eval, iha hw1 hw2 heqv, ihb hw1 hw2 heqv]
  | or a b iha ihb => simp [eval, iha hw1 hw2 heqv, ihb hw1 hw2 heqv]
  | not a iha => simp [eval, iha hw1 hw2 heqv]
  | hasType t =>
    simp only [eval]
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    · rfl
    · cases t <;> rfl
    · rw [Value.eqv.eq_def] at heqv
      cases t <;> simp only [SimpleType.matchesB]
      exact Bool.eq_iff_iff.mpr (by rw [Decimal.isIntegerB_iff, Decimal.isIntegerB_iff]; exact Decimal.eqv_isInteger heqv)
    · cases t <;> rfl
    · cases t <;> rfl
    · cases t <;> rfl
  | isConst c =>
    simp only [eval]
    exact Bool.eq_iff_iff.mpr (by
      rw [Value.eqvB_iff_eqv, Value.eqvB_iff_eqv]
      exact ⟨fun h => Value.eqv_trans (Value.eqv_symm heqv) h, fun h => Value.eqv_trans heqv h⟩)
  | numGe d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [eval]
    exact Bool.eq_iff_iff.mpr (by rw [Decimal.bleFast_iff_le, Decimal.bleFast_iff_le]; exact Decimal.eqv_le_right heqv)
  | numGt d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [eval]
    exact Bool.eq_iff_iff.mpr (by rw [Decimal.bltFast_iff_lt, Decimal.bltFast_iff_lt]; exact Decimal.eqv_lt_right heqv)
  | numLe d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [eval]
    exact Bool.eq_iff_iff.mpr (by rw [Decimal.bleFast_iff_le, Decimal.bleFast_iff_le]; exact Decimal.eqv_le_left heqv)
  | numLt d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [eval]
    exact Bool.eq_iff_iff.mpr (by rw [Decimal.bltFast_iff_lt, Decimal.bltFast_iff_lt]; exact Decimal.eqv_lt_left heqv)
  | numMult d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [eval]
    by_cases hp : 0 < d.mantissa
    · exact Bool.eq_iff_iff.mpr (by
        rw [Decimal.isMultipleOfB_iff _ _ hp, Decimal.isMultipleOfB_iff _ _ hp]
        exact Decimal.eqv_isMultipleOf_left heqv)
    · have hle : d.mantissa ≤ 0 := by omega
      simp [Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle]
  | strMinLen k | strMaxLen k =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv; subst heqv; rfl
  | arrMinLen k | arrMaxLen k =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv; simp [eval, heqv.1]
  | arrElem i f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i xs ys
    rw [Value.eqv.eq_def] at heqv
    rw [Value.wellFormed_arr_iff] at hw1 hw2
    simp only [eval]
    by_cases hi : i < xs.length
    · have hi2 : i < ys.length := heqv.1 ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
      exact ih (hw1 _ (List.getElem_mem hi)) (hw2 _ (List.getElem_mem hi2)) (heqv.2 i hi hi2)
    · have hi2 : ¬(i < ys.length) := heqv.1 ▸ hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | arrTail start f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i xs ys
    rw [Value.eqv.eq_def] at heqv
    rw [Value.wellFormed_arr_iff] at hw1 hw2
    simp only [eval]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true]
    constructor
    · intro h y hy
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      simp only [List.length_drop] at hj
      rw [List.getElem_drop]
      have h1 : start + j < xs.length := by omega
      have h2 : start + j < ys.length := by omega
      rw [← ih (hw1 _ (List.getElem_mem h1)) (hw2 _ (List.getElem_mem h2)) (heqv.2 (start + j) h1 h2)]
      have hmem : xs[start + j] ∈ xs.drop start := by
        rw [← List.getElem_drop]; exact List.getElem_mem (by simp; omega)
      exact h _ hmem
    · intro h x hx
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      simp only [List.length_drop] at hj
      rw [List.getElem_drop]
      have h1 : start + j < xs.length := by omega
      have h2 : start + j < ys.length := by omega
      rw [ih (hw1 _ (List.getElem_mem h1)) (hw2 _ (List.getElem_mem h2)) (heqv.2 (start + j) h1 h2)]
      have hmem : ys[start + j] ∈ ys.drop start := by
        rw [← List.getElem_drop]; exact List.getElem_mem (by simp; omega)
      exact h _ hmem
  | arrExistsTail start f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i xs ys
    rw [Value.eqv.eq_def] at heqv
    rw [Value.wellFormed_arr_iff] at hw1 hw2
    simp only [eval]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hfx⟩
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      simp only [List.length_drop] at hj
      rw [List.getElem_drop] at hfx
      have h1 : start + j < xs.length := by omega
      have h2 : start + j < ys.length := by omega
      refine ⟨ys[start + j], ?_, ?_⟩
      · rw [← List.getElem_drop]; exact List.getElem_mem (by simp; omega)
      · rwa [← ih (hw1 _ (List.getElem_mem h1)) (hw2 _ (List.getElem_mem h2)) (heqv.2 (start + j) h1 h2)]
    · rintro ⟨y, hy, hfy⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      simp only [List.length_drop] at hj
      rw [List.getElem_drop] at hfy
      have h1 : start + j < xs.length := by omega
      have h2 : start + j < ys.length := by omega
      refine ⟨xs[start + j], ?_, ?_⟩
      · rw [← List.getElem_drop]; exact List.getElem_mem (by simp; omega)
      · rwa [ih (hw1 _ (List.getElem_mem h1)) (hw2 _ (List.getElem_mem h2)) (heqv.2 (start + j) h1 h2)]
  | objMinProps k | objMaxProps k =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i fs1 fs2
    rw [Value.wellFormed_obj_iff] at hw1 hw2
    have hlen := Value.eqv_obj_length_eq hw1.1 hw2.1 heqv
    simp [eval, hlen]
  | objHasKey k =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i fs1 fs2
    rw [Value.eqv_obj_iff] at heqv
    have hk := heqv k
    simp only [eval]
    cases h1 : Value.lookupField fs1 k <;> cases h2 : Value.lookupField fs2 k <;>
      simp only [h1, h2] at hk <;> first | rfl | exact False.elim hk
  | objProp k f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i fs1 fs2
    rw [Value.eqv_obj_iff] at heqv
    rw [Value.wellFormed_obj_iff] at hw1 hw2
    have hk := heqv k
    simp only [eval]
    cases h1 : Value.lookupField fs1 k with
    | none =>
      cases h2 : Value.lookupField fs2 k with
      | none => rfl
      | some _ => rw [h1, h2] at hk; exact False.elim hk
    | some a =>
      cases h2 : Value.lookupField fs2 k with
      | none => rw [h1, h2] at hk; exact False.elim hk
      | some b =>
        rw [h1, h2] at hk
        exact ih (hw1.2 (k, a) (Value.mem_of_lookupField h1)) (hw2.2 (k, b) (Value.mem_of_lookupField h2)) hk
  | objAddProps cov f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i fs1 fs2
    rw [Value.wellFormed_obj_iff] at hw1 hw2
    simp only [eval]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true]
    constructor
    · intro h p hp
      rcases p with ⟨k, val2⟩
      have hlu2 := Value.lookupField_eq_some_of_uniqueKeys hw2.1 hp
      rcases Value.eqv_obj_lookup_some (Value.eqv_symm heqv) hlu2 with ⟨val1, hlu1, heq12⟩
      have h1 := h (k, val1) (Value.mem_of_lookupField hlu1)
      dsimp only at h1 ⊢
      split
      · rfl
      · rename_i hnc
        simp only [hnc] at h1
        rwa [← ih (hw1.2 (k, val1) (Value.mem_of_lookupField hlu1)) (hw2.2 (k, val2) hp) (Value.eqv_symm heq12)]
    · intro h p hp
      rcases p with ⟨k, val1⟩
      have hlu1 := Value.lookupField_eq_some_of_uniqueKeys hw1.1 hp
      rcases Value.eqv_obj_lookup_some heqv hlu1 with ⟨val2, hlu2, heq12⟩
      have h2 := h (k, val2) (Value.mem_of_lookupField hlu2)
      dsimp only at h2 ⊢
      split
      · rfl
      · rename_i hnc
        simp only [hnc] at h2
        rwa [ih (hw1.2 (k, val1) hp) (hw2.2 (k, val2) (Value.mem_of_lookupField hlu2)) heq12]
  | objExistsAdd cov f ih =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rename_i fs1 fs2
    rw [Value.wellFormed_obj_iff] at hw1 hw2
    simp only [eval]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨k, val1⟩, hp, hnc, hfv⟩
      have hlu1 := Value.lookupField_eq_some_of_uniqueKeys hw1.1 hp
      rcases Value.eqv_obj_lookup_some heqv hlu1 with ⟨val2, hlu2, heq12⟩
      refine ⟨(k, val2), Value.mem_of_lookupField hlu2, hnc, ?_⟩
      rwa [← ih (hw1.2 (k, val1) hp) (hw2.2 (k, val2) (Value.mem_of_lookupField hlu2)) heq12]
    · rintro ⟨⟨k, val2⟩, hp, hnc, hfv⟩
      have hlu2 := Value.lookupField_eq_some_of_uniqueKeys hw2.1 hp
      rcases Value.eqv_obj_lookup_some (Value.eqv_symm heqv) hlu2 with ⟨val1, hlu1, heq12⟩
      refine ⟨(k, val1), Value.mem_of_lookupField hlu1, hnc, ?_⟩
      rwa [ih (hw1.2 (k, val1) (Value.mem_of_lookupField hlu1)) (hw2.2 (k, val2) hp) (Value.eqv_symm heq12)]

end Form

/-! #### Lowering `Schema → Form` (Exact Equivalence to `evalFastNoAnnot`) -/

/-- Exact `oneOf` encoding as a boolean formula: `⋁_i (f_i ∧ ⋀_{j ≠ i} ¬f_j)`. -/
def encodeOneOf (fs : List Form) : Form :=
  go [] fs
where
  /-- Recursive accumulator for `encodeOneOf`. -/
  go (before : List Form) : List Form → Form
    | [] => .bot
    | f :: after =>
      let branch := Form.and f (Form.bigAnd ((before ++ after).map Form.not))
      Form.or branch (go (before ++ [f]) after)

private theorem encodeOneOf_go_eval (before rest : List Form) (v : Value) :
    (encodeOneOf.go before rest).eval v =
      (rest.countP (·.eval v) == 1 && before.all (fun f => !f.eval v)) := by
  induction rest generalizing before with
  | nil => simp [encodeOneOf.go, Form.eval]
  | cons f after ih =>
    simp only [encodeOneOf.go, Form.eval, Form.eval_bigAnd, List.all_map, List.all_append,
      List.countP_cons]
    have hcomp : ((fun x => Form.eval x v) ∘ Form.not) = (fun g => !g.eval v) := rfl
    rw [hcomp, ih (before ++ [f])]
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases hf : f.eval v with
    | true =>
      simp only [Bool.not_true, Bool.and_false, Bool.or_false, Bool.true_and, ↓reduceIte]
      have hcnt : (after.countP (·.eval v) + 1 == 1) = (after.countP (·.eval v) == 0) := by
        cases after.countP (·.eval v) <;> rfl
      rw [hcnt]
      have haEq : after.all (fun g => !g.eval v) = (after.countP (·.eval v) == 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, beq_iff_eq, List.countP_eq_zero]
        constructor
        · intro hall g hg ht
          have := hall g hg; rw [ht] at this; cases this
        · intro hne g hg
          cases hv : g.eval v
          · rfl
          · exact absurd hv (hne g hg)
      rw [haEq, Bool.and_comm]
    | false =>
      simp

theorem encodeOneOf_eval (fs : List Form) (v : Value) :
    (encodeOneOf fs).eval v = (fs.countP (·.eval v) == 1) := by
  unfold encodeOneOf
  rw [encodeOneOf_go_eval]
  simp

/-- Lower the validation keywords of a `SchemaObj` into a list of `Form` conjuncts. -/
def lowerValForms (o : SchemaObj) : List Form :=
  (match o.«type» with | none => [] | some ts => [.bigOr (ts.map .hasType)]) ++
  (match o.«enum» with | none => [] | some es => [.bigOr (es.map .isConst)]) ++
  (match o.«const» with | none => [] | some c => [.isConst c]) ++
  (match o.multipleOf with | none => [] | some d => [.numMult d]) ++
  (match o.maximum with | none => [] | some d => [.numLe d]) ++
  (match o.exclusiveMaximum with | none => [] | some d => [.numLt d]) ++
  (match o.minimum with | none => [] | some d => [.numGe d]) ++
  (match o.exclusiveMinimum with | none => [] | some d => [.numGt d]) ++
  (match o.maxLength with | none => [] | some k => [.strMaxLen k]) ++
  (match o.minLength with | none => [] | some k => [.strMinLen k]) ++
  (match o.maxItems with | none => [] | some k => [.arrMaxLen k]) ++
  (match o.minItems with | none => [] | some k => [.arrMinLen k]) ++
  (match o.maxProperties with | none => [] | some k => [.objMaxProps k]) ++
  (match o.minProperties with | none => [] | some k => [.objMinProps k]) ++
  (match o.required with | none => [] | some ks => ks.map .objHasKey) ++
  (match o.dependentRequired with
   | none => []
   | some deps => deps.map fun (p : String × List String) =>
       .or (.not (.objHasKey p.1)) (.bigAnd (p.2.map .objHasKey)))

/-- Lower `prefixItems` schemas into index-specific `Form.arrElem` formulas. -/
def lowerPrefix (go : Schema → Form) (idx : Nat) : List Schema → List Form
  | [] => []
  | s :: rest => .arrElem idx (go s) :: lowerPrefix go (idx + 1) rest

/-- Fuel-indexed lowering of any schema in `isDecidableFragment` into an exact equivalent `Form`. -/
def lowerSchemaAux : Nat → Schema → Form
  | 0, _ => .top
  | _, .bool true => .top
  | _, .bool false => .bot
  | n + 1, .obj o =>
    let appForms : List Form :=
      (match o.allOf with | none => [] | some subs => subs.map (lowerSchemaAux n)) ++
      (match o.anyOf with | none => [] | some subs => [.bigOr (subs.map (lowerSchemaAux n))]) ++
      (match o.oneOf with | none => [] | some subs => [encodeOneOf (subs.map (lowerSchemaAux n))]) ++
      (match o.«not» with | none => [] | some sub => [.not (lowerSchemaAux n sub)]) ++
      (match o.«if» with
       | none => []
       | some ifS =>
         let fIf := lowerSchemaAux n ifS
         let fThen := match o.«then» with | none => .top | some tS => lowerSchemaAux n tS
         let fElse := match o.«else» with | none => .top | some eS => lowerSchemaAux n eS
         [.and (.or (.not fIf) fThen) (.or fIf fElse)]) ++
      (match o.dependentSchemas with
       | none => []
       | some deps => deps.map fun p =>
           .or (.not (.hasType .object)) (.or (.not (.objHasKey p.1)) (lowerSchemaAux n p.2))) ++
      (match o.prefixItems with
       | none => []
       | some ps => lowerPrefix (lowerSchemaAux n) 0 ps) ++
      (match o.items with
       | none => []
       | some itemS =>
         let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
         [.arrTail startIdx (lowerSchemaAux n itemS)]) ++
      (match o.properties with
       | none => []
       | some props => props.map fun p => .objProp p.1 (lowerSchemaAux n p.2)) ++
      (match o.additionalProperties with
       | none => []
       | some addS =>
         let cov := (o.properties.getD []).map Prod.fst
         [.objAddProps cov (lowerSchemaAux n addS)])
    Form.bigAnd (lowerValForms o ++ appForms)

/-- Lower any schema in `isDecidableFragment` into an exact equivalent `Form`. -/
def lowerSchema (s : Schema) : Form :=
  lowerSchemaAux s.size s

private theorem list_all_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_any_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem lowerPrefix_eval_eq (go : Schema → Form) (f : Schema → Value → Bool) (ps : List Schema)
    (hmatch : ∀ s ∈ ps, ∀ x, (go s).eval x = f s x)
    (xs : List Value) (start : Nat) :
    (lowerPrefix go start ps).all (·.eval (.arr xs)) = prefixItemsFast f ps (xs.drop start) := by
  induction ps generalizing start with
  | nil => simp [lowerPrefix, prefixItemsFast]
  | cons p rest ih =>
    simp only [lowerPrefix, List.all_cons, Form.eval]
    cases hx : xs.drop start with
    | nil =>
      have hge : xs.length ≤ start := List.drop_eq_nil_iff.mp hx
      have hnone : xs[start]? = none := List.getElem?_eq_none hge
      rw [hnone]
      simp only [prefixItemsFast, Bool.true_and]
      have hdrop1 : xs.drop (start + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [ih (fun s hs => hmatch s (List.mem_cons_of_mem _ hs)) (start + 1), hdrop1]
      cases rest <;> rfl
    | cons x xrest =>
      have hlt : start < xs.length := by
        by_cases h : start < xs.length
        · exact h
        · have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h)
          rw [this] at hx; cases hx
      have hx0 : xs[start] = x := by
        have hdrop : (xs.drop start)[0]? = some x := by rw [hx]; rfl
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at hdrop
        exact Option.some.inj hdrop
      have hdrop1 : xs.drop (start + 1) = xrest := by
        have htl : (xs.drop start).tail = xrest := by rw [hx]; rfl
        rw [← htl, List.tail_drop]
      rw [List.getElem?_eq_getElem hlt, hx0]
      dsimp only
      rw [hmatch p List.mem_cons_self x]
      simp only [prefixItemsFast]
      rw [← hdrop1, ih (fun s hs => hmatch s (List.mem_cons_of_mem _ hs)) (start + 1)]

private theorem lowerPrefix_eval_nonArr (go : Schema → Form) (ps : List Schema) (start : Nat) {v : Value}
    (h : ∀ xs, v ≠ .arr xs) : (lowerPrefix go start ps).all (·.eval v) = true := by
  induction ps generalizing start with
  | nil => rfl
  | cons p rest ih =>
    simp only [lowerPrefix, List.all_cons, ih (start + 1), Bool.and_true]
    cases v with
    | arr xs => exact absurd rfl (h xs)
    | null | bool _ | num _ | str _ | obj _ => rfl

private theorem lowerValForms_eval_eq (vocabs : Vocabularies) (hval : vocabs.validation = true)
    (o : SchemaObj) (hpat : o.pattern = none) (huniq : o.uniqueItems = none) (v : Value) :
    (lowerValForms o).all (·.eval v) = evalValidationB vocabs o v := by
  unfold lowerValForms evalValidationB
  simp only [hval, hpat, huniq, List.all_append, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have hpatOpt : optBool (none : Option String) (checkPatternB · v) = true := rfl
  have huniqOpt : optBool (none : Option Bool) (checkUniqueItemsB · v) = true := rfl
  rw [hpatOpt, huniqOpt]
  simp only [Bool.and_true]
  have ht : (match o.«type» with | none => [] | some ts => [Form.bigOr (ts.map Form.hasType)]).all (·.eval v) =
      optBool o.«type» (checkTypeB · v) := by
    cases o.«type» with | none => rfl | some ts =>
      simp only [optBool, List.all_cons, List.all_nil, Bool.and_true, Form.eval_bigOr, List.any_map, checkTypeB]; rfl
  have he : (match o.«enum» with | none => [] | some es => [Form.bigOr (es.map Form.isConst)]).all (·.eval v) =
      optBool o.«enum» (checkEnumB · v) := by
    cases o.«enum» with | none => rfl | some es =>
      simp only [optBool, List.all_cons, List.all_nil, Bool.and_true, Form.eval_bigOr, List.any_map, checkEnumB]; rfl
  have hc : (match o.«const» with | none => [] | some c => [Form.isConst c]).all (·.eval v) =
      optBool o.«const» (checkConstB · v) := by
    cases o.«const» <;> simp [optBool, checkConstB, Form.eval]
  have hm : (match o.multipleOf with | none => [] | some d => [Form.numMult d]).all (·.eval v) =
      optBool o.multipleOf (checkMultipleOfB · v) := by
    cases o.multipleOf <;> cases v <;> simp [optBool, checkMultipleOfB, Form.eval]
  have hmx : (match o.maximum with | none => [] | some d => [Form.numLe d]).all (·.eval v) =
      optBool o.maximum (checkMaximumB · v) := by
    cases o.maximum <;> cases v <;> simp [optBool, checkMaximumB, Form.eval]
  have hemx : (match o.exclusiveMaximum with | none => [] | some d => [Form.numLt d]).all (·.eval v) =
      optBool o.exclusiveMaximum (checkExclusiveMaximumB · v) := by
    cases o.exclusiveMaximum <;> cases v <;> simp [optBool, checkExclusiveMaximumB, Form.eval]
  have hmn : (match o.minimum with | none => [] | some d => [Form.numGe d]).all (·.eval v) =
      optBool o.minimum (checkMinimumB · v) := by
    cases o.minimum <;> cases v <;> simp [optBool, checkMinimumB, Form.eval]
  have hemn : (match o.exclusiveMinimum with | none => [] | some d => [Form.numGt d]).all (·.eval v) =
      optBool o.exclusiveMinimum (checkExclusiveMinimumB · v) := by
    cases o.exclusiveMinimum <;> cases v <;> simp [optBool, checkExclusiveMinimumB, Form.eval]
  have hmxl : (match o.maxLength with | none => [] | some k => [Form.strMaxLen k]).all (·.eval v) =
      optBool o.maxLength (checkMaxLengthB · v) := by
    cases o.maxLength <;> cases v <;> simp [optBool, checkMaxLengthB, Form.eval]
  have hmnl : (match o.minLength with | none => [] | some k => [Form.strMinLen k]).all (·.eval v) =
      optBool o.minLength (checkMinLengthB · v) := by
    cases o.minLength <;> cases v <;> simp [optBool, checkMinLengthB, Form.eval]
  have hmxi : (match o.maxItems with | none => [] | some k => [Form.arrMaxLen k]).all (·.eval v) =
      optBool o.maxItems (checkMaxItemsB · v) := by
    cases o.maxItems <;> cases v <;> simp [optBool, checkMaxItemsB, Form.eval]
  have hmni : (match o.minItems with | none => [] | some k => [Form.arrMinLen k]).all (·.eval v) =
      optBool o.minItems (checkMinItemsB · v) := by
    cases o.minItems <;> cases v <;> simp [optBool, checkMinItemsB, Form.eval]
  have hmxp : (match o.maxProperties with | none => [] | some k => [Form.objMaxProps k]).all (·.eval v) =
      optBool o.maxProperties (checkMaxPropertiesB · v) := by
    cases o.maxProperties <;> cases v <;> simp [optBool, checkMaxPropertiesB, Form.eval]
  have hmnp : (match o.minProperties with | none => [] | some k => [Form.objMinProps k]).all (·.eval v) =
      optBool o.minProperties (checkMinPropertiesB · v) := by
    cases o.minProperties <;> cases v <;> simp [optBool, checkMinPropertiesB, Form.eval]
  have hreq : (match o.required with | none => [] | some ks => ks.map Form.objHasKey).all (·.eval v) =
      optBool o.required (checkRequiredB · v) := by
    cases o.required with
    | none => rfl
    | some ks =>
      cases v with
      | obj fs => simp only [optBool, checkRequiredB, List.all_map]; rfl
      | null | bool _ | num _ | str _ | arr _ =>
        simp [optBool, checkRequiredB, List.all_map, Form.eval]
  have hdreq : (match o.dependentRequired with
       | none => []
       | some deps => deps.map fun (p : String × List String) =>
           Form.or (Form.not (Form.objHasKey p.1)) (Form.bigAnd (p.2.map Form.objHasKey))).all (·.eval v) =
      optBool o.dependentRequired (checkDependentRequiredB · v) := by
    cases o.dependentRequired with
    | none => rfl
    | some deps =>
      cases v with
      | null | bool _ | num _ | str _ | arr _ =>
        simp only [optBool, checkDependentRequiredB, List.all_map, List.all_eq_true]
        intro p _; simp [Form.eval, Form.eval_bigAnd]
      | obj fs =>
        simp only [optBool, checkDependentRequiredB, List.all_map]
        apply list_all_congr_mem
        intro p _
        rcases p with ⟨key, rs⟩
        simp only [Function.comp_apply, Form.eval, Form.eval_bigAnd, List.all_map]
        cases (Value.lookupField fs key).isSome <;> rfl
  rw [ht, he, hc, hm, hmx, hemx, hmn, hemn, hmxl, hmnl, hmxi, hmni, hmxp, hmnp, hreq, hdreq]

/-- **Exact Lowering Soundness & Completeness**: on any schema in `isDecidableFragment`, under any
specification enabling `applicator` and `validation` (including Draft 2020-12 and v1),
`(lowerSchema s).eval v` equals `evalFastNoAnnot spec.vocabularies s v` on EVERY `v : Value`! -/
theorem lowerSchemaAux_eval_eq (vocabs : Vocabularies)
    (happ : vocabs.applicator = true) (hval : vocabs.validation = true)
    (n : Nat) (s : Schema) (hsz : s.size ≤ n) (hdec : isDecidableFragment s = true) (v : Value) :
    (lowerSchemaAux n s).eval v = evalFastNoAnnot vocabs s v := by
  induction n generalizing s v with
  | zero => have := Schema.size_pos s; omega
  | succ k ih =>
    cases s with
    | bool b =>
      rw [evalFastNoAnnot.eq_def]
      cases b <;> rfl
    | obj o =>
      rw [isDecidableFragment_obj_unfold, objIsDecidable_unfold] at hdec
      simp only [Bool.and_eq_true] at hdec
      rcases hdec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hpat⟩, hpatP⟩, hpn⟩,
        hcont⟩, _⟩, _⟩, huniq⟩, _⟩, _⟩, hall⟩, hany⟩, hone⟩, hnot⟩, hif⟩, hth⟩, hel⟩,
        hdep⟩, hpre⟩, hit⟩, hprop⟩, hadd⟩
      have hpatN : o.pattern = none := Option.isNone_iff_eq_none.mp hpat
      have hpatPN : o.patternProperties = none := Option.isNone_iff_eq_none.mp hpatP
      have hpnN : o.propertyNames = none := Option.isNone_iff_eq_none.mp hpn
      have hcontN : o.contains = none := Option.isNone_iff_eq_none.mp hcont
      have huniqN : o.uniqueItems = none := Option.isNone_iff_eq_none.mp huniq
      simp only [lowerSchemaAux, Form.eval_bigAnd, List.all_append]
      rw [lowerValForms_eval_eq vocabs hval o hpatN huniqN v]
      rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcontN, hpatPN, hpnN]
      have ihSub : ∀ (sub : Schema), sub.size < (Schema.obj o).size → isDecidableFragment sub = true →
          ∀ w, (lowerSchemaAux k sub).eval w = evalFastNoAnnot vocabs sub w :=
        fun sub hlt hd w => ih sub (by omega) hd w
      have hAll : (match o.allOf with | none => [] | some subs => subs.map (lowerSchemaAux k)).all (·.eval v) =
          (match o.allOf with | none => true | some subs => subs.all (evalFastNoAnnot vocabs · v)) := by
        cases ha : o.allOf with
        | none => rfl
        | some subs =>
          rw [ha] at hall; simp only [List.all_map]
          exact list_all_congr_mem fun sub hm => ihSub sub (obj_size_allOf_lt ha hm) (listDec_mem hall hm) v
      have hAny : (match o.anyOf with | none => [] | some subs => [Form.bigOr (subs.map (lowerSchemaAux k))]).all (·.eval v) =
          (match o.anyOf with | none => true | some subs => subs.any (evalFastNoAnnot vocabs · v)) := by
        cases ha : o.anyOf with
        | none => rfl
        | some subs =>
          rw [ha] at hany
          simp only [List.all_cons, List.all_nil, Bool.and_true, Form.eval_bigOr, List.any_map]
          exact list_any_congr_mem fun sub hm => ihSub sub (obj_size_anyOf_lt ha hm) (listDec_mem hany hm) v
      have hOne : (match o.oneOf with | none => [] | some subs => [encodeOneOf (subs.map (lowerSchemaAux k))]).all (·.eval v) =
          (match o.oneOf with | none => true | some subs => subs.countP (evalFastNoAnnot vocabs · v) == 1) := by
        cases ha : o.oneOf with
        | none => rfl
        | some subs =>
          rw [ha] at hone
          simp only [List.all_cons, List.all_nil, Bool.and_true, encodeOneOf_eval, List.countP_map]
          congr 1
          exact List.countP_congr fun sub hm => by
            simp only [Function.comp_apply, ihSub sub (obj_size_oneOf_lt ha hm) (listDec_mem hone hm) v]
      have hNot : (match o.«not» with | none => [] | some sub => [Form.not (lowerSchemaAux k sub)]).all (·.eval v) =
          (match o.«not» with | none => true | some sub => !(evalFastNoAnnot vocabs sub v)) := by
        cases ha : o.«not» with
        | none => rfl
        | some sub =>
          rw [ha] at hnot
          simp only [List.all_cons, List.all_nil, Bool.and_true, Form.eval,
            ihSub sub (obj_size_not_lt ha) hnot v]
      have hIte : (match o.«if» with
          | none => []
          | some ifS =>
            let fIf := lowerSchemaAux k ifS
            let fThen := match o.«then» with | none => Form.top | some tS => lowerSchemaAux k tS
            let fElse := match o.«else» with | none => Form.top | some eS => lowerSchemaAux k eS
            [Form.and (Form.or (Form.not fIf) fThen) (Form.or fIf fElse)]).all (·.eval v) =
          (match o.«if» with
           | none => true
           | some ifS =>
             if evalFastNoAnnot vocabs ifS v then
               match o.«then» with | none => true | some s => evalFastNoAnnot vocabs s v
             else
               match o.«else» with | none => true | some s => evalFastNoAnnot vocabs s v) := by
        cases ha : o.«if» with
        | none => rfl
        | some ifS =>
          rw [ha] at hif
          simp only [List.all_cons, List.all_nil, Bool.and_true, Form.eval,
            ihSub ifS (obj_size_if_lt ha) hif v]
          cases evalFastNoAnnot vocabs ifS v with
          | true =>
            simp only [Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_true, ↓reduceIte]
            cases ht : o.«then» with
            | none => rfl
            | some tS => rw [ht] at hth; exact ihSub tS (obj_size_then_lt ht) hth v
          | false =>
            simp only [Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            cases he : o.«else» with
            | none => rfl
            | some eS => rw [he] at hel; exact ihSub eS (obj_size_else_lt he) hel v
      have hDep : (match o.dependentSchemas with
          | none => []
          | some deps => deps.map fun (p : String × Schema) =>
              Form.or (Form.not (Form.hasType .object)) (Form.or (Form.not (Form.objHasKey p.1)) (lowerSchemaAux k p.2))).all (·.eval v) =
          (match v with
           | .obj fs => match o.dependentSchemas with
               | none => true
               | some deps => deps.all fun (p, sub) =>
                   if (Value.lookupField fs p).isSome then evalFastNoAnnot vocabs sub (.obj fs) else true
           | _ => true) := by
        cases ha : o.dependentSchemas with
        | none => cases v <;> rfl
        | some deps =>
          rw [ha] at hdep
          cases v with
          | null | bool _ | num _ | str _ | arr _ =>
            simp only [List.all_map, List.all_eq_true]; intro p _; simp [Form.eval, SimpleType.matchesB]
          | obj fs =>
            simp only [List.all_map]
            apply list_all_congr_mem
            intro p hm
            rcases p with ⟨pk, sub⟩
            simp only [Function.comp_apply, Form.eval, SimpleType.matchesB, Bool.not_true, Bool.false_or,
              ihSub sub (obj_size_dep_lt ha hm) (assocDec_mem hdep hm) (.obj fs)]
            cases (Value.lookupField fs pk).isSome <;> rfl
      have hPre : (match o.prefixItems with | none => [] | some ps => lowerPrefix (lowerSchemaAux k) 0 ps).all (·.eval v) =
          (match v with
           | .arr xs => match o.prefixItems with | none => true | some ps => prefixItemsFast (evalFastNoAnnot vocabs) ps xs
           | _ => true) := by
        cases ha : o.prefixItems with
        | none => cases v <;> rfl
        | some ps =>
          rw [ha] at hpre
          cases v with
          | null | bool _ | num _ | str _ | obj _ =>
            exact lowerPrefix_eval_nonArr (lowerSchemaAux k) ps 0 (fun xs h => by cases h)
          | arr xs =>
            have hpx := lowerPrefix_eval_eq (lowerSchemaAux k) (evalFastNoAnnot vocabs) ps
              (fun sub hm x => ihSub sub (obj_size_prefix_lt ha hm) (listDec_mem hpre hm) x) xs 0
            simpa [List.drop_zero] using hpx
      have hIt : (match o.items with
          | none => []
          | some itemS =>
            let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
            [Form.arrTail startIdx (lowerSchemaAux k itemS)]).all (·.eval v) =
          (match v with
           | .arr xs => match o.items with
               | none => true
               | some itemS =>
                 let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
                 (xs.drop startIdx).all (evalFastNoAnnot vocabs itemS)
           | _ => true) := by
        cases ha : o.items with
        | none => cases v <;> rfl
        | some itemS =>
          rw [ha] at hit
          cases v with
          | null | bool _ | num _ | str _ | obj _ => simp [Form.eval]
          | arr xs =>
            simp only [List.all_cons, List.all_nil, Bool.and_true, Form.eval]
            exact list_all_congr_mem fun item _ => ihSub itemS (obj_size_items_lt ha) hit item
      have hProp : (match o.properties with
          | none => []
          | some props => props.map fun (p : String × Schema) => Form.objProp p.1 (lowerSchemaAux k p.2)).all (·.eval v) =
          (match v with
           | .obj fs => match o.properties with
               | none => true
               | some props => props.all fun (k, sub) =>
                   match Value.lookupField fs k with | none => true | some val => evalFastNoAnnot vocabs sub val
           | _ => true) := by
        cases ha : o.properties with
        | none => cases v <;> rfl
        | some props =>
          rw [ha] at hprop
          cases v with
          | null | bool _ | num _ | str _ | arr _ =>
            simp only [List.all_map, List.all_eq_true]; intro p _; simp [Form.eval]
          | obj fs =>
            simp only [List.all_map]
            apply list_all_congr_mem
            intro p hm
            rcases p with ⟨pk, sub⟩
            simp only [Function.comp_apply, Form.eval]
            cases Value.lookupField fs pk with
            | none => rfl
            | some val => exact ihSub sub (obj_size_props_lt ha hm) (assocDec_mem hprop hm) val
      have hAdd : (match o.additionalProperties with
          | none => []
          | some addS =>
            let cov := (o.properties.getD []).map Prod.fst
            [Form.objAddProps cov (lowerSchemaAux k addS)]).all (·.eval v) =
          (match v with
           | .obj fs => match o.additionalProperties with
               | none => true
               | some addS =>
                 let propList := o.properties.getD []
                 let patList := o.patternProperties.getD []
                 let isCovered (k : String) : Bool :=
                   propList.any (fun (pk, _) => pk == k) || patList.any (fun (pat, _) => Regex.test pat k)
                 fs.all fun (k, val) => if isCovered k then true else evalFastNoAnnot vocabs addS val
           | _ => true) := by
        cases ha : o.additionalProperties with
        | none => cases v <;> rfl
        | some addS =>
          rw [ha] at hadd
          cases v with
          | null | bool _ | num _ | str _ | arr _ => simp [Form.eval]
          | obj fs =>
            simp only [List.all_cons, List.all_nil, Bool.and_true, Form.eval, hpatPN,
              Option.getD_none, List.any_nil, Bool.or_false]
            apply list_all_congr_mem
            intro ⟨pk, val⟩ _
            have hcov : ((o.properties.getD []).map Prod.fst).contains pk =
                (o.properties.getD []).any (fun (k', _) => k' == pk) := by
              simp only [List.contains_eq_any_beq, List.any_map]
              apply list_any_congr_mem
              intro ⟨k', _⟩ _
              exact Bool.eq_iff_iff.mpr (by simp only [Function.comp_apply, beq_iff_eq]; exact eq_comm)
            rw [hcov]
            split
            · rfl
            · exact ihSub addS (obj_size_addProps_lt ha) hadd val
      rw [hAll, hAny, hOne, hNot, hIte, hDep, hPre, hIt, hProp, hAdd]
      have hand : ∀ {a₁ a₂ b₁ b₂ : Bool}, a₁ = a₂ → b₁ = b₂ → (a₁ && b₁) = (a₂ && b₂) := by
        intro _ _ _ _ h1 h2; rw [h1, h2]
      cases v with
      | null | bool _ | num _ | str _ =>
        simp only [Bool.and_true, Bool.and_assoc]
        exact hand rfl (hand (by cases o.allOf <;> rfl) (hand (by cases o.anyOf <;> rfl)
          (hand (by cases o.oneOf <;> rfl) (hand (by cases o.«not» <;> rfl) (by cases o.«if» <;> rfl)))))
      | arr xs =>
        simp only [Bool.and_true, Bool.and_assoc]
        exact hand rfl (hand (by cases o.allOf <;> rfl) (hand (by cases o.anyOf <;> rfl)
          (hand (by cases o.oneOf <;> rfl) (hand (by cases o.«not» <;> rfl)
            (hand (by cases o.«if» <;> rfl) (hand (by cases o.prefixItems <;> rfl) (by cases o.items <;> rfl)))))))
      | obj fs =>
        simp only [hpatPN, Bool.and_true, Bool.and_assoc]
        exact hand rfl (hand (by cases o.allOf <;> rfl) (hand (by cases o.anyOf <;> rfl)
          (hand (by cases o.oneOf <;> rfl) (hand (by cases o.«not» <;> rfl)
            (hand (by cases o.«if» <;> rfl) (hand (by cases o.dependentSchemas <;> rfl)
              (hand (by cases o.properties <;> rfl) (by cases o.additionalProperties <;> rfl))))))))

theorem lowerSchema_eval_eq (vocabs : Vocabularies)
    (happ : vocabs.applicator = true) (hval : vocabs.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true) (v : Value) :
    (lowerSchema s).eval v = evalFastNoAnnot vocabs s v :=
  lowerSchemaAux_eval_eq vocabs happ hval s.size s (Nat.le_refl _) hdec v

theorem lowerSchema_eval_iff_validatesClosed (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true) (v : Value) :
    (lowerSchema s).eval v = true ↔ ValidatesClosed spec s v := by
  rw [lowerSchema_eval_eq spec.vocabularies happ hval s hdec v,
      evalFastNoAnnot_iff_validatesClosed spec s v
        (isDecidableFragment_mayNeedAnnotations hdec)
        (isDecidableFragment_noSubVocabSwitch hdec)]

/-! ### Section 2: Tag-Partitioned DNF Normalization (`JsonTag`, `Lit`, `toDNF`)

Every JSON value belongs to exactly one of the 6 disjoint `JsonTag`s (`null`, `bool`, `num`,
`str`, `arr`, `obj`). Given a fixed `tag`, `toDNF tag pol f` converts `f` (or `¬f` when
`pol = false`) into an exact disjunction of conjunctions of tag-specific literals `Lit`.
Crucially, every container literal emitted by `toDNF tag pol f` has child formula depth
strictly smaller than `f.depth` — including negated container constants `¬isConst (.arr es)`
and `¬isConst (.obj fs)`.
-/

/-- The 6 disjoint runtime tags of JSON values. -/
inductive JsonTag where
  | null
  | bool
  | num
  | str
  | arr
  | obj
deriving DecidableEq, Repr

/-- Runtime tag of a JSON `Value`. -/
def valueTag : Value → JsonTag
  | .null => .null
  | .bool _ => .bool
  | .num _ => .num
  | .str _ => .str
  | .arr _ => .arr
  | .obj _ => .obj

/-- Exhaustive list of all 6 JSON value tags. -/
def allTags : List JsonTag := [.null, .bool, .num, .str, .arr, .obj]

theorem valueTag_mem_allTags (v : Value) : valueTag v ∈ allTags := by
  cases v <;> simp [valueTag, allTags]

theorem valueTag_of_eqv {v1 v2 : Value} (h : v1.eqv v2) : valueTag v1 = valueTag v2 := by
  cases v1 <;> cases v2 <;> try rfl
  all_goals (rw [Value.eqv.eq_def] at h; exact False.elim h)

theorem valueTag_canonicalWF (v : Value) : valueTag (canonicalWF v) = valueTag v :=
  valueTag_of_eqv (canonicalWF_eqv v)

/-- Atomic literals in tag-partitioned DNF cubes. -/
inductive Lit where
  | posConst (c : Value)
  | numLe (d : Decimal)
  | numLt (d : Decimal)
  | numGe (d : Decimal)
  | numGt (d : Decimal)
  | numMult (d : Decimal)
  | numNotMult (d : Decimal)
  | numNeq (d : Decimal)
  | strMinLen (k : Nat)
  | strMaxLen (k : Nat)
  | strNeq (s : String)
  | arrMinLen (k : Nat)
  | arrMaxLen (k : Nat)
  | arrElem (idx : Nat) (f : Form)
  | arrTail (start : Nat) (f : Form)
  | arrExistsTail (start : Nat) (f : Form)
  | objMinProps (k : Nat)
  | objMaxProps (k : Nat)
  | objHasKey (k : String)
  | objNotHasKey (k : String)
  | objProp (k : String) (f : Form)
  | objAddProps (cov : List String) (f : Form)
  | objExistsAdd (cov : List String) (f : Form)
deriving Repr

/-- Evaluate a literal on a JSON `Value`. -/
def Lit.eval : Lit → Value → Bool
  | .posConst c, v => v.eqvB c
  | .numLe d, .num n => n.bleFast d
  | .numLt d, .num n => n.bltFast d
  | .numGe d, .num n => d.bleFast n
  | .numGt d, .num n => d.bltFast n
  | .numMult d, .num n => n.isMultipleOfB d
  | .numNotMult d, .num n => !n.isMultipleOfB d
  | .numNeq d, .num n => !n.beqFast d
  | .strMinLen k, .str s => decide (k ≤ s.length)
  | .strMaxLen k, .str s => decide (s.length ≤ k)
  | .strNeq t, .str s => s != t
  | .arrMinLen k, .arr xs => decide (k ≤ xs.length)
  | .arrMaxLen k, .arr xs => decide (xs.length ≤ k)
  | .arrElem idx f, .arr xs => match xs[idx]? with | none => true | some x => f.eval x
  | .arrTail start f, .arr xs => (xs.drop start).all f.eval
  | .arrExistsTail start f, .arr xs => (xs.drop start).any f.eval
  | .objMinProps k, .obj fs => decide (k ≤ fs.length)
  | .objMaxProps k, .obj fs => decide (fs.length ≤ k)
  | .objHasKey k, .obj fs => (Value.lookupField fs k).isSome
  | .objNotHasKey k, .obj fs => !(Value.lookupField fs k).isSome
  | .objProp k f, .obj fs => match Value.lookupField fs k with | none => true | some x => f.eval x
  | .objAddProps cov f, .obj fs => fs.all fun (k, val) => if cov.contains k then true else f.eval val
  | .objExistsAdd cov f, .obj fs => fs.any fun (k, val) => !cov.contains k && f.eval val
  | _, _ => true

/-- Whether a literal belongs strictly to `tag` (or is `posConst`). -/
def Lit.matchesTag (tag : JsonTag) : Lit → Bool
  | .posConst _ => true
  | .numLe _ | .numLt _ | .numGe _ | .numGt _ | .numMult _ | .numNotMult _ | .numNeq _ =>
      tag == .num
  | .strMinLen _ | .strMaxLen _ | .strNeq _ =>
      tag == .str
  | .arrMinLen _ | .arrMaxLen _ | .arrElem _ _ | .arrTail _ _ | .arrExistsTail _ _ =>
      tag == .arr
  | .objMinProps _ | .objMaxProps _ | .objHasKey _ | .objNotHasKey _
  | .objProp _ _ | .objAddProps _ _ | .objExistsAdd _ _ =>
      tag == .obj

/-- Strict upper bound on any nested child `Form` depth inside a literal (`0` if none). -/
def Lit.childDepth : Lit → Nat
  | .arrElem _ f | .arrTail _ f | .arrExistsTail _ f
  | .objProp _ f | .objAddProps _ f | .objExistsAdd _ f => f.depth + 1
  | _ => 0

/-- `Lit.eval` is invariant under `Value.eqv` on `WellFormed` values. -/
theorem Lit.eval_of_eqv (l : Lit) {v1 v2 : Value}
    (hw1 : v1.WellFormed) (hw2 : v2.WellFormed) (heqv : v1.eqv v2) :
    l.eval v1 = l.eval v2 := by
  cases l with
  | posConst c => exact Form.eval_of_eqv (.isConst c) hw1 hw2 heqv
  | numLe d =>
    have h := Form.eval_of_eqv (.numLe d) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | numLt d =>
    have h := Form.eval_of_eqv (.numLt d) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | numGe d =>
    have h := Form.eval_of_eqv (.numGe d) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | numGt d =>
    have h := Form.eval_of_eqv (.numGt d) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | numMult d =>
    have h := Form.eval_of_eqv (.numMult d) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | numNotMult d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    have h := Form.eval_of_eqv (.numMult d) hw1 hw2 heqv
    simp only [Form.eval] at h
    simp only [Lit.eval, h]
  | numNeq d =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv
    simp only [Lit.eval]
    congr 1
    exact Bool.eq_iff_iff.mpr (by
      rw [Decimal.beqFast_iff_eqv, Decimal.beqFast_iff_eqv]
      exact ⟨fun h => Decimal.eqv_trans (Decimal.eqv_symm heqv) h,
             fun h => Decimal.eqv_trans heqv h⟩)
  | strMinLen k =>
    have h := Form.eval_of_eqv (.strMinLen k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | strMaxLen k =>
    have h := Form.eval_of_eqv (.strMaxLen k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | strNeq t =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    rw [Value.eqv.eq_def] at heqv; subst heqv; rfl
  | arrMinLen k =>
    have h := Form.eval_of_eqv (.arrMinLen k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | arrMaxLen k =>
    have h := Form.eval_of_eqv (.arrMaxLen k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | arrElem idx f =>
    have h := Form.eval_of_eqv (.arrElem idx f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | arrTail start f =>
    have h := Form.eval_of_eqv (.arrTail start f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | arrExistsTail start f =>
    have h := Form.eval_of_eqv (.arrExistsTail start f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    exact h
  | objMinProps k =>
    have h := Form.eval_of_eqv (.objMinProps k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | objMaxProps k =>
    have h := Form.eval_of_eqv (.objMaxProps k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | objHasKey k =>
    have h := Form.eval_of_eqv (.objHasKey k) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | objNotHasKey k =>
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    have h := Form.eval_of_eqv (.objHasKey k) hw1 hw2 heqv
    simp only [Form.eval] at h
    simp only [Lit.eval, h]
  | objProp k f =>
    have h := Form.eval_of_eqv (.objProp k f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | objAddProps cov f =>
    have h := Form.eval_of_eqv (.objAddProps cov f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals exact h
  | objExistsAdd cov f =>
    have h := Form.eval_of_eqv (.objExistsAdd cov f) hw1 hw2 heqv
    cases v1 <;> cases v2 <;> try (rw [Value.eqv.eq_def] at heqv; exact False.elim heqv)
    all_goals try rfl
    exact h

/-- Conjoin two DNFs by cartesian product of cubes. -/
def dnfAnd (a b : List (List Lit)) : List (List Lit) :=
  a.flatMap fun c1 => b.map fun c2 => c1 ++ c2

/-- Evaluate a DNF (disjunction of conjunctions of literals). -/
def dnfEval (dnf : List (List Lit)) (v : Value) : Bool :=
  dnf.any fun cube => cube.all (Lit.eval · v)

theorem dnfEval_append (a b : List (List Lit)) (v : Value) :
    dnfEval (a ++ b) v = (dnfEval a v || dnfEval b v) := by
  simp [dnfEval, List.any_append]

theorem dnfEval_and (a b : List (List Lit)) (v : Value) :
    dnfEval (dnfAnd a b) v = (dnfEval a v && dnfEval b v) := by
  unfold dnfEval dnfAnd
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, Bool.and_eq_true]
  constructor
  · rintro ⟨c, ⟨c1, hc1, c2, hc2, rfl⟩, hall⟩
    rw [List.all_append, Bool.and_eq_true] at hall
    exact ⟨⟨c1, hc1, hall.1⟩, ⟨c2, hc2, hall.2⟩⟩
  · rintro ⟨⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩
    exact ⟨c1 ++ c2, ⟨c1, hc1, c2, hc2, rfl⟩, by rw [List.all_append, Bool.and_eq_true]; exact ⟨h1, h2⟩⟩

theorem dnfAnd_mem_lit {a b : List (List Lit)} {c : List Lit} {l : Lit}
    (hc : c ∈ dnfAnd a b) (hl : l ∈ c) :
    (∃ c1 ∈ a, l ∈ c1) ∨ (∃ c2 ∈ b, l ∈ c2) := by
  simp only [dnfAnd, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨c1, hc1, c2, hc2, rfl⟩
  rcases List.mem_append.mp hl with h1 | h2
  · exact Or.inl ⟨c1, hc1, h1⟩
  · exact Or.inr ⟨c2, hc2, h2⟩

private theorem decimal_isIntegerB_eq_isMultipleOfB (n : Decimal) :
    n.isIntegerB = n.isMultipleOfB ⟨1, 0⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [Decimal.isIntegerB_iff, Decimal.isMultipleOfB_iff n ⟨1, 0⟩ (by decide)]
  simp only [Decimal.isInteger, Decimal.isMultipleOf, Decimal.pow10_zero, Int.one_mul, Int.mul_one]

/-- Tag-partitioned DNF normalizer: for any `WellFormed` value `v` with `valueTag v = tag`,
`dnfEval (toDNF tag pol f) v = (if pol then f.eval v else !f.eval v)`. -/
def toDNF (tag : JsonTag) (pol : Bool) : Form → List (List Lit)
  | .top => if pol then [[]] else []
  | .bot => if pol then [] else [[]]
  | .not f => toDNF tag (!pol) f
  | .and f g =>
      if pol then dnfAnd (toDNF tag true f) (toDNF tag true g)
      else toDNF tag false f ++ toDNF tag false g
  | .or f g =>
      if pol then toDNF tag true f ++ toDNF tag true g
      else dnfAnd (toDNF tag false f) (toDNF tag false g)
  | .hasType t =>
      match t, tag with
      | .null, .null | .boolean, .bool | .number, .num
      | .string, .str | .array, .arr | .object, .obj =>
          if pol then [[]] else []
      | .integer, .num =>
          if pol then [[.numMult ⟨1, 0⟩]] else [[.numNotMult ⟨1, 0⟩]]
      | _, _ =>
          if pol then [] else [[]]
  | .isConst c =>
      if pol then
        if valueTag c == tag then [[.posConst c]] else []
      else
        if valueTag c != tag then [[]]
        else match c with
        | .null => []
        | .bool b => [[.posConst (.bool (!b))]]
        | .num d => [[.numNeq d]]
        | .str s => [[.strNeq s]]
        | .arr es =>
            [[.arrMinLen (es.length + 1)]] ++
            (if es.length == 0 then [] else [[.arrMaxLen (es.length - 1)]]) ++
            es.zipIdx.map fun (e, i) => [.arrMinLen (i + 1), .arrElem i (.not (.isConst e))]
        | .obj fs =>
            let fs' := dedupFields fs
            [[.objExistsAdd (fs'.map Prod.fst) .top]] ++
            fs'.flatMap fun (k, val) =>
              [[.objNotHasKey k], [.objHasKey k, .objProp k (.not (.isConst val))]]
  | .numLe d =>
      match tag with
      | .num => if pol then [[.numLe d]] else [[.numGt d]]
      | _ => if pol then [[]] else []
  | .numLt d =>
      match tag with
      | .num => if pol then [[.numLt d]] else [[.numGe d]]
      | _ => if pol then [[]] else []
  | .numGe d =>
      match tag with
      | .num => if pol then [[.numGe d]] else [[.numLt d]]
      | _ => if pol then [[]] else []
  | .numGt d =>
      match tag with
      | .num => if pol then [[.numGt d]] else [[.numLe d]]
      | _ => if pol then [[]] else []
  | .numMult d =>
      match tag with
      | .num =>
          if d.mantissa ≤ 0 then (if pol then [] else [[]])
          else if pol then [[.numMult d]] else [[.numNotMult d]]
      | _ => if pol then [[]] else []
  | .strMinLen k =>
      match tag with
      | .str =>
          if pol then [[.strMinLen k]]
          else if k == 0 then [] else [[.strMaxLen (k - 1)]]
      | _ => if pol then [[]] else []
  | .strMaxLen k =>
      match tag with
      | .str => if pol then [[.strMaxLen k]] else [[.strMinLen (k + 1)]]
      | _ => if pol then [[]] else []
  | .arrMinLen k =>
      match tag with
      | .arr =>
          if pol then [[.arrMinLen k]]
          else if k == 0 then [] else [[.arrMaxLen (k - 1)]]
      | _ => if pol then [[]] else []
  | .arrMaxLen k =>
      match tag with
      | .arr => if pol then [[.arrMaxLen k]] else [[.arrMinLen (k + 1)]]
      | _ => if pol then [[]] else []
  | .arrElem i f =>
      match tag with
      | .arr => if pol then [[.arrElem i f]] else [[.arrMinLen (i + 1), .arrElem i (.not f)]]
      | _ => if pol then [[]] else []
  | .arrTail start f =>
      match tag with
      | .arr => if pol then [[.arrTail start f]] else [[.arrExistsTail start (.not f)]]
      | _ => if pol then [[]] else []
  | .arrExistsTail start f =>
      match tag with
      | .arr => if pol then [[.arrExistsTail start f]] else [[.arrTail start (.not f)]]
      | _ => if pol then [] else [[]]
  | .objMinProps k =>
      match tag with
      | .obj =>
          if pol then [[.objMinProps k]]
          else if k == 0 then [] else [[.objMaxProps (k - 1)]]
      | _ => if pol then [[]] else []
  | .objMaxProps k =>
      match tag with
      | .obj => if pol then [[.objMaxProps k]] else [[.objMinProps (k + 1)]]
      | _ => if pol then [[]] else []
  | .objHasKey k =>
      match tag with
      | .obj => if pol then [[.objHasKey k]] else [[.objNotHasKey k]]
      | _ => if pol then [[]] else []
  | .objProp k f =>
      match tag with
      | .obj => if pol then [[.objProp k f]] else [[.objHasKey k, .objProp k (.not f)]]
      | _ => if pol then [[]] else []
  | .objAddProps cov f =>
      match tag with
      | .obj => if pol then [[.objAddProps cov f]] else [[.objExistsAdd cov (.not f)]]
      | _ => if pol then [[]] else []
  | .objExistsAdd cov f =>
      match tag with
      | .obj => if pol then [[.objExistsAdd cov f]] else [[.objAddProps cov (.not f)]]
      | _ => if pol then [] else [[]]

/-- Every literal emitted by `toDNF tag pol f` matches `tag` and has `childDepth ≤ f.depth`. -/
theorem toDNF_props (tag : JsonTag) (pol : Bool) (f : Form) :
    ∀ c ∈ toDNF tag pol f, ∀ l ∈ c, l.matchesTag tag = true ∧ l.childDepth ≤ f.depth := by
  induction f generalizing pol with
  | top | bot =>
    intro c hc l hl
    cases pol <;> simp [toDNF] at hc <;> subst hc <;> cases hl
  | not f ih =>
    intro c hc l hl
    exact ih (!pol) c hc l hl
  | and f g ihf ihg =>
    intro c hc l hl
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte] at hc
      rcases dnfAnd_mem_lit hc hl with ⟨c1, hc1, hl1⟩ | ⟨c2, hc2, hl2⟩
      · have ⟨hm, hd⟩ := ihf true c1 hc1 l hl1
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_left _ _)⟩
      · have ⟨hm, hd⟩ := ihg true c2 hc2 l hl2
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_right _ _)⟩
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hc
      rcases hc with hc1 | hc2
      · have ⟨hm, hd⟩ := ihf false c hc1 l hl
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_left _ _)⟩
      · have ⟨hm, hd⟩ := ihg false c hc2 l hl
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_right _ _)⟩
  | or f g ihf ihg =>
    intro c hc l hl
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte, List.mem_append] at hc
      rcases hc with hc1 | hc2
      · have ⟨hm, hd⟩ := ihf true c hc1 l hl
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_left _ _)⟩
      · have ⟨hm, hd⟩ := ihg true c hc2 l hl
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_right _ _)⟩
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte] at hc
      rcases dnfAnd_mem_lit hc hl with ⟨c1, hc1, hl1⟩ | ⟨c2, hc2, hl2⟩
      · have ⟨hm, hd⟩ := ihf false c1 hc1 l hl1
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_left _ _)⟩
      · have ⟨hm, hd⟩ := ihg false c2 hc2 l hl2
        exact ⟨hm, Nat.le_trans hd (Nat.le_max_right _ _)⟩
  | hasType t =>
    intro c hc l hl
    cases t <;> cases tag <;> cases pol <;>
      simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; try (subst hl; exact ⟨rfl, Nat.zero_le _⟩))
  | isConst v0 =>
    intro c hc l hl
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte] at hc
      split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact ⟨rfl, Nat.zero_le _⟩
      · cases hc
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases htg : valueTag v0 = tag
      · have hne : (valueTag v0 != tag) = false := by simp [htg]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
        cases v0 with
        | null => cases hc
        | bool b =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
          exact ⟨rfl, Nat.zero_le _⟩
        | num d =>
          simp only [valueTag] at htg; subst htg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
          exact ⟨rfl, Nat.zero_le _⟩
        | str s =>
          simp only [valueTag] at htg; subst htg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
          exact ⟨rfl, Nat.zero_le _⟩
        | arr es =>
          simp only [valueTag] at htg; subst htg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
          rcases hc with (rfl | hlen0) | ⟨⟨e, i⟩, hmem, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
            exact ⟨rfl, Nat.zero_le _⟩
          · split at hlen0
            · cases hlen0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen0; subst hlen0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
              exact ⟨rfl, Nat.zero_le _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact ⟨rfl, Nat.zero_le _⟩
            · have hzip := List.mem_zipIdx hmem
              have heMem : e ∈ es := by
                have hlt : i - 0 < es.length := by omega
                have hget : es[i - 0] = e := hzip.2.2.symm
                exact hget ▸ List.getElem_mem hlt
              have hlt := valueDepth_lt_arr heMem
              exact ⟨rfl, by simp only [Lit.childDepth, Form.depth]; omega⟩
        | obj fs =>
          simp only [valueTag] at htg; subst htg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hc
          rcases hc with rfl | ⟨⟨k, val⟩, hmem, hsub⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
            refine ⟨rfl, ?_⟩
            simp only [Lit.childDepth, Form.depth]
            rw [valueDepth]; omega
          · rcases hsub with rfl | rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
              exact ⟨rfl, Nat.zero_le _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact ⟨rfl, Nat.zero_le _⟩
              · have hlt := valueDepth_lt_obj (dedupFields_mem_subset hmem)
                exact ⟨rfl, by simp only [Lit.childDepth, Form.depth]; omega⟩
      · have hne : (valueTag v0 != tag) = true := by simp [htg]
        simp only [hne, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; cases hl
  | numLe d | numLt d | numGe d | numGt d =>
    intro c hc l hl
    cases tag <;> cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; try (subst hl; exact ⟨rfl, Nat.zero_le _⟩))
  | numMult d =>
    intro c hc l hl
    cases tag with
    | num =>
      simp only [toDNF] at hc
      split at hc
      · cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; cases hl
      · cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
        all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩)
    | null | bool | str | arr | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | strMinLen k =>
    intro c hc l hl
    cases tag with
    | str =>
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte] at hc
        split at hc
        · cases hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
    | null | bool | num | arr | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | strMaxLen k =>
    intro c hc l hl
    cases tag <;> cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; try (subst hl; exact ⟨rfl, Nat.zero_le _⟩))
  | arrMinLen k =>
    intro c hc l hl
    cases tag with
    | arr =>
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte] at hc
        split at hc
        · cases hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
    | null | bool | num | str | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | arrMaxLen k =>
    intro c hc l hl
    cases tag <;> cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; try (subst hl; exact ⟨rfl, Nat.zero_le _⟩))
  | arrElem i f =>
    intro c hc l hl
    cases tag with
    | arr =>
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
        exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨rfl, Nat.zero_le _⟩
        · exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩
    | null | bool | num | str | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | arrTail start f | arrExistsTail start f =>
    intro c hc l hl
    cases tag with
    | arr =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩)
    | null | bool | num | str | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | objMinProps k =>
    intro c hc l hl
    cases tag with
    | obj =>
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte] at hc
        split at hc
        · cases hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, Nat.zero_le _⟩
    | null | bool | num | str | arr =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | objMaxProps k | objHasKey k =>
    intro c hc l hl
    cases tag <;> cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; try (subst hl; exact ⟨rfl, Nat.zero_le _⟩))
  | objProp k f =>
    intro c hc l hl
    cases tag with
    | obj =>
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
        exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨rfl, Nat.zero_le _⟩
        · exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩
    | null | bool | num | str | arr =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl
  | objAddProps cov f | objExistsAdd cov f =>
    intro c hc l hl
    cases tag with
    | obj =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      all_goals (subst hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨rfl, by simp [Lit.childDepth, Form.depth]; omega⟩)
    | null | bool | num | str | arr =>
      cases pol <;> simp only [toDNF, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; cases hl

private theorem bool_not_eq_true_iff (b : Bool) : (!b) = true ↔ ¬(b = true) := by
  cases b <;> decide

private theorem neg_eqv_arr_iff (xs es : List Value) :
    (!((Value.arr xs).eqvB (Value.arr es))) = true ↔
      (es.length + 1 ≤ xs.length) ∨
      (es.length ≠ 0 ∧ xs.length ≤ es.length - 1) ∨
      ∃ e i, (e, i) ∈ es.zipIdx ∧ i + 1 ≤ xs.length ∧
        (match xs[i]? with | none => true | some x => !(x.eqvB e)) = true := by
  rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv, Value.eqv.eq_def]
  constructor
  · intro hne
    by_cases hlen : xs.length = es.length
    · have hex : ∃ i, ∃ (h1 : i < xs.length) (h2 : i < es.length), ¬xs[i].eqv es[i] := by
        by_cases hall : ∀ i (h1 : i < xs.length) (h2 : i < es.length), xs[i].eqv es[i]
        · exact absurd ⟨hlen, hall⟩ hne
        · exact Classical.not_forall.mp hall |> fun ⟨i, hi⟩ =>
            Classical.not_forall.mp hi |> fun ⟨h1, h2⟩ =>
            Classical.not_forall.mp h2 |> fun ⟨h2', hneq⟩ => ⟨i, h1, h2', hneq⟩
      rcases hex with ⟨i, h1, h2, hneq⟩
      right; right
      refine ⟨es[i], i, ?_, by omega, ?_⟩
      · have := List.getElem_zipIdx (l := es) (i := i) (j := 0) (h := by simpa using h2)
        have hmem : es.zipIdx[i]'(by simpa using h2) ∈ es.zipIdx := List.getElem_mem _
        simpa [this] using hmem
      · rw [List.getElem?_eq_getElem h1]
        rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv]
        exact hneq
    · by_cases hgt : es.length < xs.length
      · left; omega
      · right; left; omega
  · rintro (hgt | ⟨hne0, hlt⟩ | ⟨e, i, hmem, hilt, hne⟩) ⟨hlen, hall⟩
    · omega
    · omega
    · have hzip := List.mem_zipIdx hmem
      have hi2 : i < es.length := by omega
      have hei : es[i] = e := by simpa using hzip.2.2.symm
      have hi1 : i < xs.length := by omega
      rw [List.getElem?_eq_getElem hi1] at hne
      rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv] at hne
      exact hne (hei ▸ hall i hi1 hi2)

private theorem neg_eqv_obj_iff {vfs fs : List (String × Value)} (huniq : Value.UniqueKeys vfs) :
    (!((Value.obj vfs).eqvB (Value.obj fs))) = true ↔
      (vfs.any fun (k, _) => !((dedupFields fs).map Prod.fst).contains k) = true ∨
      ∃ (k : String) (val : Value), (k, val) ∈ dedupFields fs ∧
        ((Value.lookupField vfs k).isSome = false ∨
         ((Value.lookupField vfs k).isSome = true ∧
          (match Value.lookupField vfs k with | none => true | some x => !(x.eqvB val)) = true)) := by
  let fs' := dedupFields fs
  have huniq' : Value.UniqueKeys fs' := dedupFields_uniqueKeys fs
  rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv, Value.eqv_obj_iff]
  constructor
  · intro hnot
    have hex : ∃ k : String, ¬(match Value.lookupField vfs k, Value.lookupField fs k with
        | none, none => True
        | some v1, some v2 => v1.eqv v2
        | _, _ => False) := Classical.not_forall.mp hnot
    rcases hex with ⟨k, hk⟩
    rw [← dedupFields_lookupField fs k] at hk
    cases h1 : Value.lookupField vfs k with
    | none =>
      cases h2 : Value.lookupField fs' k with
      | none => rw [h1, h2] at hk; exact absurd trivial hk
      | some val =>
        right
        refine ⟨k, val, Value.mem_of_lookupField h2, Or.inl (by simp [h1])⟩
    | some v1 =>
      cases h2 : Value.lookupField fs' k with
      | none =>
        left
        rw [List.any_eq_true]
        refine ⟨(k, v1), Value.mem_of_lookupField h1, ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, List.mem_map,
          beq_iff_eq]
        rintro _ ⟨⟨k', val'⟩, hmem', rfl⟩ hkeq
        subst hkeq
        have := Value.lookupField_eq_some_of_uniqueKeys huniq' hmem'
        rw [this] at h2; cases h2
      | some val =>
        rw [h1, h2] at hk
        right
        refine ⟨k, val, Value.mem_of_lookupField h2, Or.inr ⟨by simp [h1], ?_⟩⟩
        simp only [h1, bool_not_eq_true_iff, Value.eqvB_iff_eqv]
        exact hk
  · intro h hall
    rcases h with hextra | ⟨k, val, hmem, hcase⟩
    · rw [List.any_eq_true] at hextra
      rcases hextra with ⟨⟨k, v1⟩, hmem1, hnc⟩
      have h1 := Value.lookupField_eq_some_of_uniqueKeys huniq hmem1
      have hk := hall k
      rw [h1, ← dedupFields_lookupField fs k] at hk
      cases h2 : Value.lookupField fs' k with
      | none => rw [h2] at hk; exact hk
      | some val =>
        have hmem' := Value.mem_of_lookupField h2
        have hcont : (fs'.map Prod.fst).contains k = true := by
          rw [List.contains_eq_any_beq, List.any_eq_true]
          exact ⟨k, List.mem_map.mpr ⟨(k, val), hmem', rfl⟩, beq_self_eq_true k⟩
        dsimp only at hnc
        change (!(fs'.map Prod.fst).contains k) = true at hnc
        rw [hcont] at hnc; cases hnc
    · have h2 := Value.lookupField_eq_some_of_uniqueKeys huniq' hmem
      have hk := hall k
      rw [← dedupFields_lookupField fs k, h2] at hk
      rcases hcase with hnone | ⟨hsome, hne⟩
      · cases h1 : Value.lookupField vfs k with
        | none => rw [h1] at hk; exact hk
        | some _ => rw [h1] at hnone; cases hnone
      · cases h1 : Value.lookupField vfs k with
        | none => rw [h1] at hsome; cases hsome
        | some v1 =>
          rw [h1] at hk hne
          rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv] at hne
          exact hne hk

/-- **Exact DNF Soundness & Completeness**: on every `WellFormed` value `v` with `valueTag v = tag`,
`dnfEval (toDNF tag pol f) v` equals `if pol then f.eval v else !f.eval v`. -/
theorem toDNF_eval (tag : JsonTag) (pol : Bool) (f : Form) {v : Value}
    (hwf : v.WellFormed) (htag : valueTag v = tag) :
    dnfEval (toDNF tag pol f) v = (if pol then f.eval v else !f.eval v) := by
  induction f generalizing pol with
  | top => cases pol <;> rfl
  | bot => cases pol <;> rfl
  | not f ih =>
    simp only [toDNF, Form.eval]
    rw [ih (!pol)]
    cases pol <;> simp
  | and f g ihf ihg =>
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte, dnfEval_and, Form.eval]
      rw [ihf true, ihg true]; rfl
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval_append, Form.eval, Bool.not_and]
      rw [ihf false, ihg false]; rfl
  | or f g ihf ihg =>
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte, dnfEval_append, Form.eval]
      rw [ihf true, ihg true]; rfl
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval_and, Form.eval, Bool.not_or]
      rw [ihf false, ihg false]; rfl
  | hasType t =>
    cases v <;> simp only [valueTag] at htag <;> subst htag <;> cases t <;> cases pol
    all_goals try rfl
    · simp [toDNF, dnfEval, Lit.eval, Form.eval, SimpleType.matchesB, decimal_isIntegerB_eq_isMultipleOfB]
    · simp [toDNF, dnfEval, Lit.eval, Form.eval, SimpleType.matchesB, decimal_isIntegerB_eq_isMultipleOfB]
  | isConst c =>
    cases pol with
    | true =>
      simp only [toDNF, ↓reduceIte, Form.eval]
      by_cases hct : valueTag c = tag
      · simp [hct, dnfEval, Lit.eval]
      · have hbf : (valueTag c == tag) = false := beq_false_of_ne hct
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_nil]
        symm
        rw [Bool.eq_false_iff, ne_eq, Value.eqvB_iff_eqv]
        intro heqv
        exact hct ((valueTag_of_eqv heqv).symm.trans htag)
    | false =>
      simp only [toDNF, Bool.false_eq_true, ↓reduceIte, Form.eval]
      by_cases hct : valueTag c = tag
      · have hne : (valueTag c != tag) = false := by simp [hct]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases c with
        | null =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          simp [dnfEval, Value.eqvB]
        | bool b =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          rename_i b'
          cases b <;> cases b' <;> simp [dnfEval, Lit.eval, Value.eqvB]
        | num d =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          simp [dnfEval, Lit.eval, Value.eqvB]
        | str s =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          simp [dnfEval, Lit.eval, Value.eqvB, bne]
        | arr es =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          rename_i xs
          apply Bool.eq_iff_iff.mpr
          rw [neg_eqv_arr_iff]
          simp only [dnfEval_append, Bool.or_eq_true]
          have h1 : dnfEval [[Lit.arrMinLen (es.length + 1)]] (.arr xs) = true ↔ es.length + 1 ≤ xs.length := by
            simp [dnfEval, Lit.eval]
          have h2 : dnfEval (if (es.length == 0) = true then [] else [[Lit.arrMaxLen (es.length - 1)]]) (.arr xs) = true ↔
              es.length ≠ 0 ∧ xs.length ≤ es.length - 1 := by
            cases h0 : es.length == 0 with
            | true =>
              simp only [beq_iff_eq] at h0
              simp [dnfEval, h0]
            | false =>
              simp only [beq_eq_false_iff_ne] at h0
              simp [dnfEval, Lit.eval, h0]
          have h3 : dnfEval (es.zipIdx.map fun (e, i) => [Lit.arrMinLen (i + 1), Lit.arrElem i (.not (.isConst e))]) (.arr xs) = true ↔
              ∃ e i, (e, i) ∈ es.zipIdx ∧ i + 1 ≤ xs.length ∧
                (match xs[i]? with | none => true | some x => !(x.eqvB e)) = true := by
            simp only [dnfEval, List.any_map, List.any_eq_true, Function.comp_apply, List.all_cons,
              List.all_nil, Bool.and_true, Bool.and_eq_true, Lit.eval, Form.eval, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨e, i⟩, hm, hlen, hev⟩; exact ⟨e, i, hm, hlen, hev⟩
            · rintro ⟨e, i, hm, hlen, hev⟩; exact ⟨(e, i), hm, hlen, hev⟩
          rw [h1, h2, h3, or_assoc]
        | obj fs =>
          cases v <;> simp only [valueTag] at htag hct <;> try (rw [← hct] at htag; cases htag)
          rename_i vfs
          rw [Value.wellFormed_obj_iff] at hwf
          apply Bool.eq_iff_iff.mpr
          rw [neg_eqv_obj_iff hwf.1]
          simp only [dnfEval_append, Bool.or_eq_true]
          have h1 : dnfEval [[Lit.objExistsAdd ((dedupFields fs).map Prod.fst) .top]] (.obj vfs) = true ↔
              (vfs.any fun (k, _) => !((dedupFields fs).map Prod.fst).contains k) = true := by
            simp [dnfEval, Lit.eval, Form.eval]
          have h2 : dnfEval ((dedupFields fs).flatMap fun (k, val) =>
                [[Lit.objNotHasKey k], [Lit.objHasKey k, Lit.objProp k (.not (.isConst val))]]) (.obj vfs) = true ↔
              ∃ (k : String) (val : Value), (k, val) ∈ dedupFields fs ∧
                ((Value.lookupField vfs k).isSome = false ∨
                 ((Value.lookupField vfs k).isSome = true ∧
                  (match Value.lookupField vfs k with | none => true | some x => !(x.eqvB val)) = true)) := by
            simp only [dnfEval, List.any_eq_true, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨c, ⟨⟨k, val⟩, hm, rfl | rfl⟩, hc⟩
              · simp only [List.all_cons, List.all_nil, Bool.and_true, Lit.eval, Bool.not_eq_true'] at hc
                exact ⟨k, val, hm, Or.inl hc⟩
              · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Lit.eval, Form.eval] at hc
                exact ⟨k, val, hm, Or.inr hc⟩
            · rintro ⟨k, val, hm, hnone | ⟨hsome, hne⟩⟩
              · exact ⟨[Lit.objNotHasKey k], ⟨(k, val), hm, Or.inl rfl⟩, by
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Lit.eval, hnone]; rfl⟩
              · exact ⟨[Lit.objHasKey k, Lit.objProp k (.not (.isConst val))],
                  ⟨(k, val), hm, Or.inr rfl⟩, by
                    simp only [List.all_cons, List.all_nil, Bool.and_true, Lit.eval, Form.eval, hsome, hne]⟩
          rw [h1, h2]
      · have hne : (valueTag c != tag) = true := by simp [hct]
        simp only [hne, ↓reduceIte, dnfEval, List.any_cons, List.all_nil, Bool.true_or]
        symm
        rw [bool_not_eq_true_iff, Value.eqvB_iff_eqv]
        intro heqv
        exact hct ((valueTag_of_eqv heqv).symm.trans htag)
  | numLe d =>
    cases v with
    | null | bool _ | str _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | num n =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [Decimal.bltFast_iff_lt, bool_not_eq_true_iff, Decimal.bleFast_iff_le]
        simp only [Decimal.lt, Decimal.le]; omega
  | numLt d =>
    cases v with
    | null | bool _ | str _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | num n =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [Decimal.bleFast_iff_le, bool_not_eq_true_iff, Decimal.bltFast_iff_lt]
        simp only [Decimal.lt, Decimal.le]; omega
  | numGe d =>
    cases v with
    | null | bool _ | str _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | num n =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [Decimal.bltFast_iff_lt, bool_not_eq_true_iff, Decimal.bleFast_iff_le]
        simp only [Decimal.lt, Decimal.le]; omega
  | numGt d =>
    cases v with
    | null | bool _ | str _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | num n =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [Decimal.bleFast_iff_le, bool_not_eq_true_iff, Decimal.bltFast_iff_lt]
        simp only [Decimal.lt, Decimal.le]; omega
  | numMult d =>
    cases v with
    | null | bool _ | str _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | num n =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true =>
        simp only [toDNF, ↓reduceIte, Form.eval]
        split
        · rename_i hle
          simp only [dnfEval, List.any_nil, Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle, ↓reduceIte]
        · simp [dnfEval, Lit.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, Form.eval]
        split
        · rename_i hle
          simp only [dnfEval, List.any_cons, List.all_nil, Bool.true_or, Decimal.isMultipleOfB,
            Decimal.isMultipleOfFields, hle, ↓reduceIte, Bool.not_false]
        · simp [dnfEval, Lit.eval]
  | strMinLen k =>
    cases v with
    | null | bool _ | num _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | str s =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, Form.eval]
        cases hk : k == 0 with
        | true =>
          simp only [beq_iff_eq] at hk; subst hk; simp [dnfEval]
        | false =>
          simp only [beq_eq_false_iff_ne] at hk
          simp only [dnfEval, Lit.eval]
          apply Bool.eq_iff_iff.mpr; simp; omega
  | strMaxLen k =>
    cases v with
    | null | bool _ | num _ | arr _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | str s =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr; simp; omega
  | arrMinLen k =>
    cases v with
    | null | bool _ | num _ | str _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | arr xs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, Form.eval]
        cases hk : k == 0 with
        | true =>
          simp only [beq_iff_eq] at hk; subst hk; simp [dnfEval]
        | false =>
          simp only [beq_eq_false_iff_ne] at hk
          simp only [dnfEval, Lit.eval]
          apply Bool.eq_iff_iff.mpr; simp; omega
  | arrMaxLen k =>
    cases v with
    | null | bool _ | num _ | str _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | arr xs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr; simp; omega
  | arrElem i f =>
    cases v with
    | null | bool _ | num _ | str _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | arr xs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        cases hx : xs[i]? with
        | none =>
          have hge : xs.length ≤ i := List.getElem?_eq_none_iff.mp hx
          have hlt : ¬(i + 1 ≤ xs.length) := by omega
          simp [hlt]
        | some x =>
          have hlt : i + 1 ≤ xs.length := by
            have := (List.getElem?_eq_some_iff.mp hx).1; omega
          simp [hlt]
  | arrTail start f =>
    cases v with
    | null | bool _ | num _ | str _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | arr xs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        simp [List.any_eq_true]
  | arrExistsTail start f =>
    cases v with
    | null | bool _ | num _ | str _ | obj _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | arr xs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        simp [List.all_eq_true]
  | objMinProps k =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, Form.eval]
        cases hk : k == 0 with
        | true =>
          simp only [beq_iff_eq] at hk; subst hk; simp [dnfEval]
        | false =>
          simp only [beq_eq_false_iff_ne] at hk
          simp only [dnfEval, Lit.eval]
          apply Bool.eq_iff_iff.mpr; simp; omega
  | objMaxProps k =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr; simp; omega
  | objHasKey k =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol <;> simp [toDNF, dnfEval, Lit.eval, Form.eval]
  | objProp k f =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        cases Value.lookupField fs k <;> simp
  | objAddProps cov f =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, Bool.not_eq_true', List.all_eq_false]
        constructor
        · rintro ⟨⟨k, val⟩, hm, h⟩
          refine ⟨(k, val), hm, ?_⟩
          dsimp only at h ⊢
          cases hc : cov.contains k <;> cases hf : f.eval val <;> (rw [hc, hf] at h; simp at h ⊢)
        · rintro ⟨⟨k, val⟩, hm, hne⟩
          refine ⟨(k, val), hm, ?_⟩
          dsimp only at hne ⊢
          cases hc : cov.contains k <;> cases hf : f.eval val <;> (rw [hc, hf] at hne; simp at hne ⊢)
  | objExistsAdd cov f =>
    cases v with
    | null | bool _ | num _ | str _ | arr _ => simp only [valueTag] at htag; subst htag; cases pol <;> rfl
    | obj fs =>
      simp only [valueTag] at htag; subst htag
      cases pol with
      | true => simp [toDNF, dnfEval, Lit.eval, Form.eval]
      | false =>
        simp only [toDNF, Bool.false_eq_true, ↓reduceIte, dnfEval, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Bool.and_true, Bool.or_false, Lit.eval, Form.eval]
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
        constructor
        · intro h ⟨k, val⟩ hm
          have h1 := h (k, val) hm
          dsimp only at h1 ⊢
          cases hc : cov.contains k <;> cases hf : f.eval val <;> (rw [hc, hf] at h1; simp at h1 ⊢)
        · intro h ⟨k, val⟩ hm
          have h1 := h (k, val) hm
          dsimp only at h1 ⊢
          cases hc : cov.contains k <;> cases hf : f.eval val <;> (rw [hc, hf] at h1; simp at h1 ⊢)

/-! ### Section 3: Verified Scalar Domain Solvers (`posConst`, `null`, `bool`, `num`, `str`)

Every scalar solver returns `Option Value` and satisfies both:
- **Soundness**: if it returns `some w`, then `w.WellFormed`, `valueTag w = tag`, and
  `cube.all (Lit.eval · w) = true`.
- **Completeness**: if there exists any `WellFormed` `v` with `valueTag v = tag` satisfying
  all literals in `cube`, the solver returns `some w`.
-/

/-! #### General Pigeonhole Principle & `posConst` Short-Circuit -/

/-- Elementary Pigeonhole Principle modulo an equivalence relation `R`: if `xs` has more elements
than `ys` and elements of `xs` are pairwise `R`-inequivalent, then some `x ∈ xs` avoids every
element of `ys` modulo `R`. -/
private theorem pigeonhole_rel {α : Type} (R : α → α → Prop)
    (hSymm : ∀ {a b}, R a b → R b a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (decR : α → α → Bool) (hDec : ∀ a b, decR a b = true ↔ R a b) :
    ∀ (ys xs : List α),
      (∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ¬R xs[i] xs[j]) →
      ys.length < xs.length →
      ∃ x ∈ xs, ∀ y ∈ ys, ¬R x y := by
  intro ys
  induction ys with
  | nil =>
    intro xs _ hlen
    cases xs with
    | nil => simp at hlen
    | cons x _ => exact ⟨x, List.mem_cons_self, fun _ h => by cases h⟩
  | cons y rest ih =>
    intro xs hnd hlen
    let p : α → Bool := fun x => !decR x y
    let xs' := xs.filter p
    have hnd_sub : ∀ (l : List α),
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → ¬R l[i] l[j]) →
        (∀ i j (hi : i < (l.filter p).length) (hj : j < (l.filter p).length),
          i ≠ j → ¬R (l.filter p)[i] (l.filter p)[j]) ∧
        l.length ≤ (l.filter p).length + 1 := by
      intro l
      induction l with
      | nil => intro _; exact ⟨fun _ _ hi => by simp at hi, by simp⟩
      | cons a tl iht =>
        intro hndA
        have hndTl : ∀ i j (hi : i < tl.length) (hj : j < tl.length), i ≠ j → ¬R tl[i] tl[j] := by
          intro i j hi hj hne
          exact hndA (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
        have ⟨hndF, hlenF⟩ := iht hndTl
        cases hpa : p a with
        | true =>
          simp only [List.filter_cons, hpa, ↓reduceIte]
          refine ⟨fun i j hi hj hne => ?_, by simp only [List.length_cons]; omega⟩
          cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem : (tl.filter p)[j']'(by simp at hj; exact hj) ∈ tl :=
                (List.mem_filter.mp (List.getElem_mem _)).1
              rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
              rw [← heq]
              exact hndA 0 (idx + 1) (by simp) (by simp [hidx]) (by omega)
          | succ i' =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem : (tl.filter p)[i']'(by simp at hi; exact hi) ∈ tl :=
                (List.mem_filter.mp (List.getElem_mem _)).1
              rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
              rw [← heq]
              exact hndA (idx + 1) 0 (by simp [hidx]) (by simp) (by omega)
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact hndF i' j' (by simp at hi; exact hi) (by simp at hj; exact hj) (by omega)
        | false =>
          -- `a` satisfies `R a y`, so NO element of `tl` can satisfy `R x y`!
          have hRa : R a y := by
            have : decR a y = true := by
              simp only [p, Bool.not_eq_false'] at hpa; exact hpa
            exact (hDec a y).mp this
          have hallP : ∀ x ∈ tl, p x = true := by
            intro x hx
            rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
            simp only [p, Bool.not_eq_true']
            cases hdx : decR tl[idx] y with
            | false => rfl
            | true =>
              have hRx : R tl[idx] y := (hDec _ _).mp hdx
              exact absurd (hTrans hRa (hSymm hRx))
                (hndA 0 (idx + 1) (by simp) (by simp [hidx]) (by omega))
          have hfeq : tl.filter p = tl := List.filter_eq_self.mpr hallP
          simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, hfeq]
          exact ⟨hndTl, by simp⟩
    have ⟨hnd', hlen'⟩ := hnd_sub xs hnd
    have hlenEq : xs'.length = (xs.filter p).length := rfl
    have hlt' : rest.length < xs'.length := by simp only [List.length_cons] at hlen; omega
    rcases ih xs' hnd' hlt' with ⟨x, hx', havoid⟩
    have ⟨hxMem, hpx⟩ := List.mem_filter.mp hx'
    refine ⟨x, hxMem, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hzr
    · intro hRxy
      have hd := (hDec x z).mpr hRxy
      simp only [p, hd, Bool.not_true, Bool.false_eq_true] at hpx
    · exact havoid z hzr

/-- Find the first `posConst` literal in a cube, if any. -/
def findPosConst : List Lit → Option Value
  | [] => none
  | .posConst c :: _ => some c
  | _ :: rest => findPosConst rest

private theorem findPosConst_eq_some_mem {cube : List Lit} {c : Value}
    (h : findPosConst cube = some c) : Lit.posConst c ∈ cube := by
  induction cube with
  | nil => cases h
  | cons l rest ih =>
    cases l with
    | posConst c0 =>
      simp only [findPosConst, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    | _ =>
      simp only [findPosConst] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem findPosConst_eq_none_no_posConst {cube : List Lit}
    (h : findPosConst cube = none) : ∀ c, Lit.posConst c ∉ cube := by
  induction cube with
  | nil => intro _ hm; cases hm
  | cons l rest ih =>
    cases l with
    | posConst _ => simp [findPosConst] at h
    | _ =>
      simp only [findPosConst] at h
      intro c hm
      rcases List.mem_cons.mp hm with hEq | hRest
      · cases hEq
      · exact ih h c hRest

/-- O(1) solver for any cube containing a `.posConst c` literal. -/
def solvePosConst (tag : JsonTag) (cube : List Lit) (c : Value) : Option Value :=
  let w := canonicalWF c
  if valueTag w == tag && cube.all (Lit.eval · w) then some w else none

theorem solvePosConst_sound {tag : JsonTag} {cube : List Lit} {c w : Value}
    (h : solvePosConst tag cube c = some w) :
    w.WellFormed ∧ valueTag w = tag ∧ cube.all (Lit.eval · w) = true := by
  dsimp only [solvePosConst] at h
  split at h
  · rename_i hcond
    injection h with hw; subst hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨canonicalWF_wellFormed c, hcond.1, hcond.2⟩
  · cases h

theorem solvePosConst_complete {tag : JsonTag} {cube : List Lit} {c v : Value}
    (hmem : Lit.posConst c ∈ cube) (hwf : v.WellFormed) (htag : valueTag v = tag)
    (hsat : cube.all (Lit.eval · v) = true) :
    (solvePosConst tag cube c).isSome = true := by
  have heqvC : v.eqv c := (Value.eqvB_iff_eqv v c).mp (List.all_eq_true.mp hsat (.posConst c) hmem)
  have hwWF : (canonicalWF c).WellFormed := canonicalWF_wellFormed c
  have heqvWV : (canonicalWF c).eqv v := Value.eqv_trans (canonicalWF_eqv c) (Value.eqv_symm heqvC)
  have hwTag : valueTag (canonicalWF c) = tag := (valueTag_of_eqv heqvWV).trans htag
  have hwSat : cube.all (Lit.eval · (canonicalWF c)) = true := by
    rw [List.all_eq_true]
    intro l hl
    rw [Lit.eval_of_eqv l hwWF hwf heqvWV]
    exact List.all_eq_true.mp hsat l hl
  unfold solvePosConst
  simp [hwTag, hwSat]

/-! #### Trivial Solvers for `null` and `bool` (after `posConst` short-circuit) -/

theorem solveNull_complete_noPosConst {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .null = true)
    (hno : findPosConst cube = none) :
    cube.all (Lit.eval · .null) = true := by
  rw [List.all_eq_true]
  intro l hl
  have hm := htag l hl
  cases l with
  | posConst c => exact absurd hl (findPosConst_eq_none_no_posConst hno c)
  | _ => cases hm

theorem solveBool_complete_noPosConst {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .bool = true)
    (hno : findPosConst cube = none) :
    cube.all (Lit.eval · (.bool false)) = true := by
  rw [List.all_eq_true]
  intro l hl
  have hm := htag l hl
  cases l with
  | posConst c => exact absurd hl (findPosConst_eq_none_no_posConst hno c)
  | _ => cases hm

/-! #### Exact Numeric Domain Solver (`solveNumCube`) -/

/-- Parsed summary of numeric literals in a cube. -/
structure NumCube where
  /-- Optional lower bound `(d, strict)` (`d < x` if `strict`, else `d ≤ x`). -/
  lo : Option (Decimal × Bool) := none
  /-- Optional upper bound `(d, strict)` (`x < d` if `strict`, else `x ≤ d`). -/
  hi : Option (Decimal × Bool) := none
  /-- Positive `multipleOf` divisors required to divide the witness. -/
  posMults : List Decimal := []
  /-- Negated `multipleOf` divisors forbidden from dividing the witness. -/
  negMults : List Decimal := []
  /-- Specific numeric values excluded by negated `const`/`enum` literals. -/
  excluded : List Decimal := []
  /-- Flag set when a non-positive `multipleOf` divisor makes the cube unsatisfiable. -/
  badPosMult : Bool := false

/-- Merge two numeric lower bounds (`(d, strict)` means `d < x` if `strict`, else `d ≤ x`). -/
def mergeLo : Option (Decimal × Bool) → Option (Decimal × Bool) → Option (Decimal × Bool)
  | none, b => b
  | a, none => a
  | some (a, sa), some (b, sb) =>
      if a.bltFast b then some (b, sb)
      else if b.bltFast a then some (a, sa)
      else some (a, sa || sb)

/-- Merge two numeric upper bounds (`(d, strict)` means `x < d` if `strict`, else `x ≤ d`). -/
def mergeHi : Option (Decimal × Bool) → Option (Decimal × Bool) → Option (Decimal × Bool)
  | none, b => b
  | a, none => a
  | some (a, sa), some (b, sb) =>
      if a.bltFast b then some (a, sa)
      else if b.bltFast a then some (b, sb)
      else some (a, sa || sb)

/-- Extract numeric constraints from a literal cube. -/
def parseNumCube : List Lit → NumCube
  | [] => {}
  | l :: rest =>
      let nc := parseNumCube rest
      match l with
      | .numLe d => { nc with hi := mergeHi (some (d, false)) nc.hi }
      | .numLt d => { nc with hi := mergeHi (some (d, true)) nc.hi }
      | .numGe d => { nc with lo := mergeLo (some (d, false)) nc.lo }
      | .numGt d => { nc with lo := mergeLo (some (d, true)) nc.lo }
      | .numMult d =>
          if d.mantissa ≤ 0 then { nc with badPosMult := true }
          else { nc with posMults := d :: nc.posMults }
      | .numNotMult d =>
          if d.mantissa ≤ 0 then nc
          else { nc with negMults := d :: nc.negMults }
      | .numNeq d => { nc with excluded := d :: nc.excluded }
      | _ => nc

/-- Semantic lower-bound predicate. -/
def loSat : Option (Decimal × Bool) → Decimal → Prop
  | none, _ => True
  | some (a, false), x => a.le x
  | some (a, true), x => a.lt x

/-- Semantic upper-bound predicate. -/
def hiSat : Option (Decimal × Bool) → Decimal → Prop
  | none, _ => True
  | some (b, false), x => x.le b
  | some (b, true), x => x.lt b

/-- Semantic satisfaction of a parsed `NumCube`. -/
def NumCube.Sat (nc : NumCube) (x : Decimal) : Prop :=
  nc.badPosMult = false ∧
  loSat nc.lo x ∧ hiSat nc.hi x ∧
  (∀ d ∈ nc.posMults, x.isMultipleOf d) ∧
  (∀ d ∈ nc.negMults, ¬x.isMultipleOf d) ∧
  (∀ d ∈ nc.excluded, ¬x.eqv d)

private theorem decimal_le_trans {a b c : Decimal} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  simp only [Decimal.le] at h1 h2 ⊢
  have hp : 0 < Decimal.pow10 b.scale := Decimal.pow10_pos b.scale
  have h1' : a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale ≤
      b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := Decimal.pow10_pos c.scale; omega)
  have h2' : b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale ≤
      c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := Decimal.pow10_pos a.scale; omega)
  have hchain : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale ≤
      c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by
    have ha : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale =
        a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale := by ac_rfl
    have hb : b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale =
        b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale := by ac_rfl
    have hc : c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale =
        c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by ac_rfl
    omega
  by_cases hle : a.mantissa * Decimal.pow10 c.scale ≤ c.mantissa * Decimal.pow10 a.scale
  · exact hle
  · have hgt : c.mantissa * Decimal.pow10 a.scale < a.mantissa * Decimal.pow10 c.scale := by omega
    have := Int.mul_lt_mul_of_pos_right hgt hp
    omega

private theorem decimal_lt_of_lt_of_le {a b c : Decimal} (h1 : a.lt b) (h2 : b.le c) : a.lt c := by
  simp only [Decimal.lt, Decimal.le] at h1 h2 ⊢
  have hp : 0 < Decimal.pow10 b.scale := Decimal.pow10_pos b.scale
  have h1' : a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale <
      b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale :=
    Int.mul_lt_mul_of_pos_right h1 (Decimal.pow10_pos c.scale)
  have h2' : b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale ≤
      c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := Decimal.pow10_pos a.scale; omega)
  have hchain : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale <
      c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by
    have ha : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale =
        a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale := by ac_rfl
    have hb : b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale =
        b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale := by ac_rfl
    have hc : c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale =
        c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by ac_rfl
    omega
  by_cases hlt : a.mantissa * Decimal.pow10 c.scale < c.mantissa * Decimal.pow10 a.scale
  · exact hlt
  · have hge : c.mantissa * Decimal.pow10 a.scale ≤ a.mantissa * Decimal.pow10 c.scale := by omega
    have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ Decimal.pow10 b.scale)
    omega

private theorem decimal_lt_of_le_of_lt {a b c : Decimal} (h1 : a.le b) (h2 : b.lt c) : a.lt c := by
  simp only [Decimal.lt, Decimal.le] at h1 h2 ⊢
  have hp : 0 < Decimal.pow10 b.scale := Decimal.pow10_pos b.scale
  have h1' : a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale ≤
      b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := Decimal.pow10_pos c.scale; omega)
  have h2' : b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale <
      c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale :=
    Int.mul_lt_mul_of_pos_right h2 (Decimal.pow10_pos a.scale)
  have hchain : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale <
      c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by
    have ha : a.mantissa * Decimal.pow10 c.scale * Decimal.pow10 b.scale =
        a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 c.scale := by ac_rfl
    have hb : b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 c.scale =
        b.mantissa * Decimal.pow10 c.scale * Decimal.pow10 a.scale := by ac_rfl
    have hc : c.mantissa * Decimal.pow10 b.scale * Decimal.pow10 a.scale =
        c.mantissa * Decimal.pow10 a.scale * Decimal.pow10 b.scale := by ac_rfl
    omega
  by_cases hlt : a.mantissa * Decimal.pow10 c.scale < c.mantissa * Decimal.pow10 a.scale
  · exact hlt
  · have hge : c.mantissa * Decimal.pow10 a.scale ≤ a.mantissa * Decimal.pow10 c.scale := by omega
    have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ Decimal.pow10 b.scale)
    omega

private theorem decimal_le_of_lt {a b : Decimal} (h : a.lt b) : a.le b := by
  simp only [Decimal.lt, Decimal.le] at h ⊢; omega

private theorem decimal_eqv_of_le_le {a b : Decimal} (h1 : a.le b) (h2 : b.le a) : a.eqv b := by
  simp only [Decimal.le, Decimal.eqv] at h1 h2 ⊢; omega

private theorem decimal_lt_irrefl {a : Decimal} (h : a.lt a) : False := by
  simp only [Decimal.lt] at h; omega

private theorem loSat_mergeLo (l1 l2 : Option (Decimal × Bool)) (x : Decimal) :
    loSat (mergeLo l1 l2) x ↔ loSat l1 x ∧ loSat l2 x := by
  cases l1 with
  | none => simp [mergeLo, loSat]
  | some p1 =>
    cases l2 with
    | none => simp [mergeLo, loSat]
    | some p2 =>
      rcases p1 with ⟨a, sa⟩; rcases p2 with ⟨b, sb⟩
      simp only [mergeLo]
      cases hab : a.bltFast b with
      | true =>
        have hlt : a.lt b := (Decimal.bltFast_iff_lt a b).mp hab
        simp only [↓reduceIte]
        constructor
        · intro hb
          refine ⟨?_, hb⟩
          cases sa <;> cases sb <;> simp only [loSat] at hb ⊢
          · exact decimal_le_of_lt (decimal_lt_of_lt_of_le hlt hb)
          · exact decimal_le_of_lt (decimal_lt_of_lt_of_le hlt (decimal_le_of_lt hb))
          · exact decimal_lt_of_lt_of_le hlt hb
          · exact decimal_lt_of_lt_of_le hlt (decimal_le_of_lt hb)
        · exact And.right
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hba : b.bltFast a with
        | true =>
          have hlt : b.lt a := (Decimal.bltFast_iff_lt b a).mp hba
          simp only [↓reduceIte]
          constructor
          · intro ha
            refine ⟨ha, ?_⟩
            cases sa <;> cases sb <;> simp only [loSat] at ha ⊢
            · exact decimal_le_of_lt (decimal_lt_of_lt_of_le hlt ha)
            · exact decimal_lt_of_lt_of_le hlt ha
            · exact decimal_le_of_lt (decimal_lt_of_lt_of_le hlt (decimal_le_of_lt ha))
            · exact decimal_lt_of_lt_of_le hlt (decimal_le_of_lt ha)
          · exact And.left
        | false =>
          have h1 : b.le a := by
            have hn : ¬a.lt b := by rw [← Decimal.bltFast_iff_lt, hab]; decide
            simp only [Decimal.lt, Decimal.le] at hn ⊢; omega
          have h2 : a.le b := by
            have hn : ¬b.lt a := by rw [← Decimal.bltFast_iff_lt, hba]; decide
            simp only [Decimal.lt, Decimal.le] at hn ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases sa <;> cases sb <;> simp only [loSat, Bool.false_or, Bool.true_or, Bool.or_true]
          · exact ⟨fun h => ⟨h, decimal_le_trans h1 h⟩, And.left⟩
          · exact ⟨fun h => ⟨decimal_le_of_lt h, decimal_lt_of_le_of_lt h1 h⟩, fun ⟨_, hb⟩ => decimal_lt_of_le_of_lt h2 hb⟩
          · exact ⟨fun h => ⟨h, decimal_le_of_lt (decimal_lt_of_le_of_lt h1 h)⟩, And.left⟩
          · exact ⟨fun h => ⟨h, decimal_lt_of_le_of_lt h1 h⟩, And.left⟩

private theorem hiSat_mergeHi (h1 h2 : Option (Decimal × Bool)) (x : Decimal) :
    hiSat (mergeHi h1 h2) x ↔ hiSat h1 x ∧ hiSat h2 x := by
  cases h1 with
  | none => simp [mergeHi, hiSat]
  | some p1 =>
    cases h2 with
    | none => simp [mergeHi, hiSat]
    | some p2 =>
      rcases p1 with ⟨a, sa⟩; rcases p2 with ⟨b, sb⟩
      simp only [mergeHi]
      cases hab : a.bltFast b with
      | true =>
        have hlt : a.lt b := (Decimal.bltFast_iff_lt a b).mp hab
        simp only [↓reduceIte]
        constructor
        · intro ha
          refine ⟨ha, ?_⟩
          cases sa <;> cases sb <;> simp only [hiSat] at ha ⊢
          · exact decimal_le_of_lt (decimal_lt_of_le_of_lt ha hlt)
          · exact decimal_lt_of_le_of_lt ha hlt
          · exact decimal_le_of_lt (decimal_lt_of_le_of_lt (decimal_le_of_lt ha) hlt)
          · exact decimal_lt_of_le_of_lt (decimal_le_of_lt ha) hlt
        · exact And.left
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hba : b.bltFast a with
        | true =>
          have hlt : b.lt a := (Decimal.bltFast_iff_lt b a).mp hba
          simp only [↓reduceIte]
          constructor
          · intro hb
            refine ⟨?_, hb⟩
            cases sa <;> cases sb <;> simp only [hiSat] at hb ⊢
            · exact decimal_le_of_lt (decimal_lt_of_le_of_lt hb hlt)
            · exact decimal_le_of_lt (decimal_lt_of_le_of_lt (decimal_le_of_lt hb) hlt)
            · exact decimal_lt_of_le_of_lt hb hlt
            · exact decimal_lt_of_le_of_lt (decimal_le_of_lt hb) hlt
          · exact And.right
        | false =>
          have h1' : b.le a := by
            have hn : ¬a.lt b := by rw [← Decimal.bltFast_iff_lt, hab]; decide
            simp only [Decimal.lt, Decimal.le] at hn ⊢; omega
          have h2' : a.le b := by
            have hn : ¬b.lt a := by rw [← Decimal.bltFast_iff_lt, hba]; decide
            simp only [Decimal.lt, Decimal.le] at hn ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases sa <;> cases sb <;> simp only [hiSat, Bool.false_or, Bool.true_or, Bool.or_true]
          · exact ⟨fun h => ⟨h, decimal_le_trans h h2'⟩, And.left⟩
          · exact ⟨fun h => ⟨decimal_le_of_lt h, decimal_lt_of_lt_of_le h h2'⟩, fun ⟨_, hb⟩ => decimal_lt_of_lt_of_le hb h1'⟩
          · exact ⟨fun h => ⟨h, decimal_le_of_lt (decimal_lt_of_lt_of_le h h2')⟩, And.left⟩
          · exact ⟨fun h => ⟨h, decimal_lt_of_lt_of_le h h2'⟩, And.left⟩

private theorem parseNumCube_pos_pos (cube : List Lit) :
    ∀ d ∈ (parseNumCube cube).posMults, 0 < d.mantissa := by
  induction cube with
  | nil => intro _ h; cases h
  | cons l rest ih =>
    cases l with
    | numMult d =>
      simp only [parseNumCube]
      split
      · exact ih
      · rename_i hgt
        intro e he
        rcases List.mem_cons.mp he with rfl | hr
        · omega
        · exact ih e hr
    | numNotMult d => simp only [parseNumCube]; split <;> exact ih
    | _ => exact ih

private theorem parseNumCube_neg_pos (cube : List Lit) :
    ∀ d ∈ (parseNumCube cube).negMults, 0 < d.mantissa := by
  induction cube with
  | nil => intro _ h; cases h
  | cons l rest ih =>
    cases l with
    | numMult d => simp only [parseNumCube]; split <;> exact ih
    | numNotMult d =>
      simp only [parseNumCube]
      split
      · exact ih
      · rename_i hgt
        intro e he
        rcases List.mem_cons.mp he with rfl | hr
        · omega
        · exact ih e hr
    | _ => exact ih

private theorem parseNumCube_sat_iff {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .num = true)
    (hno : findPosConst cube = none) (x : Decimal) :
    cube.all (Lit.eval · (.num x)) = true ↔ (parseNumCube cube).Sat x := by
  induction cube with
  | nil => simp [parseNumCube, NumCube.Sat, loSat, hiSat]
  | cons l rest ih =>
    have htagR : ∀ l' ∈ rest, l'.matchesTag .num = true := fun l' hm => htag l' (List.mem_cons_of_mem _ hm)
    have hml := htag l List.mem_cons_self
    cases l with
    | posConst c => exact absurd List.mem_cons_self (findPosConst_eq_none_no_posConst hno c)
    | numLe d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, Decimal.bleFast_iff_le, parseNumCube, NumCube.Sat, hiSat_mergeHi]
      simp only [hiSat]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, h3, ⟨h1, h4⟩, h5, h6, h7⟩,
             fun ⟨h2, h3, ⟨h1, h4⟩, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numLt d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, Decimal.bltFast_iff_lt, parseNumCube, NumCube.Sat, hiSat_mergeHi]
      simp only [hiSat]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, h3, ⟨h1, h4⟩, h5, h6, h7⟩,
             fun ⟨h2, h3, ⟨h1, h4⟩, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numGe d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, Decimal.bleFast_iff_le, parseNumCube, NumCube.Sat, loSat_mergeLo]
      simp only [loSat]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, ⟨h1, h3⟩, h4, h5, h6, h7⟩,
             fun ⟨h2, ⟨h1, h3⟩, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numGt d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, Decimal.bltFast_iff_lt, parseNumCube, NumCube.Sat, loSat_mergeLo]
      simp only [loSat]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, ⟨h1, h3⟩, h4, h5, h6, h7⟩,
             fun ⟨h2, ⟨h1, h3⟩, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numMult d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, parseNumCube]
      by_cases hle : d.mantissa ≤ 0
      · simp only [hle, ↓reduceIte, NumCube.Sat, Bool.true_eq_false, false_and, iff_false, not_and]
        intro hm
        simp only [Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle, ↓reduceIte] at hm
        cases hm
      · have hpos : 0 < d.mantissa := by omega
        simp only [hle, ↓reduceIte, NumCube.Sat, Decimal.isMultipleOfB_iff x d hpos,
          List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, h3, h4, ⟨h1, h5⟩, h6, h7⟩,
               fun ⟨h2, h3, h4, ⟨h1, h5⟩, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numNotMult d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, parseNumCube]
      by_cases hle : d.mantissa ≤ 0
      · have hf : x.isMultipleOfB d = false := by
          simp only [Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle, ↓reduceIte]
        simp [hle, hf]
      · have hpos : 0 < d.mantissa := by omega
        simp only [hle, ↓reduceIte, NumCube.Sat, bool_not_eq_true_iff,
          Decimal.isMultipleOfB_iff x d hpos, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, h3, h4, h5, ⟨h1, h6⟩, h7⟩,
               fun ⟨h2, h3, h4, h5, ⟨h1, h6⟩, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | numNeq d =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, parseNumCube, NumCube.Sat,
        bool_not_eq_true_iff, Decimal.beqFast_iff_eqv, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h2, h3, h4, h5, h6, ⟨h1, h7⟩⟩,
             fun ⟨h2, h3, h4, h5, h6, ⟨h1, h7⟩⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    | _ => cases hml

/-- Grid period `P_e` of `e` on the grid `k * L * 10^(-S)`: `⟨k * L, S⟩.isMultipleOf e ↔ P_e ∣ k`. -/
def gridPeriod (L S : Nat) (e : Decimal) : Nat :=
  let A := e.mantissa.natAbs * 10 ^ S
  let B := L * 10 ^ e.scale
  A / Nat.gcd A B

/-- Compute exact integer lower bound `kMin` for `loSat lo ⟨k * L, S⟩`. -/
def gridKMin (L S : Nat) (lo : Option (Decimal × Bool)) : Option Int :=
  match lo with
  | none => none
  | some (a, strict) =>
      let N := a.mantissa * Decimal.pow10 S
      let D := (L : Int) * Decimal.pow10 a.scale
      if strict then some (N / D + 1) else some ((N + D - 1) / D)

/-- Compute exact integer upper bound `kMax` for `hiSat hi ⟨k * L, S⟩`. -/
def gridKMax (L S : Nat) (hi : Option (Decimal × Bool)) : Option Int :=
  match hi with
  | none => none
  | some (b, strict) =>
      let N := b.mantissa * Decimal.pow10 S
      let D := (L : Int) * Decimal.pow10 b.scale
      if strict then some ((N - 1) / D) else some (N / D)

/-- Common dense scale for `posMults = []` numeric cubes. -/
def denseScale (nc : NumCube) : Nat :=
  let sLo := match nc.lo with | none => 0 | some (a, _) => a.scale
  let sHi := match nc.hi with | none => 0 | some (b, _) => b.scale
  let sNeg := nc.negMults.foldl (fun acc d => max acc d.scale) 0
  let k := Nat.log2 (10 * (nc.excluded.length + 2)) + 1
  max (max sLo sHi) sNeg + k

/-- Common grid scale for `posMults ≠ []` numeric cubes. -/
def gridScale (nc : NumCube) : Nat :=
  nc.posMults.foldl (fun acc d => max acc d.scale) 0

/-- LCM grid step `L` for `posMults ≠ []` numeric cubes at scale `gridScale nc`. -/
def gridStep (nc : NumCube) : Nat :=
  let S := gridScale nc
  nc.posMults.foldl (fun acc d => Nat.lcm acc (d.mantissa.natAbs * 10 ^ (S - d.scale))) 1

/-- LCM exclusion period `P` for `negMults` on the grid `(gridStep nc, gridScale nc)`. -/
def gridNegPeriod (nc : NumCube) : Nat :=
  let S := gridScale nc
  let L := gridStep nc
  nc.negMults.foldl (fun acc e => Nat.lcm acc (gridPeriod L S e)) 1

/-- Finite, provably complete candidate list for a parsed `NumCube`. -/
def numCandidates (nc : NumCube) : List Decimal :=
  if nc.badPosMult then []
  else
    match nc.lo, nc.hi with
    | some (a, sa), some (b, sb) =>
        if b.bltFast a then []
        else if a.beqFast b then
          if sa || sb then [] else [a]
        else numCandidatesOpen nc
    | _, _ => numCandidatesOpen nc
where
  /-- Enumerate candidate decimals for an open or half-bounded numeric interval. -/
  numCandidatesOpen (nc : NumCube) : List Decimal :=
    let r := nc.excluded.length
    if nc.posMults.isEmpty then
      let S := denseScale nc
      match nc.lo with
      | some (a, _) =>
          let A := a.mantissa * Decimal.pow10 (S - a.scale)
          (List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((A / 10 + 1 + Int.ofNat j) * 10 + 1) S
      | none =>
          match nc.hi with
          | some (b, _) =>
              let B := b.mantissa * Decimal.pow10 (S - b.scale)
              (List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((B / 10 - 1 - Int.ofNat j) * 10 + 1) S
          | none =>
              (List.range (r + 1)).map fun (j : Nat) => Decimal.mk (Int.ofNat j * 10 + 1) S
    else
      let S := gridScale nc
      let L := gridStep nc
      if nc.negMults.any (fun e => gridPeriod L S e ≤ 1) then []
      else
        let P := gridNegPeriod nc
        match gridKMin L S nc.lo with
        | some loK =>
            match gridKMax L S nc.hi with
            | some hiK =>
                if hiK < loK then []
                else if (hiK - loK).toNat ≤ (r + 2) * P then
                  (List.range ((hiK - loK).toNat + 1)).map fun (i : Nat) => Decimal.mk ((loK + Int.ofNat i) * (L : Int)) S
                else
                  let m0 := loK / (P : Int) + 1
                  (List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 + Int.ofNat j) * (P : Int) + 1) * (L : Int)) S
            | none =>
                let m0 := loK / (P : Int) + 1
                (List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 + Int.ofNat j) * (P : Int) + 1) * (L : Int)) S
        | none =>
            match gridKMax L S nc.hi with
            | some hiK =>
                let m0 := hiK / (P : Int) - 1
                (List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 - Int.ofNat j) * (P : Int) + 1) * (L : Int)) S
            | none =>
                (List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((Int.ofNat j * (P : Int) + 1) * (L : Int)) S

/-- Exact numeric cube solver (sound and complete on any numeric cube without `posConst`). -/
def solveNumCube (cube : List Lit) : Option Value :=
  (numCandidates (parseNumCube cube)).find? (fun x => cube.all (Lit.eval · (.num x))) |>.map Value.num

theorem solveNumCube_sound {cube : List Lit} {w : Value} (h : solveNumCube cube = some w) :
    w.WellFormed ∧ valueTag w = .num ∧ cube.all (Lit.eval · w) = true := by
  unfold solveNumCube at h
  cases hf : (numCandidates (parseNumCube cube)).find? (fun x => cube.all (Lit.eval · (.num x))) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    have hsat : cube.all (Lit.eval · (.num x)) = true :=
      List.find?_some (p := fun y => cube.all (Lit.eval · (.num y))) hf
    exact ⟨by simp [Value.WellFormed], rfl, hsat⟩

/-! ##### Completeness Proofs for `solveNumCube` -/

private theorem pow10_split {a b : Nat} (h : a ≤ b) :
    Decimal.pow10 b = Decimal.pow10 a * Decimal.pow10 (b - a) := by
  have heq : a + (b - a) = b := Nat.add_sub_cancel' h
  conv => lhs; rw [← heq]
  exact Decimal.pow10_add a (b - a)

private theorem ten_pow_ge_two_pow (k : Nat) : 2 ^ k ≤ 10 ^ k :=
  Nat.pow_le_pow_left (by decide) k

private theorem pow_two_succ_log2_gt (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  have hstrong : ∀ m k, k ≤ m → k < 2 ^ (Nat.log2 k + 1) := by
    intro m
    induction m with
    | zero => intro k hk; have h0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst h0; decide
    | succ m' ih =>
      intro k hk
      by_cases h2 : 2 ≤ k
      · rw [Nat.log2_def]
        simp only [h2, ↓reduceIte]
        have hlt := ih (k / 2) (by omega)
        have hpow : 2 ^ (Nat.log2 (k / 2) + 1 + 1) = 2 ^ (Nat.log2 (k / 2) + 1) * 2 := Nat.pow_succ _ _
        omega
      · rw [Nat.log2_def]
        simp only [h2, ↓reduceIte]
        omega
  exact hstrong n n (Nat.le_refl _)

private theorem foldl_lcm_props {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (init : Nat), 0 < init → (∀ x ∈ xs, 0 < f x) →
    0 < xs.foldl (fun acc x => Nat.lcm acc (f x)) init ∧
    init ∣ xs.foldl (fun acc x => Nat.lcm acc (f x)) init ∧
    (∀ x ∈ xs, f x ∣ xs.foldl (fun acc x => Nat.lcm acc (f x)) init) ∧
    (∀ M : Nat, init ∣ M → (∀ x ∈ xs, f x ∣ M) → xs.foldl (fun acc x => Nat.lcm acc (f x)) init ∣ M) := by
  induction xs with
  | nil => intro init hinit _; exact ⟨hinit, Nat.dvd_refl _, fun _ h => (by cases h), fun _ hi _ => hi⟩
  | cons a rest ih =>
    intro init hinit hf
    simp only [List.foldl_cons]
    have ha : 0 < f a := hf a List.mem_cons_self
    have hlcmPos : 0 < Nat.lcm init (f a) := by
      have hne : Nat.lcm init (f a) ≠ 0 := by
        intro h0
        rcases Nat.lcm_eq_zero_iff.mp h0 with hi | hfa <;> omega
      omega
    have ⟨hpos, hdvdL, hmem, hdvdM⟩ :=
      ih (Nat.lcm init (f a)) hlcmPos (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    refine ⟨hpos, Nat.dvd_trans (Nat.dvd_lcm_left _ _) hdvdL, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) hdvdL
      · exact hmem x hr
    · intro M hi hAll
      exact hdvdM M (Nat.lcm_dvd hi (hAll a List.mem_cons_self))
        (fun x hx => hAll x (List.mem_cons_of_mem _ hx))

private theorem not_isMultipleOf_of_mod10_one {m : Int} {S : Nat} {d : Decimal}
    (hlt : d.scale < S) (hmod : m % 10 = 1) :
    ¬(Decimal.mk m S).isMultipleOf d := by
  intro ⟨k, hk⟩
  simp only at hk
  have hsp : Decimal.pow10 S = Decimal.pow10 d.scale * Decimal.pow10 (S - d.scale) :=
    pow10_split (Nat.le_of_lt hlt)
  have hmul : m * Decimal.pow10 d.scale = (d.mantissa * Decimal.pow10 (S - d.scale) * k) * Decimal.pow10 d.scale := by
    rw [hk, hsp]; ac_rfl
  have hmEq : m = d.mantissa * Decimal.pow10 (S - d.scale) * k :=
    Int.eq_of_mul_eq_mul_right (Decimal.pow10_ne_zero d.scale) hmul
  have h10dvd : (10 : Int) ∣ Decimal.pow10 (S - d.scale) := by
    have hs1 : S - d.scale = (S - d.scale - 1) + 1 := by omega
    rw [hs1, Decimal.pow10_add]
    refine ⟨Decimal.pow10 (S - d.scale - 1), ?_⟩
    have h10 : Decimal.pow10 1 = 10 := rfl
    rw [h10, Int.mul_comm]
  rcases h10dvd with ⟨q, hq⟩
  rw [hq] at hmEq
  have hdiv10 : m % 10 = 0 := by
    rw [hmEq]
    have : d.mantissa * (10 * q) * k = 10 * (d.mantissa * q * k) := by ac_rfl
    rw [this]; omega
  omega

private theorem decimal_scaled_lt_iff {a b : Decimal} {S : Nat} (ha : a.scale ≤ S) (hb : b.scale ≤ S) :
    a.lt b ↔ a.mantissa * Decimal.pow10 (S - a.scale) < b.mantissa * Decimal.pow10 (S - b.scale) := by
  simp only [Decimal.lt]
  have h1 : Decimal.pow10 S = Decimal.pow10 a.scale * Decimal.pow10 (S - a.scale) := pow10_split ha
  have h2 : Decimal.pow10 S = Decimal.pow10 b.scale * Decimal.pow10 (S - b.scale) := pow10_split hb
  have hpS : 0 < Decimal.pow10 S := Decimal.pow10_pos S
  have hL : a.mantissa * Decimal.pow10 b.scale * Decimal.pow10 S =
      (a.mantissa * Decimal.pow10 (S - a.scale)) * (Decimal.pow10 a.scale * Decimal.pow10 b.scale) := by
    rw [h1]; ac_rfl
  have hR : b.mantissa * Decimal.pow10 a.scale * Decimal.pow10 S =
      (b.mantissa * Decimal.pow10 (S - b.scale)) * (Decimal.pow10 a.scale * Decimal.pow10 b.scale) := by
    rw [h2]; ac_rfl
  have hpAB : 0 < Decimal.pow10 a.scale * Decimal.pow10 b.scale :=
    Int.mul_pos (Decimal.pow10_pos _) (Decimal.pow10_pos _)
  constructor
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hpS
    rw [hL, hR] at hm
    by_cases h : a.mantissa * Decimal.pow10 (S - a.scale) < b.mantissa * Decimal.pow10 (S - b.scale)
    · exact h
    · have hge := Int.mul_le_mul_of_nonneg_right (by omega : b.mantissa * Decimal.pow10 (S - b.scale) ≤ a.mantissa * Decimal.pow10 (S - a.scale)) (by omega : 0 ≤ Decimal.pow10 a.scale * Decimal.pow10 b.scale)
      omega
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hpAB
    rw [← hL, ← hR] at hm
    by_cases h : a.mantissa * Decimal.pow10 b.scale < b.mantissa * Decimal.pow10 a.scale
    · exact h
    · have hge := Int.mul_le_mul_of_nonneg_right (by omega : b.mantissa * Decimal.pow10 a.scale ≤ a.mantissa * Decimal.pow10 b.scale) (by omega : 0 ≤ Decimal.pow10 S)
      omega

private theorem decimal_eqv_same_scale_iff (m1 m2 : Int) (S : Nat) :
    (Decimal.mk m1 S).eqv (Decimal.mk m2 S) ↔ m1 = m2 := by
  simp only [Decimal.eqv]
  exact ⟨Int.eq_of_mul_eq_mul_right (Decimal.pow10_ne_zero S), fun h => by rw [h]⟩

private theorem isMultipleOf_iff_grid_single {x d : Decimal} {S : Nat}
    (hpos : 0 < d.mantissa) (hle : d.scale ≤ S) :
    x.isMultipleOf d ↔ ∃ k : Int, x.eqv ⟨k * ((d.mantissa.natAbs * 10 ^ (S - d.scale) : Nat) : Int), S⟩ := by
  have hu : ((d.mantissa.natAbs * 10 ^ (S - d.scale) : Nat) : Int) = d.mantissa * Decimal.pow10 (S - d.scale) := by
    rw [Int.natCast_mul]
    have hdm : (d.mantissa.natAbs : Int) = d.mantissa := Int.natAbs_of_nonneg (by omega)
    rw [hdm]; rfl
  rw [hu]
  simp only [Decimal.isMultipleOf, Decimal.eqv]
  have hsp : Decimal.pow10 S = Decimal.pow10 d.scale * Decimal.pow10 (S - d.scale) := pow10_split hle
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc x.mantissa * Decimal.pow10 S
      _ = (x.mantissa * Decimal.pow10 d.scale) * Decimal.pow10 (S - d.scale) := by rw [hsp]; ac_rfl
      _ = (d.mantissa * Decimal.pow10 x.scale * k) * Decimal.pow10 (S - d.scale) := by rw [hk]
      _ = k * (d.mantissa * Decimal.pow10 (S - d.scale)) * Decimal.pow10 x.scale := by ac_rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Int.eq_of_mul_eq_mul_right (Decimal.pow10_ne_zero (S - d.scale))
    calc x.mantissa * Decimal.pow10 d.scale * Decimal.pow10 (S - d.scale)
      _ = x.mantissa * Decimal.pow10 S := by rw [hsp]; ac_rfl
      _ = k * (d.mantissa * Decimal.pow10 (S - d.scale)) * Decimal.pow10 x.scale := hk
      _ = d.mantissa * Decimal.pow10 x.scale * k * Decimal.pow10 (S - d.scale) := by ac_rfl

private theorem isMultipleOf_eqv_left {x y d : Decimal} (heqv : x.eqv y) :
    x.isMultipleOf d ↔ y.isMultipleOf d := by
  have haux : ∀ a b : Decimal, a.eqv b → a.isMultipleOf d → b.isMultipleOf d := by
    intro a b hab ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Int.eq_of_mul_eq_mul_right (Decimal.pow10_ne_zero a.scale)
    calc b.mantissa * Decimal.pow10 d.scale * Decimal.pow10 a.scale
      _ = (b.mantissa * Decimal.pow10 a.scale) * Decimal.pow10 d.scale := by ac_rfl
      _ = (a.mantissa * Decimal.pow10 b.scale) * Decimal.pow10 d.scale := by rw [hab]
      _ = (a.mantissa * Decimal.pow10 d.scale) * Decimal.pow10 b.scale := by ac_rfl
      _ = (d.mantissa * Decimal.pow10 a.scale * k) * Decimal.pow10 b.scale := by rw [hk]
      _ = d.mantissa * Decimal.pow10 b.scale * k * Decimal.pow10 a.scale := by ac_rfl
  exact ⟨haux x y heqv, haux y x (Decimal.eqv_symm heqv)⟩

private theorem grid_period_iff {L S : Nat} {e : Decimal} (hL : 0 < L) (he : 0 < e.mantissa) (k : Int) :
    (Decimal.mk (k * (L : Int)) S).isMultipleOf e ↔ (gridPeriod L S e : Int) ∣ k := by
  unfold gridPeriod
  let A := e.mantissa.natAbs * 10 ^ S
  let B := L * 10 ^ e.scale
  change (Decimal.mk (k * (L : Int)) S).isMultipleOf e ↔ ((A / Nat.gcd A B : Nat) : Int) ∣ k
  have hA : 0 < A := Nat.mul_pos (Int.natAbs_pos.mpr (by omega)) (Nat.pow_pos (by decide))
  have hB : 0 < B := Nat.mul_pos hL (Nat.pow_pos (by decide))
  have hAint : (A : Int) = e.mantissa * Decimal.pow10 S := by
    have hdm : (e.mantissa.natAbs : Int) = e.mantissa := Int.natAbs_of_nonneg (by omega)
    simp only [A, Int.natCast_mul, hdm]; rfl
  have hBint : (B : Int) = (L : Int) * Decimal.pow10 e.scale := by
    simp only [B, Int.natCast_mul]; rfl
  have hdvdNat : (Decimal.mk (k * (L : Int)) S).isMultipleOf e ↔ A ∣ k.natAbs * B := by
    simp only [Decimal.isMultipleOf]
    rw [← hAint, show k * (L : Int) * Decimal.pow10 e.scale = k * (B : Int) by rw [hBint]; ac_rfl]
    rw [Int.ofNat_dvd_left]
    simp [Int.natAbs_mul]
  rw [hdvdNat, Int.ofNat_dvd_left]
  let g := Nat.gcd A B
  change A ∣ k.natAbs * B ↔ A / g ∣ k.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hAg : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hBg : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hcop : Nat.Coprime (A / g) (B / g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    rw [← hAg, ← hBg] at h
    have h' : g * (A / g) ∣ g * (k.natAbs * (B / g)) := by
      have heq : k.natAbs * (g * (B / g)) = g * (k.natAbs * (B / g)) := by ac_rfl
      rwa [heq] at h
    have h'' : A / g ∣ k.natAbs * (B / g) := (Nat.mul_dvd_mul_iff_left hg).mp h'
    exact hcop.dvd_of_dvd_mul_right h''
  · intro h
    rw [← hAg, ← hBg]
    have heq : k.natAbs * (g * (B / g)) = g * (k.natAbs * (B / g)) := by ac_rfl
    rw [heq]
    exact Nat.mul_dvd_mul_left g (Nat.dvd_mul_right_of_dvd h (B / g))

private theorem gridKMin_iff {L S : Nat} (hL : 0 < L) (lo : Option (Decimal × Bool)) (k : Int) :
    loSat lo ⟨k * (L : Int), S⟩ ↔ match gridKMin L S lo with | none => True | some loK => loK ≤ k := by
  cases lo with
  | none => simp [loSat, gridKMin]
  | some p =>
    rcases p with ⟨a, strict⟩
    simp only [gridKMin]
    let N := a.mantissa * Decimal.pow10 S
    let D := (L : Int) * Decimal.pow10 a.scale
    have hD : 0 < D := Int.mul_pos (by omega) (Decimal.pow10_pos a.scale)
    have hmul : k * (L : Int) * Decimal.pow10 a.scale = k * D := by simp only [D]; ac_rfl
    cases strict with
    | false =>
      change a.le ⟨k * (L : Int), S⟩ ↔ (N + D - 1) / D ≤ k
      simp only [Decimal.le, hmul]
      change N ≤ k * D ↔ (N + D - 1) / D ≤ k
      have hdiv := Int.mul_ediv_add_emod (N + D - 1) D
      have hr0 := Int.emod_nonneg (N + D - 1) (by omega : D ≠ 0)
      have hrD := Int.emod_lt_of_pos (N + D - 1) hD
      constructor
      · intro hle
        by_cases h : (N + D - 1) / D ≤ k
        · exact h
        · have hklt : k + 1 ≤ (N + D - 1) / D := by omega
          have hmul2 := Int.mul_le_mul_of_nonneg_right hklt (by omega : 0 ≤ D)
          have : (k + 1) * D = k * D + D := Int.add_mul k 1 D |>.trans (by rw [Int.one_mul])
          have : D * ((N + D - 1) / D) = ((N + D - 1) / D) * D := Int.mul_comm _ _
          omega
      · intro hge
        have hmul2 := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ D)
        have : D * ((N + D - 1) / D) = ((N + D - 1) / D) * D := Int.mul_comm _ _
        omega
    | true =>
      change a.lt ⟨k * (L : Int), S⟩ ↔ N / D + 1 ≤ k
      simp only [Decimal.lt, hmul]
      change N < k * D ↔ N / D + 1 ≤ k
      have hdiv := Int.mul_ediv_add_emod N D
      have hr0 := Int.emod_nonneg N (by omega : D ≠ 0)
      have hrD := Int.emod_lt_of_pos N hD
      constructor
      · intro hlt
        by_cases h : N / D + 1 ≤ k
        · exact h
        · have hkle : k ≤ N / D := by omega
          have hmul2 := Int.mul_le_mul_of_nonneg_right hkle (by omega : 0 ≤ D)
          have : D * (N / D) = (N / D) * D := Int.mul_comm _ _
          omega
      · intro hge
        have hmul2 := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ D)
        have : (N / D + 1) * D = (N / D) * D + D := Int.add_mul (N / D) 1 D |>.trans (by rw [Int.one_mul])
        have : D * (N / D) = (N / D) * D := Int.mul_comm _ _
        omega

private theorem gridKMax_iff {L S : Nat} (hL : 0 < L) (hi : Option (Decimal × Bool)) (k : Int) :
    hiSat hi ⟨k * (L : Int), S⟩ ↔ match gridKMax L S hi with | none => True | some hiK => k ≤ hiK := by
  cases hi with
  | none => simp [hiSat, gridKMax]
  | some p =>
    rcases p with ⟨b, strict⟩
    simp only [gridKMax]
    let N := b.mantissa * Decimal.pow10 S
    let D := (L : Int) * Decimal.pow10 b.scale
    have hD : 0 < D := Int.mul_pos (by omega) (Decimal.pow10_pos b.scale)
    have hmul : k * (L : Int) * Decimal.pow10 b.scale = k * D := by simp only [D]; ac_rfl
    cases strict with
    | false =>
      change (Decimal.mk (k * (L : Int)) S).le b ↔ k ≤ N / D
      simp only [Decimal.le, hmul]
      change k * D ≤ N ↔ k ≤ N / D
      have hdiv := Int.mul_ediv_add_emod N D
      have hr0 := Int.emod_nonneg N (by omega : D ≠ 0)
      have hrD := Int.emod_lt_of_pos N hD
      constructor
      · intro hle
        by_cases h : k ≤ N / D
        · exact h
        · have hkge : N / D + 1 ≤ k := by omega
          have hmul2 := Int.mul_le_mul_of_nonneg_right hkge (by omega : 0 ≤ D)
          have : (N / D + 1) * D = (N / D) * D + D := Int.add_mul (N / D) 1 D |>.trans (by rw [Int.one_mul])
          have : D * (N / D) = (N / D) * D := Int.mul_comm _ _
          omega
      · intro hle
        have hmul2 := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ D)
        have : D * (N / D) = (N / D) * D := Int.mul_comm _ _
        omega
    | true =>
      change (Decimal.mk (k * (L : Int)) S).lt b ↔ k ≤ (N - 1) / D
      simp only [Decimal.lt, hmul]
      change k * D < N ↔ k ≤ (N - 1) / D
      have hdiv := Int.mul_ediv_add_emod (N - 1) D
      have hr0 := Int.emod_nonneg (N - 1) (by omega : D ≠ 0)
      have hrD := Int.emod_lt_of_pos (N - 1) hD
      constructor
      · intro hlt
        by_cases h : k ≤ (N - 1) / D
        · exact h
        · have hkge : (N - 1) / D + 1 ≤ k := by omega
          have hmul2 := Int.mul_le_mul_of_nonneg_right hkge (by omega : 0 ≤ D)
          have : ((N - 1) / D + 1) * D = ((N - 1) / D) * D + D :=
            Int.add_mul ((N - 1) / D) 1 D |>.trans (by rw [Int.one_mul])
          have : D * ((N - 1) / D) = ((N - 1) / D) * D := Int.mul_comm _ _
          omega
      · intro hle
        have hmul2 := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ D)
        have : D * ((N - 1) / D) = ((N - 1) / D) * D := Int.mul_comm _ _
        omega

private theorem numCandidatesOpen_complete (nc : NumCube)
    (hposP : ∀ d ∈ nc.posMults, 0 < d.mantissa)
    (hposN : ∀ d ∈ nc.negMults, 0 < d.mantissa)
    (hopen : ∀ a sa b sb, nc.lo = some (a, sa) → nc.hi = some (b, sb) → a.lt b)
    {x0 : Decimal} (hsat0 : nc.Sat x0) :
    ∃ x ∈ numCandidates.numCandidatesOpen nc, nc.Sat x := by
  rcases hsat0 with ⟨hbad, hlo0, hhi0, hpm0, hnm0, hex0⟩
  unfold numCandidates.numCandidatesOpen
  dsimp only
  let r := nc.excluded.length
  cases hEmpty : nc.posMults.isEmpty with
  | true =>
    simp only [↓reduceIte]
    have hpmNil : nc.posMults = [] := List.isEmpty_iff.mp hEmpty
    let sLo := match nc.lo with | none => 0 | some (a, _) => a.scale
    let sHi := match nc.hi with | none => 0 | some (b, _) => b.scale
    let sNeg := nc.negMults.foldl (fun acc d => max acc d.scale) 0
    let k := Nat.log2 (10 * (r + 2)) + 1
    let S := denseScale nc
    have hSdef : S = max (max sLo sHi) sNeg + k := rfl
    have hkPos : 1 ≤ k := by omega
    have h10k : 10 * (r + 2) < 10 ^ k :=
      Nat.lt_of_lt_of_le (pow_two_succ_log2_gt (10 * (r + 2))) (ten_pow_ge_two_pow k)
    have hSneg : ∀ d ∈ nc.negMults, d.scale < S := by
      intro d hd
      have hle := (foldl_max_le (fun d : Decimal => d.scale) nc.negMults 0).2 d hd
      omega
    have hpig : ∀ (ms : List Int),
        ms.length = r + 1 →
        (∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j → ms[i] ≠ ms[j]) →
        (∀ m ∈ ms, m % 10 = 1 ∧ loSat nc.lo ⟨m, S⟩ ∧ hiSat nc.hi ⟨m, S⟩) →
        ∃ x ∈ ms.map (fun m => Decimal.mk m S), nc.Sat x := by
      intro ms hlen hdist hall
      let cands := ms.map (fun m => Decimal.mk m S)
      have hnd : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≠ j → ¬cands[i].eqv cands[j] := by
        intro i j hi hj hne heqv
        simp only [cands, List.getElem_map, decimal_eqv_same_scale_iff] at heqv
        exact hdist i j (by simpa [cands] using hi) (by simpa [cands] using hj) hne heqv
      have hltLen : nc.excluded.length < cands.length := by simp [cands, hlen, r]
      rcases pigeonhole_rel Decimal.eqv Decimal.eqv_symm Decimal.eqv_trans
          Decimal.beqFast (fun a b => Decimal.beqFast_iff_eqv a b) nc.excluded cands hnd hltLen with
        ⟨x, hxMem, havoid⟩
      rcases List.mem_map.mp hxMem with ⟨m, hmMem, rfl⟩
      have ⟨hmod, hlo, hhi⟩ := hall m hmMem
      refine ⟨⟨m, S⟩, List.mem_map.mpr ⟨m, hmMem, rfl⟩, hbad, hlo, hhi, ?_, ?_, havoid⟩
      · intro d hd; rw [hpmNil] at hd; cases hd
      · intro d hd; exact not_isMultipleOf_of_mod10_one (hSneg d hd) hmod
    cases hLo : nc.lo with
    | some pa =>
      rcases pa with ⟨a, sa⟩
      dsimp only
      let A := a.mantissa * Decimal.pow10 (S - a.scale)
      have haS : a.scale ≤ S := by
        have hs : sLo = a.scale := by simp [sLo, hLo]
        omega
      let ms := (List.range (r + 1)).map fun (j : Nat) => (A / 10 + 1 + Int.ofNat j) * 10 + 1
      have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((A / 10 + 1 + Int.ofNat j) * 10 + 1) S) =
          ms.map (fun m => Decimal.mk m S) := by
        simp only [ms, List.map_map]; rfl
      rw [hmap]
      apply hpig ms (by simp [ms])
      · intro i j hi hj hne
        simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]
        omega
      · intro m hm
        rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
        have hjlt : j < r + 1 := List.mem_range.mp hj
        have hdiv := Int.mul_ediv_add_emod A 10
        have hr0 := Int.emod_nonneg A (by decide : (10 : Int) ≠ 0)
        have hr10 := Int.emod_lt_of_pos A (by decide : (0 : Int) < 10)
        have hjCast : Int.ofNat j = (j : Int) := Int.ofNat_eq_natCast j
        have hAlt : A < (A / 10 + 1 + Int.ofNat j) * 10 + 1 := by omega
        have hAle : (A / 10 + 1 + Int.ofNat j) * 10 + 1 ≤ A + 10 * (r : Int) + 11 := by omega
        have hLoLt : a.lt ⟨(A / 10 + 1 + Int.ofNat j) * 10 + 1, S⟩ := by
          rw [decimal_scaled_lt_iff haS (Nat.le_refl S)]
          simp only [Nat.sub_self, Decimal.pow10_zero, Int.mul_one]
          exact hAlt
        refine ⟨by omega, ?_, ?_⟩
        · rw [hLo]; cases sa <;> simp only [loSat]
          · exact decimal_le_of_lt hLoLt
          · exact hLoLt
        · cases hHi : nc.hi with
          | none => trivial
          | some pb =>
            rcases pb with ⟨b, sb⟩
            have hbS : b.scale ≤ S := by
              have hs : sHi = b.scale := by simp [sHi, hHi]
              omega
            have hab : a.lt b := hopen a sa b sb hLo hHi
            let sb0 := max a.scale b.scale
            have hsb0_le : sb0 ≤ max (max sLo sHi) sNeg := by
              have hs1 : sLo = a.scale := by simp [sLo, hLo]
              have hs2 : sHi = b.scale := by simp [sHi, hHi]
              omega
            have hlt0 : a.mantissa * Decimal.pow10 (sb0 - a.scale) < b.mantissa * Decimal.pow10 (sb0 - b.scale) :=
              (decimal_scaled_lt_iff (Nat.le_max_left _ _) (Nat.le_max_right _ _)).mp hab
            have hgap1 : (1 : Int) ≤ b.mantissa * Decimal.pow10 (sb0 - b.scale) - a.mantissa * Decimal.pow10 (sb0 - a.scale) := by omega
            have hpowGe : (10 * (r + 2) : Int) < Decimal.pow10 (S - sb0) := by
              have hleK : k ≤ S - sb0 := by omega
              have hpowMono : 10 ^ k ≤ 10 ^ (S - sb0) := Nat.pow_le_pow_right (by decide) hleK
              show (10 * (r + 2) : Int) < ((10 ^ (S - sb0) : Nat) : Int)
              omega
            have hAeq : A = a.mantissa * Decimal.pow10 (sb0 - a.scale) * Decimal.pow10 (S - sb0) := by
              have hadd : (sb0 - a.scale) + (S - sb0) = S - a.scale := by omega
              simp only [A, ← hadd, Decimal.pow10_add]; ac_rfl
            have hBeq : b.mantissa * Decimal.pow10 (S - b.scale) =
                b.mantissa * Decimal.pow10 (sb0 - b.scale) * Decimal.pow10 (S - sb0) := by
              have hadd : (sb0 - b.scale) + (S - sb0) = S - b.scale := by omega
              rw [← hadd, Decimal.pow10_add]; ac_rfl
            have hBA : b.mantissa * Decimal.pow10 (S - b.scale) - A ≥ Decimal.pow10 (S - sb0) := by
              rw [hAeq, hBeq, ← Int.sub_mul]
              have hmulP := Int.mul_le_mul_of_nonneg_right hgap1 (Int.le_of_lt (Decimal.pow10_pos (S - sb0)))
              rw [Int.one_mul] at hmulP; exact hmulP
            have hHiLt : (Decimal.mk ((A / 10 + 1 + Int.ofNat j) * 10 + 1) S).lt b := by
              rw [decimal_scaled_lt_iff (Nat.le_refl S) hbS]
              simp only [Nat.sub_self, Decimal.pow10_zero, Int.mul_one]
              omega
            cases sb <;> simp only [hiSat]
            · exact decimal_le_of_lt hHiLt
            · exact hHiLt
    | none =>
      dsimp only
      cases hHi : nc.hi with
      | some pb =>
        rcases pb with ⟨b, sb⟩
        dsimp only
        let B := b.mantissa * Decimal.pow10 (S - b.scale)
        have hbS : b.scale ≤ S := by
          have hs : sHi = b.scale := by simp [sHi, hHi]
          omega
        let ms := (List.range (r + 1)).map fun (j : Nat) => (B / 10 - 1 - Int.ofNat j) * 10 + 1
        have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((B / 10 - 1 - Int.ofNat j) * 10 + 1) S) =
            ms.map (fun m => Decimal.mk m S) := by
          simp only [ms, List.map_map]; rfl
        rw [hmap]
        apply hpig ms (by simp [ms])
        · intro i j hi hj hne
          simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]
          omega
        · intro m hm
          rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
          have hdiv := Int.mul_ediv_add_emod B 10
          have hr0 := Int.emod_nonneg B (by decide : (10 : Int) ≠ 0)
          have hr10 := Int.emod_lt_of_pos B (by decide : (0 : Int) < 10)
          have hjCast : Int.ofNat j = (j : Int) := Int.ofNat_eq_natCast j
          have hBlt : (B / 10 - 1 - Int.ofNat j) * 10 + 1 < B := by omega
          have hHiLt : (Decimal.mk ((B / 10 - 1 - Int.ofNat j) * 10 + 1) S).lt b := by
            rw [decimal_scaled_lt_iff (Nat.le_refl S) hbS]
            simp only [Nat.sub_self, Decimal.pow10_zero, Int.mul_one]
            exact hBlt
          refine ⟨by omega, by rw [hLo]; trivial, ?_⟩
          rw [hHi]; cases sb <;> simp only [hiSat]
          · exact decimal_le_of_lt hHiLt
          · exact hHiLt
      | none =>
        dsimp only
        let ms := (List.range (r + 1)).map fun (j : Nat) => Int.ofNat j * 10 + 1
        have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk (Int.ofNat j * 10 + 1) S) =
            ms.map (fun m => Decimal.mk m S) := by
          simp only [ms, List.map_map]; rfl
        rw [hmap]
        apply hpig ms (by simp [ms])
        · intro i j hi hj hne
          simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]
          omega
        · intro m hm
          rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
          exact ⟨by omega, by rw [hLo]; trivial, by rw [hHi]; trivial⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let S := gridScale nc
    let L := gridStep nc
    have hSge : ∀ d ∈ nc.posMults, d.scale ≤ S := fun d hd =>
      (foldl_max_le (fun d : Decimal => d.scale) nc.posMults 0).2 d hd
    have hLprops := foldl_lcm_props (fun d : Decimal => d.mantissa.natAbs * 10 ^ (S - d.scale))
      nc.posMults 1 (by decide) (fun d hd =>
        Nat.mul_pos (Int.natAbs_pos.mpr (by have := hposP d hd; omega)) (Nat.pow_pos (by decide)))
    have hLpos : 0 < L := hLprops.1
    have hLmem : ∀ d ∈ nc.posMults, d.mantissa.natAbs * 10 ^ (S - d.scale) ∣ L := hLprops.2.2.1
    have hGridPos : ∀ (k : Int) (d : Decimal), d ∈ nc.posMults → (Decimal.mk (k * (L : Int)) S).isMultipleOf d := by
      intro k d hd
      rw [isMultipleOf_iff_grid_single (hposP d hd) (hSge d hd)]
      rcases hLmem d hd with ⟨q, hq⟩
      refine ⟨k * (q : Int), ?_⟩
      rw [hq, Int.natCast_mul]
      have : k * ((d.mantissa.natAbs * 10 ^ (S - d.scale) : Nat) * (q : Int)) =
          k * (q : Int) * (d.mantissa.natAbs * 10 ^ (S - d.scale) : Nat) := by ac_rfl
      rw [this]; exact Decimal.eqv_refl _
    have hx0Grid : ∃ k0 : Int, x0.eqv ⟨k0 * (L : Int), S⟩ := by
      cases hpm : nc.posMults with
      | nil => rw [hpm] at hEmpty; cases hEmpty
      | cons d0 rest =>
        have hd0 : d0 ∈ nc.posMults := by rw [hpm]; exact List.mem_cons_self
        rcases (isMultipleOf_iff_grid_single (hposP d0 hd0) (hSge d0 hd0)).mp (hpm0 d0 hd0) with ⟨q0, hq0⟩
        let M : Int := q0 * ((d0.mantissa.natAbs * 10 ^ (S - d0.scale) : Nat) : Int)
        have hdvdAll : ∀ d ∈ nc.posMults, d.mantissa.natAbs * 10 ^ (S - d.scale) ∣ M.natAbs := by
          intro d hd
          have hmM : (Decimal.mk M S).isMultipleOf d :=
            (isMultipleOf_eqv_left hq0).mp (hpm0 d hd)
          rcases (isMultipleOf_iff_grid_single (hposP d hd) (hSge d hd)).mp hmM with ⟨qd, hqd⟩
          rw [decimal_eqv_same_scale_iff] at hqd
          rw [hqd, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.dvd_mul_left _ _
        have hLdvd : L ∣ M.natAbs := hLprops.2.2.2 M.natAbs (Nat.one_dvd _) hdvdAll
        have hLdvdInt : (L : Int) ∣ M := Int.ofNat_dvd_left.mpr hLdvd
        rcases hLdvdInt with ⟨k0, hk0⟩
        refine ⟨k0, ?_⟩
        have hMeq : M = k0 * (L : Int) := by rw [hk0, Int.mul_comm]
        rwa [← hMeq]
    rcases hx0Grid with ⟨k0, hk0⟩
    have hPge2 : ∀ e ∈ nc.negMults, 2 ≤ gridPeriod L S e := by
      intro e he
      have hnotMult : ¬(Decimal.mk (k0 * (L : Int)) S).isMultipleOf e := by
        rw [← isMultipleOf_eqv_left hk0]; exact hnm0 e he
      rw [grid_period_iff hLpos (hposN e he)] at hnotMult
      have hposP_e : 0 < gridPeriod L S e := by
        unfold gridPeriod
        let A := e.mantissa.natAbs * 10 ^ S
        let B := L * 10 ^ e.scale
        have hA : 0 < A := Nat.mul_pos (Int.natAbs_pos.mpr (by have := hposN e he; omega)) (Nat.pow_pos (by decide))
        have hgLe : Nat.gcd A B ≤ A := Nat.gcd_le_left B hA
        have hgPos : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
        exact Nat.div_pos hgLe hgPos
      by_cases h1 : gridPeriod L S e = 1
      · rw [h1] at hnotMult; exact absurd (Int.one_dvd k0) hnotMult
      · omega
    have hAnyFalse : nc.negMults.any (fun e => decide (gridPeriod (gridStep nc) (gridScale nc) e ≤ 1)) = false := by
      rw [List.any_eq_false]
      intro e he
      have hge := hPge2 e he
      have heq : gridPeriod (gridStep nc) (gridScale nc) e = gridPeriod L S e := rfl
      simp; omega
    rw [hAnyFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let P := gridNegPeriod nc
    have hPprops := foldl_lcm_props (gridPeriod L S) nc.negMults 1 (by decide)
      (fun e he => by have := hPge2 e he; omega)
    have hPpos : 0 < P := hPprops.1
    have hPmem : ∀ e ∈ nc.negMults, gridPeriod L S e ∣ P := hPprops.2.2.1
    have hAvoidNeg : ∀ (m : Int) (e : Decimal), e ∈ nc.negMults →
        ¬(Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S).isMultipleOf e := by
      intro m e he
      rw [grid_period_iff hLpos (hposN e he)]
      intro hdvd
      have hdP : (gridPeriod L S e : Int) ∣ (P : Int) := Int.ofNat_dvd.mpr (hPmem e he)
      have hdMP : (gridPeriod L S e : Int) ∣ m * (P : Int) := Int.dvd_mul_of_dvd_right hdP
      have hd1 : (gridPeriod L S e : Int) ∣ 1 := by
        have hsub := Int.dvd_sub hdvd hdMP
        have heq : m * (P : Int) + 1 - m * (P : Int) = 1 := by omega
        rwa [heq] at hsub
      have h1nat : gridPeriod L S e ∣ 1 := Int.ofNat_dvd.mp hd1
      have hle1 : gridPeriod L S e ≤ 1 := Nat.le_of_dvd (by decide) h1nat
      have hge2 := hPge2 e he
      omega
    have hk0Lo : match gridKMin L S nc.lo with | none => True | some loK => loK ≤ k0 := by
      rw [← gridKMin_iff hLpos]
      cases hLo : nc.lo with
      | none => trivial
      | some pa =>
        rcases pa with ⟨a, sa⟩
        rw [hLo] at hlo0
        have h1 : x0.le ⟨k0 * (L : Int), S⟩ := by simp only [Decimal.le, Decimal.eqv] at hk0 ⊢; omega
        cases sa <;> simp only [loSat] at hlo0 ⊢
        · exact decimal_le_trans hlo0 h1
        · exact decimal_lt_of_lt_of_le hlo0 h1
    have hk0Hi : match gridKMax L S nc.hi with | none => True | some hiK => k0 ≤ hiK := by
      rw [← gridKMax_iff hLpos]
      cases hHi : nc.hi with
      | none => trivial
      | some pb =>
        rcases pb with ⟨b, sb⟩
        rw [hHi] at hhi0
        have h1 : (Decimal.mk (k0 * (L : Int)) S).le x0 := by simp only [Decimal.le, Decimal.eqv] at hk0 ⊢; omega
        cases sb <;> simp only [hiSat] at hhi0 ⊢
        · exact decimal_le_trans h1 hhi0
        · exact decimal_lt_of_le_of_lt h1 hhi0
    have hpigGrid : ∀ (ms : List Int),
        ms.length = r + 1 →
        (∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j → ms[i] ≠ ms[j]) →
        (∀ m ∈ ms,
          (match gridKMin L S nc.lo with | none => True | some loK => loK ≤ m * (P : Int) + 1) ∧
          (match gridKMax L S nc.hi with | none => True | some hiK => m * (P : Int) + 1 ≤ hiK)) →
        ∃ x ∈ ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S), nc.Sat x := by
      intro ms hlen hdist hbounds
      let cands := ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S)
      have hnd : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≠ j → ¬cands[i].eqv cands[j] := by
        intro i j hi hj hne heqv
        simp only [cands, List.getElem_map, decimal_eqv_same_scale_iff] at heqv
        have hkEq : ms[i]'(by simpa [cands] using hi) * (P : Int) + 1 =
            ms[j]'(by simpa [cands] using hj) * (P : Int) + 1 :=
          Int.eq_of_mul_eq_mul_right (by omega : (L : Int) ≠ 0) heqv
        have hmEq : ms[i]'(by simpa [cands] using hi) = ms[j]'(by simpa [cands] using hj) :=
          Int.eq_of_mul_eq_mul_right (by omega : (P : Int) ≠ 0) (by omega)
        exact hdist i j (by simpa [cands] using hi) (by simpa [cands] using hj) hne hmEq
      have hltLen : nc.excluded.length < cands.length := by simp [cands, hlen, r]
      rcases pigeonhole_rel Decimal.eqv Decimal.eqv_symm Decimal.eqv_trans
          Decimal.beqFast (fun a b => Decimal.beqFast_iff_eqv a b) nc.excluded cands hnd hltLen with
        ⟨x, hxMem, havoid⟩
      rcases List.mem_map.mp hxMem with ⟨m, hmMem, rfl⟩
      have ⟨hbLo, hbHi⟩ := hbounds m hmMem
      refine ⟨_, List.mem_map.mpr ⟨m, hmMem, rfl⟩, hbad, ?_, ?_, hGridPos _, hAvoidNeg m, havoid⟩
      · exact (gridKMin_iff hLpos nc.lo _).mpr hbLo
      · exact (gridKMax_iff hLpos nc.hi _).mpr hbHi
    cases hMin : gridKMin L S nc.lo with
    | some loK =>
      rw [hMin] at hk0Lo
      dsimp only
      cases hMax : gridKMax L S nc.hi with
      | some hiK =>
        rw [hMax] at hk0Hi
        dsimp only
        have hloLeHi : ¬(hiK < loK) := by omega
        simp only [hloLeHi, ↓reduceIte]
        split
        · rename_i hnarrow
          have hmem : Decimal.mk (k0 * (L : Int)) S ∈
              (List.range ((hiK - loK).toNat + 1)).map fun (i : Nat) => Decimal.mk ((loK + Int.ofNat i) * (L : Int)) S := by
            rw [List.mem_map]
            refine ⟨(k0 - loK).toNat, List.mem_range.mpr (by omega), ?_⟩
            have hcast : Int.ofNat (k0 - loK).toNat = ((k0 - loK).toNat : Int) := Int.ofNat_eq_natCast _
            have : loK + Int.ofNat (k0 - loK).toNat = k0 := by omega
            rw [this]
          refine ⟨⟨k0 * (L : Int), S⟩, hmem, hbad,
            (gridKMin_iff hLpos nc.lo k0).mpr (by rw [hMin]; exact hk0Lo),
            (gridKMax_iff hLpos nc.hi k0).mpr (by rw [hMax]; exact hk0Hi),
            hGridPos k0,
            fun e he => by rw [← isMultipleOf_eqv_left hk0]; exact hnm0 e he,
            fun e he heqv => hex0 e he (Decimal.eqv_trans hk0 heqv)⟩
        · rename_i hnarrow
          have hnarrowP : ¬((hiK - loK).toNat ≤ (r + 2) * P) := hnarrow
          let m0 := loK / (P : Int) + 1
          let ms := (List.range (r + 1)).map fun (j : Nat) => m0 + Int.ofNat j
          have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 + Int.ofNat j) * (P : Int) + 1) * (L : Int)) S) =
              ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S) := by
            simp only [ms, List.map_map]; rfl
          rw [hmap]
          apply hpigGrid ms (by simp [ms])
          · intro i j hi hj hne; simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]; omega
          · intro m hm
            rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
            have hjlt : j < r + 1 := List.mem_range.mp hj
            have hjCast : Int.ofNat j = (j : Int) := Int.ofNat_eq_natCast j
            rw [hMin, hMax]
            have hdiv := Int.mul_ediv_add_emod loK (P : Int)
            have hr0 := Int.emod_nonneg loK (by omega : (P : Int) ≠ 0)
            have hrP := Int.emod_lt_of_pos loK (by omega : (0 : Int) < (P : Int))
            have hcomm : (P : Int) * (loK / (P : Int)) = (loK / (P : Int)) * (P : Int) := Int.mul_comm _ _
            have hexp : (m0 + Int.ofNat j) * (P : Int) = (loK / (P : Int)) * (P : Int) + (1 + Int.ofNat j) * (P : Int) := by
              simp only [m0]
              have h1 : (loK / (P : Int) + 1 + Int.ofNat j) = loK / (P : Int) + (1 + Int.ofNat j) := by omega
              rw [h1, Int.add_mul]
            have hj1P : (P : Int) ≤ (1 + Int.ofNat j) * (P : Int) := by
              have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ 1 + Int.ofNat j) (by omega : (0 : Int) ≤ (P : Int))
              simpa using this
            have hjrP : (1 + Int.ofNat j) * (P : Int) ≤ ((r + 1 : Nat) : Int) * (P : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have hgap : (((r + 2) * P : Nat) : Int) < hiK - loK := by omega
            have hgap2 : ((r + 1 : Nat) : Int) * (P : Int) + (P : Int) = (((r + 2) * P : Nat) : Int) := by
              rw [Int.natCast_mul]
              have : ((r + 2 : Nat) : Int) = ((r + 1 : Nat) : Int) + 1 := by omega
              rw [this, Int.add_mul, Int.one_mul]
            omega
      | none =>
        dsimp only
        let m0 := loK / (P : Int) + 1
        let ms := (List.range (r + 1)).map fun (j : Nat) => m0 + Int.ofNat j
        have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 + Int.ofNat j) * (P : Int) + 1) * (L : Int)) S) =
            ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S) := by
          simp only [ms, List.map_map]; rfl
        rw [hmap]
        apply hpigGrid ms (by simp [ms])
        · intro i j hi hj hne; simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]; omega
        · intro m hm
          rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
          have hjCast : Int.ofNat j = (j : Int) := Int.ofNat_eq_natCast j
          rw [hMin, hMax]
          have hdiv := Int.mul_ediv_add_emod loK (P : Int)
          have hrP := Int.emod_lt_of_pos loK (by omega : (0 : Int) < (P : Int))
          have hcomm : (P : Int) * (loK / (P : Int)) = (loK / (P : Int)) * (P : Int) := Int.mul_comm _ _
          have hexp : (m0 + Int.ofNat j) * (P : Int) = (loK / (P : Int)) * (P : Int) + (1 + Int.ofNat j) * (P : Int) := by
            simp only [m0]
            have h1 : (loK / (P : Int) + 1 + Int.ofNat j) = loK / (P : Int) + (1 + Int.ofNat j) := by omega
            rw [h1, Int.add_mul]
          have hj1P : (P : Int) ≤ (1 + Int.ofNat j) * (P : Int) := by
            have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ 1 + Int.ofNat j) (by omega : (0 : Int) ≤ (P : Int))
            simpa using this
          exact ⟨by omega, trivial⟩
    | none =>
      dsimp only
      cases hMax : gridKMax L S nc.hi with
      | some hiK =>
        dsimp only
        let m0 := hiK / (P : Int) - 1
        let ms := (List.range (r + 1)).map fun (j : Nat) => m0 - Int.ofNat j
        have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk (((m0 - Int.ofNat j) * (P : Int) + 1) * (L : Int)) S) =
            ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S) := by
          simp only [ms, List.map_map]; rfl
        rw [hmap]
        apply hpigGrid ms (by simp [ms])
        · intro i j hi hj hne; simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]; omega
        · intro m hm
          rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
          have hjCast : Int.ofNat j = (j : Int) := Int.ofNat_eq_natCast j
          rw [hMin, hMax]
          have hdiv := Int.mul_ediv_add_emod hiK (P : Int)
          have hr0 := Int.emod_nonneg hiK (by omega : (P : Int) ≠ 0)
          have hcomm : (P : Int) * (hiK / (P : Int)) = (hiK / (P : Int)) * (P : Int) := Int.mul_comm _ _
          have hexp : (m0 - Int.ofNat j) * (P : Int) = (hiK / (P : Int)) * (P : Int) - (1 + Int.ofNat j) * (P : Int) := by
            simp only [m0]
            have h1 : (hiK / (P : Int) - 1 - Int.ofNat j) = hiK / (P : Int) - (1 + Int.ofNat j) := by omega
            rw [h1, Int.sub_mul]
          have hj1P : (P : Int) ≤ (1 + Int.ofNat j) * (P : Int) := by
            have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ 1 + Int.ofNat j) (by omega : (0 : Int) ≤ (P : Int))
            simpa using this
          exact ⟨trivial, by omega⟩
      | none =>
        dsimp only
        let ms := (List.range (r + 1)).map fun (j : Nat) => Int.ofNat j
        have hmap : ((List.range (r + 1)).map fun (j : Nat) => Decimal.mk ((Int.ofNat j * (P : Int) + 1) * (L : Int)) S) =
            ms.map (fun m => Decimal.mk ((m * (P : Int) + 1) * (L : Int)) S) := by
          simp only [ms, List.map_map]; rfl
        rw [hmap]
        apply hpigGrid ms (by simp [ms])
        · intro i j hi hj hne; simp only [ms, List.getElem_map, List.getElem_range, Int.ofNat_eq_natCast]; omega
        · intro m _; rw [hMin, hMax]; exact ⟨trivial, trivial⟩

theorem solveNumCube_complete {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .num = true)
    (hno : findPosConst cube = none)
    {x0 : Decimal} (hsat : cube.all (Lit.eval · (.num x0)) = true) :
    (solveNumCube cube).isSome = true := by
  let nc := parseNumCube cube
  have hnc0 : nc.Sat x0 := (parseNumCube_sat_iff htag hno x0).mp hsat
  have hcand : ∃ x ∈ numCandidates nc, nc.Sat x := by
    unfold numCandidates
    simp only [hnc0.1, Bool.false_eq_true, ↓reduceIte]
    cases hLo : nc.lo with
    | none =>
      exact numCandidatesOpen_complete nc (parseNumCube_pos_pos cube) (parseNumCube_neg_pos cube)
        (fun _ _ _ _ hl _ => by rw [hLo] at hl; cases hl) hnc0
    | some pa =>
      rcases pa with ⟨a, sa⟩
      cases hHi : nc.hi with
      | none =>
        exact numCandidatesOpen_complete nc (parseNumCube_pos_pos cube) (parseNumCube_neg_pos cube)
          (fun _ _ _ _ _ hh => by rw [hHi] at hh; cases hh) hnc0
      | some pb =>
        rcases pb with ⟨b, sb⟩
        have hlo0 := hnc0.2.1; rw [hLo] at hlo0
        have hhi0 := hnc0.2.2.1; rw [hHi] at hhi0
        have haLeX : a.le x0 := by cases sa <;> simp only [loSat] at hlo0; exact hlo0; exact decimal_le_of_lt hlo0
        have hxLeB : x0.le b := by cases sb <;> simp only [hiSat] at hhi0; exact hhi0; exact decimal_le_of_lt hhi0
        have haLeB : a.le b := decimal_le_trans haLeX hxLeB
        have hNotBLtA : b.bltFast a = false := by
          cases h : b.bltFast a with
          | false => rfl
          | true => exact absurd (decimal_lt_of_lt_of_le ((Decimal.bltFast_iff_lt b a).mp h) haLeB) decimal_lt_irrefl
        simp only [hNotBLtA, Bool.false_eq_true, ↓reduceIte]
        cases hEq : a.beqFast b with
        | true =>
          have hab : a.eqv b := (Decimal.beqFast_iff_eqv a b).mp hEq
          have hbLeA : b.le a := by simp only [Decimal.le, Decimal.eqv] at hab ⊢; omega
          have hnoStrict : (sa || sb) = false := by
            cases sa <;> cases sb <;> try rfl
            · simp only [hiSat] at hhi0
              exact absurd (decimal_lt_of_le_of_lt haLeX (decimal_lt_of_lt_of_le hhi0 hbLeA)) decimal_lt_irrefl
            · simp only [loSat] at hlo0
              exact absurd (decimal_lt_of_lt_of_le hlo0 (decimal_le_trans hxLeB hbLeA)) decimal_lt_irrefl
            · simp only [loSat] at hlo0
              exact absurd (decimal_lt_of_lt_of_le hlo0 (decimal_le_trans hxLeB hbLeA)) decimal_lt_irrefl
          simp only [↓reduceIte, hnoStrict, Bool.false_eq_true]
          have hxEqA : x0.eqv a := decimal_eqv_of_le_le (decimal_le_trans hxLeB hbLeA) haLeX
          have haSat : cube.all (Lit.eval · (.num a)) = true := by
            rw [List.all_eq_true]
            intro l hl
            rw [Lit.eval_of_eqv l (by simp [Value.WellFormed]) (by simp [Value.WellFormed])
              (show (Value.num a).eqv (.num x0) by rw [Value.eqv.eq_def]; exact Decimal.eqv_symm hxEqA)]
            exact List.all_eq_true.mp hsat l hl
          exact ⟨a, List.mem_cons_self, (parseNumCube_sat_iff htag hno a).mp haSat⟩
        | false =>
          have haLtB : a.lt b := by
            have hne : ¬a.eqv b := by rw [← Decimal.beqFast_iff_eqv, hEq]; decide
            simp only [Decimal.le, Decimal.lt, Decimal.eqv] at haLeB hne ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact numCandidatesOpen_complete nc (parseNumCube_pos_pos cube) (parseNumCube_neg_pos cube)
            (fun a' sa' b' sb' hl hh => by
              rw [hLo] at hl; rw [hHi] at hh
              injection hl with hpa; injection hh with hpb
              have := congrArg Prod.fst hpa; have := congrArg Prod.fst hpb
              subst_vars; exact haLtB) hnc0
  rcases hcand with ⟨x, hxMem, hxSat⟩
  have hEval : cube.all (Lit.eval · (.num x)) = true := (parseNumCube_sat_iff htag hno x).mpr hxSat
  unfold solveNumCube
  cases hf : (numCandidates nc).find? (fun y => cube.all (Lit.eval · (.num y))) with
  | some _ => rfl
  | none =>
    have hall := List.find?_eq_none.mp hf x hxMem
    rw [hEval] at hall; exact absurd rfl hall

/-! #### Exact String Domain Solver (`solveStrCube`) -/

/-- Parsed summary of string literals in a cube. -/
structure StrCube where
  /-- Minimum required string length. -/
  lo : Nat := 0
  /-- Optional maximum allowed string length. -/
  hi : Option Nat := none
  /-- Excluded string constants from negated `const`/`enum` literals. -/
  excluded : List String := []

/-- Parse a list of string-domain literals into a `StrCube`. -/
def parseStrCube : List Lit → StrCube
  | [] => {}
  | l :: rest =>
      let sc := parseStrCube rest
      match l with
      | .strMinLen k => { sc with lo := max k sc.lo }
      | .strMaxLen k => { sc with hi := match sc.hi with | none => some k | some h => some (min k h) }
      | .strNeq s => { sc with excluded := s :: sc.excluded }
      | _ => sc

/-- Satisfaction predicate of a `StrCube` on a string `s`. -/
def StrCube.Sat (sc : StrCube) (s : String) : Prop :=
  sc.lo ≤ s.length ∧
  (match sc.hi with | none => True | some h => s.length ≤ h) ∧
  (∀ t ∈ sc.excluded, s ≠ t)

private theorem parseStrCube_sat_iff {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .str = true)
    (hno : findPosConst cube = none) (s : String) :
    cube.all (Lit.eval · (.str s)) = true ↔ (parseStrCube cube).Sat s := by
  induction cube with
  | nil => simp [parseStrCube, StrCube.Sat]
  | cons l rest ih =>
    have htagR : ∀ l' ∈ rest, l'.matchesTag .str = true := fun l' hm => htag l' (List.mem_cons_of_mem _ hm)
    have hml := htag l List.mem_cons_self
    cases l with
    | posConst c => exact absurd List.mem_cons_self (findPosConst_eq_none_no_posConst hno c)
    | strMinLen k =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, decide_eq_true_eq, parseStrCube, StrCube.Sat, Nat.max_le]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩,
             fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    | strMaxLen k =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, decide_eq_true_eq, parseStrCube, StrCube.Sat]
      cases (parseStrCube rest).hi with
      | none => exact ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h2, h1, h4⟩, fun ⟨h2, h1, h4⟩ => ⟨h1, h2, trivial, h4⟩⟩
      | some h =>
        simp only [Nat.le_min]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, ⟨h1, h3⟩, h4⟩, fun ⟨h2, ⟨h1, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    | strNeq t =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, bne_iff_ne, ne_eq, parseStrCube, StrCube.Sat, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h3, ⟨h1, h4⟩⟩,
             fun ⟨h2, h3, ⟨h1, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
    | _ => cases hml

/-- Exhaustive enumeration of all valid Unicode scalar values (`Char`) in Lean 4.
Only ever invoked in the theoretical completeness fallback when `excluded.length ≥ 55296`. -/
def allValidChars : List Char :=
  (List.range 0xD800).map Char.ofNat ++
  (List.range (0x110000 - 0xE000)).map fun i => Char.ofNat (0xE000 + i)

private theorem mem_allValidChars (c : Char) : c ∈ allValidChars := by
  unfold allValidChars
  rw [List.mem_append, List.mem_map, List.mem_map]
  have htn : c.toNat = c.val.toNat := rfl
  rcases c.isValidChar_val with h1 | ⟨h2, h3⟩
  · left
    exact ⟨c.toNat, List.mem_range.mpr (by omega), Char.ofNat_toNat c⟩
  · right
    refine ⟨c.toNat - 0xE000, List.mem_range.mpr (by omega), ?_⟩
    have : 0xE000 + (c.toNat - 0xE000) = c.toNat := by omega
    rw [this, Char.ofNat_toNat c]

/-- Exhaustive enumeration of all strings of length `n` (only used in the `r ≥ 55296` fallback). -/
def allStringsOfLen : Nat → List String
  | 0 => [""]
  | n + 1 => allValidChars.flatMap fun c => (allStringsOfLen n).map fun s => String.ofList (c :: s.toList)

private theorem mem_allStringsOfLen (n : Nat) (s : String) (hlen : s.length = n) :
    s ∈ allStringsOfLen n := by
  induction n generalizing s with
  | zero =>
    simp only [allStringsOfLen, List.mem_cons, List.not_mem_nil, or_false]
    have hnil : s.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [String.length_toList] using hlen)
    rw [← String.ofList_toList (s := s), hnil, String.ofList_nil]
  | succ k ih =>
    have hcs : s.toList.length = k + 1 := by simpa [String.length_toList] using hlen
    cases htl : s.toList with
    | nil => rw [htl] at hcs; cases hcs
    | cons c rest =>
      rw [htl] at hcs
      simp only [allStringsOfLen, List.mem_flatMap, List.mem_map]
      refine ⟨c, mem_allValidChars c, String.ofList rest, ih (String.ofList rest) ?_, ?_⟩
      · rw [String.length_ofList]; simp only [List.length_cons] at hcs; omega
      · rw [String.toList_ofList, ← htl, String.ofList_toList]

/-- Exhaustive enumeration of all strings with `lo ≤ s.length ≤ hi` (`r ≥ 55296` fallback). -/
def allStringsInRange (lo hi : Nat) : List String :=
  (List.range (hi + 1 - lo)).flatMap fun i => allStringsOfLen (lo + i)

private theorem mem_allStringsInRange {lo hi : Nat} {s : String}
    (h1 : lo ≤ s.length) (h2 : s.length ≤ hi) : s ∈ allStringsInRange lo hi := by
  unfold allStringsInRange
  rw [List.mem_flatMap]
  refine ⟨s.length - lo, List.mem_range.mpr (by omega), mem_allStringsOfLen _ s (by omega)⟩

/-- Finite, provably complete candidate list for a parsed `StrCube`. -/
def strCandidates (sc : StrCube) : List String :=
  match sc.hi with
  | none =>
      let maxEx := sc.excluded.foldl (fun acc s => max acc s.length) 0
      [String.ofList (List.replicate (max sc.lo (maxEx + 1)) 'a')]
  | some h =>
      if h < sc.lo then []
      else if h == 0 then [""]
      else if sc.excluded.length < 55296 then
        let len := max sc.lo 1
        (List.range (sc.excluded.length + 1)).map fun j =>
          String.ofList (Char.ofNat j :: List.replicate (len - 1) 'a')
      else
        allStringsInRange sc.lo h

/-- Exact string cube solver (sound and complete on any string cube without `posConst`). -/
def solveStrCube (cube : List Lit) : Option Value :=
  (strCandidates (parseStrCube cube)).find? (fun s => cube.all (Lit.eval · (.str s))) |>.map Value.str

theorem solveStrCube_sound {cube : List Lit} {w : Value} (h : solveStrCube cube = some w) :
    w.WellFormed ∧ valueTag w = .str ∧ cube.all (Lit.eval · w) = true := by
  unfold solveStrCube at h
  cases hf : (strCandidates (parseStrCube cube)).find? (fun s => cube.all (Lit.eval · (.str s))) with
  | none => rw [hf] at h; cases h
  | some s =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    have hsat : cube.all (Lit.eval · (.str s)) = true :=
      List.find?_some (p := fun y => cube.all (Lit.eval · (.str y))) hf
    exact ⟨by simp [Value.WellFormed], rfl, hsat⟩

private theorem char_toNat_ofNat_lt {n : Nat} (h : n < 55296) : (Char.ofNat n).toNat = n := by
  have hv : Nat.IsValidChar n := Or.inl h
  unfold Char.ofNat
  simp only [hv, ↓reduceDIte, Char.toNat, Char.ofNatAux]
  rfl

theorem solveStrCube_complete {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .str = true)
    (hno : findPosConst cube = none)
    {s0 : String} (hsat : cube.all (Lit.eval · (.str s0)) = true) :
    (solveStrCube cube).isSome = true := by
  let sc := parseStrCube cube
  have hsc0 : sc.Sat s0 := (parseStrCube_sat_iff htag hno s0).mp hsat
  rcases hsc0 with ⟨hlo0, hhi0, hex0⟩
  have hcand : ∃ s ∈ strCandidates sc, sc.Sat s := by
    unfold strCandidates
    cases hHi : sc.hi with
    | none =>
      let maxEx := sc.excluded.foldl (fun acc s => max acc s.length) 0
      let w := String.ofList (List.replicate (max sc.lo (maxEx + 1)) 'a')
      refine ⟨w, List.mem_cons_self, ?_, by rw [hHi]; trivial, ?_⟩
      · simp only [w, String.length_ofList, List.length_replicate]; omega
      · intro t ht heq
        have hlenT := (foldl_max_le String.length sc.excluded 0).2 t ht
        have hlenW : w.length = max sc.lo (maxEx + 1) := by
          simp only [w, String.length_ofList, List.length_replicate]
        rw [heq] at hlenW; omega
    | some h =>
      rw [hHi] at hhi0
      have hnotlt : ¬(h < sc.lo) := by omega
      simp only [hnotlt, ↓reduceIte]
      by_cases hh0 : h = 0
      · subst hh0
        simp only [beq_self_eq_true, ↓reduceIte]
        have hs0nil : s0 = "" := by
          have h0 : s0.toList.length = 0 := by rw [String.length_toList]; omega
          have := List.eq_nil_of_length_eq_zero h0
          rw [← String.ofList_toList (s := s0), this, String.ofList_nil]
        subst hs0nil
        exact ⟨"", List.mem_cons_self, hlo0, by rw [hHi]; exact hhi0, hex0⟩
      · have hne0 : (h == 0) = false := beq_false_of_ne hh0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        by_cases hsmall : sc.excluded.length < 55296
        · simp only [hsmall, ↓reduceIte]
          let len := max sc.lo 1
          let cands := (List.range (sc.excluded.length + 1)).map fun j =>
            String.ofList (Char.ofNat j :: List.replicate (len - 1) 'a')
          have hnd : ∀ i j (hi : i < cands.length) (hj : j < cands.length), i ≠ j → cands[i] ≠ cands[j] := by
            intro i j hi hj hne heq
            simp only [cands, List.getElem_map, List.getElem_range] at heq
            have htl := congrArg String.toList heq
            simp only [String.toList_ofList, List.cons.injEq] at htl
            have htn := congrArg Char.toNat htl.1
            have hiLt : i < 55296 := by simp [cands] at hi; omega
            have hjLt : j < 55296 := by simp [cands] at hj; omega
            rw [char_toNat_ofNat_lt hiLt, char_toNat_ofNat_lt hjLt] at htn
            exact hne htn
          have hltLen : sc.excluded.length < cands.length := by simp [cands]
          rcases pigeonhole_rel Eq Eq.symm Eq.trans (· == ·) (fun a b => beq_iff_eq)
              sc.excluded cands hnd hltLen with ⟨s, hsMem, havoid⟩
          rcases List.mem_map.mp hsMem with ⟨j, _, rfl⟩
          refine ⟨_, hsMem, ?_, ?_, havoid⟩
          · simp only [String.length_ofList, List.length_cons, List.length_replicate, len]; omega
          · rw [hHi]; simp only [String.length_ofList, List.length_cons, List.length_replicate, len]; omega
        · simp only [hsmall, ↓reduceIte]
          exact ⟨s0, mem_allStringsInRange hlo0 hhi0, hlo0, by rw [hHi]; exact hhi0, hex0⟩
  rcases hcand with ⟨s, hsMem, hsSat⟩
  have hEval : cube.all (Lit.eval · (.str s)) = true := (parseStrCube_sat_iff htag hno s).mpr hsSat
  unfold solveStrCube
  cases hf : (strCandidates sc).find? (fun y => cube.all (Lit.eval · (.str y))) with
  | some _ => rfl
  | none =>
    have hall := List.find?_eq_none.mp hf s hsMem
    rw [hEval] at hall; exact absurd rfl hall

/-! ### Section 4: Container Solvers (`solveArrCube`, `solveObjCube`), Recursive Decider, and Headline Theorems -/

/-! #### Shared Helpers for `Form.bigAnd` Depth & Conjunction Solving -/

/-- Solve a conjunction of child formulas: returns `some .null` directly when empty (so depth-0
container cubes never invoke `rec`), otherwise delegates `Form.bigAnd fs` to `rec`. -/
def solveConj (rec : Form → Option Value) (fs : List Form) : Option Value :=
  if fs.isEmpty then some .null else rec (Form.bigAnd fs)

private theorem solveConj_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {fs : List Form} (hfs : ∀ g ∈ fs, g.depth ≤ d) {w : Value}
    (h : solveConj rec fs = some w) :
    w.WellFormed ∧ fs.all (·.eval w) = true := by
  unfold solveConj at h
  cases he : fs.isEmpty with
  | true =>
    have hnil : fs = [] := List.isEmpty_iff.mp he
    subst hnil
    simp only [he, ↓reduceIte, Option.some.injEq] at h; subst h
    exact ⟨by simp [Value.WellFormed], rfl⟩
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hwf, hev⟩ := hSound (Form.bigAnd fs) w (Form.depth_bigAnd_le fs d hfs) h
    rw [Form.eval_bigAnd] at hev
    exact ⟨hwf, hev⟩

private theorem solveConj_sound_zero {rec : Form → Option Value}
    {fs : List Form} (hfs : ∀ g ∈ fs, g.depth + 1 ≤ 0) {w : Value}
    (h : solveConj rec fs = some w) :
    w.WellFormed ∧ fs.all (·.eval w) = true := by
  have hnil : fs = [] := by
    cases fs with
    | nil => rfl
    | cons g _ => have := hfs g List.mem_cons_self; omega
  subst hnil
  simp only [solveConj, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
  subst h
  exact ⟨by simp [Value.WellFormed], rfl⟩

private theorem solveConj_complete {rec : Form → Option Value} {d : Nat}
    (hComp : ∀ f v, f.depth ≤ d → v.WellFormed → f.eval v = true → (rec f).isSome = true)
    {fs : List Form} (hfs : ∀ g ∈ fs, g.depth ≤ d) {v : Value}
    (hwf : v.WellFormed) (hsat : fs.all (·.eval v) = true) :
    (solveConj rec fs).isSome = true := by
  unfold solveConj
  cases he : fs.isEmpty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hComp (Form.bigAnd fs) v (Form.depth_bigAnd_le fs d hfs) hwf (by rw [Form.eval_bigAnd]; exact hsat)

private theorem solveConj_complete_zero {rec : Form → Option Value}
    {fs : List Form} (hfs : ∀ g ∈ fs, g.depth + 1 ≤ 0) :
    (solveConj rec fs).isSome = true := by
  have hnil : fs = [] := by
    cases fs with
    | nil => rfl
    | cons g _ => have := hfs g List.mem_cons_self; omega
  subst hnil; rfl

/-- Sequence `Option` over a list: returns `some ws` iff every element maps to `some`. -/
def mapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest =>
      match f a, mapMOption f rest with
      | some b, some bs => some (b :: bs)
      | _, _ => none

private theorem mapMOption_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : mapMOption f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp only [mapMOption, Option.some.injEq] at h; subst h; rfl
  | cons a rest ih =>
    simp only [mapMOption] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hr : mapMOption f rest with
      | none => rw [ha, hr] at h; cases h
      | some bs =>
        rw [ha, hr] at h
        simp only [Option.some.injEq] at h; subst h
        simp [ih hr]

private theorem mapMOption_getElem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : mapMOption f xs = some ys) (i : Nat) (hi : i < xs.length) :
    f xs[i] = some (ys[i]'(by rw [mapMOption_length h]; exact hi)) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [mapMOption] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hr : mapMOption f rest with
      | none => rw [ha, hr] at h; cases h
      | some bs =>
        rw [ha, hr] at h
        simp only [Option.some.injEq] at h; subst h
        cases i with
        | zero => exact ha
        | succ i' => exact ih hr i' (by simp at hi; exact hi)

private theorem mapMOption_complete {α β : Type} {f : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, (f x).isSome = true) : (mapMOption f xs).isSome = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [mapMOption]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hfa : f a with
    | none => rw [hfa] at ha; cases ha
    | some b =>
      cases hfr : mapMOption f rest with
      | none => rw [hfr] at hr; cases hr
      | some bs => rfl

/-! #### Exact Array Cube Solver (`solveArrCube`) -/

/-- Parsed summary of array literals in a cube. -/
structure ArrCube where
  /-- Minimum required array length. -/
  lo : Nat := 0
  /-- Optional maximum allowed array length. -/
  hi : Option Nat := none
  /-- Positional element constraints `(index, formula)`. -/
  elems : List (Nat × Form) := []
  /-- Universal tail constraints `(startIndex, formula)`. -/
  tails : List (Nat × Form) := []
  /-- Existential tail constraints `(startIndex, formula)`. -/
  exTails : List (Nat × Form) := []

/-- Parse a list of array-domain literals into an `ArrCube`. -/
def parseArrCube : List Lit → ArrCube
  | [] => {}
  | l :: rest =>
      let ac := parseArrCube rest
      match l with
      | .arrMinLen k => { ac with lo := max k ac.lo }
      | .arrMaxLen k => { ac with hi := match ac.hi with | none => some k | some h => some (min k h) }
      | .arrElem i f => { ac with elems := (i, f) :: ac.elems }
      | .arrTail s f => { ac with tails := (s, f) :: ac.tails }
      | .arrExistsTail s f => { ac with exTails := (s, f) :: ac.exTails }
      | _ => ac

/-- Satisfaction predicate of an `ArrCube` on a list of JSON elements `xs`. -/
def ArrCube.Sat (ac : ArrCube) (xs : List Value) : Prop :=
  ac.lo ≤ xs.length ∧
  (match ac.hi with | none => True | some h => xs.length ≤ h) ∧
  (∀ p ∈ ac.elems, match xs[p.1]? with | none => True | some x => p.2.eval x = true) ∧
  (∀ p ∈ ac.tails, ∀ i (hi : i < xs.length), p.1 ≤ i → p.2.eval xs[i] = true) ∧
  (∀ p ∈ ac.exTails, ∃ i, ∃ (hi : i < xs.length), p.1 ≤ i ∧ p.2.eval xs[i] = true)

private theorem parseArrCube_depths {cube : List Lit} {d : Nat}
    (hd : ∀ l ∈ cube, l.childDepth ≤ d) :
    (∀ p ∈ (parseArrCube cube).elems, p.2.depth + 1 ≤ d) ∧
    (∀ p ∈ (parseArrCube cube).tails, p.2.depth + 1 ≤ d) ∧
    (∀ p ∈ (parseArrCube cube).exTails, p.2.depth + 1 ≤ d) := by
  induction cube with
  | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons l rest ih =>
    have ⟨h1, h2, h3⟩ := ih (fun l' hm => hd l' (List.mem_cons_of_mem _ hm))
    have hl := hd l List.mem_cons_self
    cases l with
    | arrElem i f =>
      simp only [parseArrCube, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hl, h1⟩, h2, h3⟩
    | arrTail s f =>
      simp only [parseArrCube, List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, ⟨hl, h2⟩, h3⟩
    | arrExistsTail s f =>
      simp only [parseArrCube, List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, h2, ⟨hl, h3⟩⟩
    | _ => exact ⟨h1, h2, h3⟩

private theorem drop_all_iff {α : Type} (xs : List α) (s : Nat) (p : α → Bool) :
    (xs.drop s).all p = true ↔ ∀ i (hi : i < xs.length), s ≤ i → p xs[i] = true := by
  rw [List.all_eq_true]
  constructor
  · intro hall i hi hsi
    have hlt : i - s < (xs.drop s).length := by simp; omega
    have hmem : (xs.drop s)[i - s]'hlt ∈ xs.drop s := List.getElem_mem hlt
    have hget : (xs.drop s)[i - s]'hlt = xs[i]'hi := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hget]
    exact hall _ hmem
  · intro hall x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    have hjlt : s + j < xs.length := by simp at hj; omega
    rw [List.getElem_drop]
    exact hall (s + j) hjlt (by omega)

private theorem drop_any_iff {α : Type} (xs : List α) (s : Nat) (p : α → Bool) :
    (xs.drop s).any p = true ↔ ∃ i, ∃ (hi : i < xs.length), s ≤ i ∧ p xs[i] = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hpx⟩
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    have hjlt : s + j < xs.length := by simp at hj; omega
    rw [List.getElem_drop] at hpx
    exact ⟨s + j, hjlt, by omega, hpx⟩
  · rintro ⟨i, hi, hsi, hpi⟩
    have hlt : i - s < (xs.drop s).length := by simp; omega
    have hget : (xs.drop s)[i - s]'hlt = xs[i]'hi := by
      rw [List.getElem_drop]; congr 1; omega
    exact ⟨xs[i], hget ▸ List.getElem_mem hlt, hpi⟩

private theorem parseArrCube_sat_iff {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .arr = true)
    (hno : findPosConst cube = none) (xs : List Value) :
    cube.all (Lit.eval · (.arr xs)) = true ↔ (parseArrCube cube).Sat xs := by
  induction cube with
  | nil => simp [parseArrCube, ArrCube.Sat]
  | cons l rest ih =>
    have htagR : ∀ l' ∈ rest, l'.matchesTag .arr = true := fun l' hm => htag l' (List.mem_cons_of_mem _ hm)
    have hml := htag l List.mem_cons_self
    cases l with
    | posConst c => exact absurd List.mem_cons_self (findPosConst_eq_none_no_posConst hno c)
    | arrMinLen k =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, decide_eq_true_eq, parseArrCube, ArrCube.Sat, Nat.max_le]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩,
             fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    | arrMaxLen k =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, decide_eq_true_eq, parseArrCube, ArrCube.Sat]
      cases (parseArrCube rest).hi with
      | none => exact ⟨fun ⟨h1, h2, _, h4, h5, h6⟩ => ⟨h2, h1, h4, h5, h6⟩,
                       fun ⟨h2, h1, h4, h5, h6⟩ => ⟨h1, h2, trivial, h4, h5, h6⟩⟩
      | some h =>
        simp only [Nat.le_min]
        exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, ⟨h1, h3⟩, h4, h5, h6⟩,
               fun ⟨h2, ⟨h1, h3⟩, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    | arrElem idx f =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, parseArrCube, ArrCube.Sat, List.mem_cons, forall_eq_or_imp]
      have heq : (match xs[idx]? with | none => true | some x => f.eval x) = true ↔
          (match xs[idx]? with | none => True | some x => f.eval x = true) := by
        cases xs[idx]? <;> simp
      rw [heq]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h3, ⟨h1, h4⟩, h5, h6⟩,
             fun ⟨h2, h3, ⟨h1, h4⟩, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    | arrTail s f =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, drop_all_iff, parseArrCube, ArrCube.Sat, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h3, h4, ⟨h1, h5⟩, h6⟩,
             fun ⟨h2, h3, h4, ⟨h1, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    | arrExistsTail s f =>
      simp only [findPosConst] at hno
      rw [List.all_cons, Bool.and_eq_true, ih htagR hno]
      simp only [Lit.eval, drop_any_iff, parseArrCube, ArrCube.Sat, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h2, h3, h4, h5, ⟨h1, h6⟩⟩,
             fun ⟨h2, h3, h4, h5, ⟨h1, h6⟩⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    | _ => cases hml

/-- Threshold `N` above which all array positions have identical universal constraints and satisfy
every existential start index `s ≤ N`. -/
def arrPrefixBound (ac : ArrCube) : Nat :=
  let n1 := ac.elems.foldl (fun m p => max m (p.1 + 1)) 0
  let n2 := ac.tails.foldl (fun m p => max m p.1) 0
  let n3 := ac.exTails.foldl (fun m p => max m p.1) 0
  max n1 (max n2 n3)

private theorem arrPrefixBound_elems {ac : ArrCube} {p : Nat × Form} (h : p ∈ ac.elems) :
    p.1 < arrPrefixBound ac := by
  have h1 := (foldl_max_le (fun q : Nat × Form => q.1 + 1) ac.elems 0).2 p h
  dsimp only [arrPrefixBound]; omega

private theorem arrPrefixBound_tails {ac : ArrCube} {p : Nat × Form} (h : p ∈ ac.tails) :
    p.1 ≤ arrPrefixBound ac := by
  have h2 := (foldl_max_le (fun q : Nat × Form => q.1) ac.tails 0).2 p h
  dsimp only [arrPrefixBound]; omega

private theorem arrPrefixBound_exTails {ac : ArrCube} {p : Nat × Form} (h : p ∈ ac.exTails) :
    p.1 ≤ arrPrefixBound ac := by
  have h3 := (foldl_max_le (fun q : Nat × Form => q.1) ac.exTails 0).2 p h
  dsimp only [arrPrefixBound]; omega

/-- Enumerate all valid slot assignments `assign : List Nat` mapping each `(s, g) ∈ exTails`
to an index `idx` with `s ≤ idx < slotCount`. -/
def allArrAssigns (slotCount : Nat) : List (Nat × Form) → List (List Nat)
  | [] => [[]]
  | (s, _) :: rest =>
      if slotCount ≤ s then []
      else
        let idxs := (List.range (slotCount - s)).map (fun k => s + k)
        let sub := allArrAssigns slotCount rest
        idxs.flatMap fun i => sub.map fun a => i :: a

private theorem allArrAssigns_spec (slotCount : Nat) (exs : List (Nat × Form)) (assign : List Nat) :
    assign ∈ allArrAssigns slotCount exs ↔
      assign.length = exs.length ∧
      ∀ j (h1 : j < assign.length) (h2 : j < exs.length), exs[j].1 ≤ assign[j] ∧ assign[j] < slotCount := by
  induction exs generalizing assign with
  | nil =>
    simp only [allArrAssigns, List.mem_cons, List.not_mem_nil, or_false, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons p rest ih =>
    rcases p with ⟨s, g⟩
    simp only [allArrAssigns]
    by_cases hle : slotCount ≤ s
    · simp only [hle, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro hlen hall
      have h0 := hall 0 (by simp [hlen]) (by simp)
      simp at h0; omega
    · simp only [hle, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, ⟨k, hk, rfl⟩, a, ha, rfl⟩
        have ⟨hlen, hall⟩ := (ih a).mp ha
        refine ⟨by simp [hlen], fun j h1 h2 => ?_⟩
        cases j with
        | zero => simp; omega
        | succ j' => exact hall j' (by simp at h1; exact h1) (by simp at h2; exact h2)
      · rintro ⟨hlen, hall⟩
        cases assign with
        | nil => simp at hlen
        | cons i a =>
          have h0 := hall 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          refine ⟨i, ⟨i - s, by omega, by omega⟩, a, ?_, rfl⟩
          exact (ih a).mpr ⟨by simp at hlen; exact hlen,
            fun j h1 h2 => hall (j + 1) (by simp [h1]) (by simp [h2])⟩

/-- Extract existential formulas assigned to slot `i` by assignment `assign`. -/
def arrAssignedForms : List (Nat × Form) → List Nat → Nat → List Form
  | (_, g) :: exs, idx :: rest, i =>
      if idx == i then g :: arrAssignedForms exs rest i else arrAssignedForms exs rest i
  | _, _, _ => []

private theorem arrAssignedForms_mem {exs : List (Nat × Form)} {assign : List Nat} {i : Nat} {g : Form}
    (h : g ∈ arrAssignedForms exs assign i) : ∃ p ∈ exs, p.2 = g := by
  induction exs generalizing assign with
  | nil => cases assign <;> simp [arrAssignedForms] at h
  | cons p rest ih =>
    rcases p with ⟨s, f⟩
    cases assign with
    | nil => simp [arrAssignedForms] at h
    | cons idx tl =>
      simp only [arrAssignedForms] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | hr
        · exact ⟨(s, g), List.mem_cons_self, rfl⟩
        · rcases ih hr with ⟨q, hq, rfl⟩; exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · rcases ih h with ⟨q, hq, rfl⟩; exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

private theorem arrAssignedForms_getElem_mem (exs : List (Nat × Form)) (assign : List Nat)
    (j : Nat) (h1 : j < assign.length) (h2 : j < exs.length) :
    exs[j].2 ∈ arrAssignedForms exs assign assign[j] := by
  induction exs generalizing assign j with
  | nil => simp at h2
  | cons p rest ih =>
    rcases p with ⟨s, f⟩
    cases assign with
    | nil => simp at h1
    | cons idx tl =>
      cases j with
      | zero => simp [arrAssignedForms]
      | succ j' =>
        simp only [List.getElem_cons_succ, arrAssignedForms]
        split
        · exact List.mem_cons_of_mem _ (ih tl j' (by simp at h1; exact h1) (by simp at h2; exact h2))
        · exact ih tl j' (by simp at h1; exact h1) (by simp at h2; exact h2)

/-- Full list of formulas required at array slot `i` under assignment `assign`. -/
def arrSlotForms (ac : ArrCube) (assign : List Nat) (i : Nat) : List Form :=
  (ac.elems.filterMap fun p => if p.1 == i then some p.2 else none) ++
  (ac.tails.filterMap fun p => if p.1 ≤ i then some p.2 else none) ++
  arrAssignedForms ac.exTails assign i

/-- Try to build a witness array of length `slotCount + padCount` (where `padCount = 0` unless
`slotCount = N + m < ac.lo`) for a given existential assignment `assign`. -/
def tryArrAssign (rec : Form → Option Value) (ac : ArrCube)
    (slotCount padCount : Nat) (assign : List Nat) : Option (List Value) :=
  match mapMOption (fun i => solveConj rec (arrSlotForms ac assign i)) (List.range slotCount) with
  | none => none
  | some prefixVals =>
      if padCount == 0 then some prefixVals
      else
        match solveConj rec (ac.tails.map Prod.snd) with
        | none => none
        | some wPad => some (prefixVals ++ List.replicate padCount wPad)

/-- Try to build a witness array of length `slotCount + padCount` for any valid existential assignment. -/
def solveArrTryLen (rec : Form → Option Value) (ac : ArrCube) (slotCount padCount : Nat) : Option Value :=
  ((allArrAssigns slotCount ac.exTails).findSome? (tryArrAssign rec ac slotCount padCount)).map Value.arr

/-- Try all small array lengths `ac.lo ≤ L ≤ min ac.hi (N + m)`. -/
def solveArrSmall (rec : Form → Option Value) (ac : ArrCube) : Option Value :=
  let smallMax := arrPrefixBound ac + ac.exTails.length
  let upper := match ac.hi with | none => smallMax | some h => min h smallMax
  if upper < ac.lo then none
  else (List.range (upper + 1 - ac.lo)).findSome? fun k => solveArrTryLen rec ac (ac.lo + k) 0

/-- Exact array cube solver parameterized by a recursive solver `rec` for strictly shallower formulas. -/
def solveArrCube (rec : Form → Option Value) (cube : List Lit) : Option Value :=
  let ac := parseArrCube cube
  let smallMax := arrPrefixBound ac + ac.exTails.length
  match solveArrSmall rec ac with
  | some v => some v
  | none =>
      if smallMax < ac.lo then
        match ac.hi with
        | some h => if h < ac.lo then none else solveArrTryLen rec ac smallMax (ac.lo - smallMax)
        | none => solveArrTryLen rec ac smallMax (ac.lo - smallMax)
      else none

private theorem arrSlotForms_depth {ac : ArrCube} {d : Nat}
    (he : ∀ p ∈ ac.elems, p.2.depth + 1 ≤ d)
    (ht : ∀ p ∈ ac.tails, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ ac.exTails, p.2.depth + 1 ≤ d)
    (assign : List Nat) (i : Nat) :
    ∀ g ∈ arrSlotForms ac assign i, g.depth + 1 ≤ d := by
  intro g hg
  simp only [arrSlotForms, List.mem_append] at hg
  rcases hg with (hg1 | hg2) | hg3
  · rcases List.mem_filterMap.mp hg1 with ⟨p, hp, hsome⟩
    split at hsome
    · injection hsome with hpeq; subst hpeq; exact he p hp
    · cases hsome
  · rcases List.mem_filterMap.mp hg2 with ⟨p, hp, hsome⟩
    split at hsome
    · injection hsome with hpeq; subst hpeq; exact ht p hp
    · cases hsome
  · rcases arrAssignedForms_mem hg3 with ⟨p, hp, rfl⟩
    exact hx p hp

private theorem tryArrAssign_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth + 1 ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {ac : ArrCube}
    (he : ∀ p ∈ ac.elems, p.2.depth + 1 ≤ d)
    (ht : ∀ p ∈ ac.tails, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ ac.exTails, p.2.depth + 1 ≤ d)
    {slotCount padCount : Nat} {assign : List Nat} {xs : List Value}
    (hPad : padCount = 0 ∨ arrPrefixBound ac ≤ slotCount)
    (hLo : ac.lo ≤ slotCount + padCount)
    (hHi : match ac.hi with | none => True | some h => slotCount + padCount ≤ h)
    (hAssign : assign ∈ allArrAssigns slotCount ac.exTails)
    (htry : tryArrAssign rec ac slotCount padCount assign = some xs) :
    (Value.arr xs).WellFormed ∧ ac.Sat xs := by
  have hConjSound : ∀ (fs : List Form) (w : Value),
      (∀ g ∈ fs, g.depth + 1 ≤ d) → solveConj rec fs = some w →
      w.WellFormed ∧ fs.all (·.eval w) = true := by
    intro fs w hfs hsc
    cases d with
    | zero => exact solveConj_sound_zero hfs hsc
    | succ d' =>
      exact solveConj_sound (d := d') (fun f w hfd hr => hSound f w (by omega) hr)
        (fun g hg => by have := hfs g hg; omega) hsc
  have hAssignSpec := (allArrAssigns_spec slotCount ac.exTails assign).mp hAssign
  unfold tryArrAssign at htry
  cases hm : mapMOption (fun i => solveConj rec (arrSlotForms ac assign i)) (List.range slotCount) with
  | none => rw [hm] at htry; cases htry
  | some pvs =>
    rw [hm] at htry
    have hpvLen : pvs.length = slotCount := by rw [mapMOption_length hm, List.length_range]
    have hpvSpec : ∀ i (hi : i < slotCount),
        (pvs[i]'(hpvLen ▸ hi)).WellFormed ∧ (arrSlotForms ac assign i).all (·.eval (pvs[i]'(hpvLen ▸ hi))) = true := by
      intro i hi
      have hget := mapMOption_getElem hm i (by simpa using hi)
      simp only [List.getElem_range] at hget
      exact hConjSound _ _ (arrSlotForms_depth he ht hx assign i) hget
    -- Helper: prove satisfaction for `xs = pvs ++ List.replicate padCount wPad` (works for `padCount = 0` too!)
    have hfinish : ∀ (wPad : Value)
        (hwPad : padCount = 0 ∨ (wPad.WellFormed ∧ (ac.tails.map Prod.snd).all (·.eval wPad) = true)),
        xs = pvs ++ List.replicate padCount wPad →
        (Value.arr xs).WellFormed ∧ ac.Sat xs := by
      intro wPad hwPad hxsEq
      subst hxsEq
      have hlen : (pvs ++ List.replicate padCount wPad).length = slotCount + padCount := by
        simp [hpvLen]
      refine ⟨?_, by omega, by simpa [hlen] using hHi, ?_, ?_, ?_⟩
      · rw [Value.wellFormed_arr_iff]
        intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · rcases List.getElem_of_mem hv1 with ⟨i, hi, rfl⟩
          exact (hpvSpec i (by omega)).1
        · rcases hwPad with rfl | ⟨hwfP, _⟩
          · simp at hv2
          · rw [List.eq_of_mem_replicate hv2]; exact hwfP
      · intro p hp
        rcases p with ⟨idx, f⟩
        cases hg : (pvs ++ List.replicate padCount wPad)[idx]? with
        | none => trivial
        | some v =>
          have ⟨hidxLt, hgetEq⟩ := List.getElem?_eq_some_iff.mp hg
          have hidxBound : idx < arrPrefixBound ac := arrPrefixBound_elems hp
          have hidxSlot : idx < slotCount := by
            rcases hPad with h0 | hle
            · omega
            · omega
          have hvEq : v = pvs[idx]'(by omega) := by
            rw [← hgetEq, List.getElem_append_left (by omega)]
          rw [hvEq]
          have hall := List.all_eq_true.mp (hpvSpec idx hidxSlot).2
          apply hall f
          simp only [arrSlotForms, List.mem_append]
          left; left
          exact List.mem_filterMap.mpr ⟨(idx, f), hp, by simp⟩
      · intro p hp i hi hpi
        rcases p with ⟨s, f⟩
        by_cases his : i < slotCount
        · rw [List.getElem_append_left (by omega)]
          have hall := List.all_eq_true.mp (hpvSpec i his).2
          apply hall f
          simp only [arrSlotForms, List.mem_append]
          left; right
          exact List.mem_filterMap.mpr ⟨(s, f), hp, by simp [hpi]⟩
        · have hpadPos : padCount ≠ 0 := by omega
          rcases hwPad with h0 | ⟨_, hallP⟩
          · exact absurd h0 hpadPos
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]
            exact List.all_eq_true.mp hallP f (List.mem_map.mpr ⟨(s, f), hp, rfl⟩)
      · intro p hp
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        have hj1 : j < assign.length := by rw [hAssignSpec.1]; exact hj
        have ⟨hge, hlt⟩ := hAssignSpec.2 j hj1 hj
        refine ⟨assign[j], by omega, hge, ?_⟩
        rw [List.getElem_append_left (by omega)]
        have hall := List.all_eq_true.mp (hpvSpec assign[j] hlt).2
        apply hall ac.exTails[j].2
        simp only [arrSlotForms, List.mem_append]
        right
        exact arrAssignedForms_getElem_mem ac.exTails assign j hj1 hj
    cases hp0 : padCount == 0 with
    | true =>
      have hpz : padCount = 0 := beq_iff_eq.mp hp0
      simp only [hp0, ↓reduceIte, Option.some.injEq] at htry
      exact hfinish .null (Or.inl hpz) (by rw [hpz, List.replicate_zero, List.append_nil]; exact htry.symm)
    | false =>
      simp only [hp0, Bool.false_eq_true, ↓reduceIte] at htry
      cases hw : solveConj rec (ac.tails.map Prod.snd) with
      | none => rw [hw] at htry; cases htry
      | some wPad =>
        rw [hw] at htry; simp only [Option.some.injEq] at htry
        have htDepth : ∀ g ∈ ac.tails.map Prod.snd, g.depth + 1 ≤ d := by
          intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact ht p hp
        exact hfinish wPad (Or.inr (hConjSound _ _ htDepth hw)) htry.symm

theorem solveArrCube_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth + 1 ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .arr = true)
    (hno : findPosConst cube = none)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {w : Value} (h : solveArrCube rec cube = some w) :
    w.WellFormed ∧ valueTag w = .arr ∧ cube.all (Lit.eval · w) = true := by
  have ⟨he, ht, hx⟩ := parseArrCube_depths hd
  let ac := parseArrCube cube
  let smallMax := arrPrefixBound ac + ac.exTails.length
  have htryLenSound : ∀ (slotCount padCount : Nat) (v : Value),
      (padCount = 0 ∨ arrPrefixBound ac ≤ slotCount) →
      ac.lo ≤ slotCount + padCount →
      (match ac.hi with | none => True | some h => slotCount + padCount ≤ h) →
      solveArrTryLen rec ac slotCount padCount = some v →
      v.WellFormed ∧ valueTag v = .arr ∧ cube.all (Lit.eval · v) = true := by
    intro slotCount padCount v hPad hLo hHi hres
    unfold solveArrTryLen at hres
    cases hf : (allArrAssigns slotCount ac.exTails).findSome? (tryArrAssign rec ac slotCount padCount) with
    | none => rw [hf] at hres; cases hres
    | some xs =>
      rw [hf] at hres; simp only [Option.map_some, Option.some.injEq] at hres; subst hres
      rcases List.exists_of_findSome?_eq_some hf with ⟨assign, hA, htry⟩
      have ⟨hwf, hsat⟩ := tryArrAssign_sound hSound he ht hx hPad hLo hHi hA htry
      exact ⟨hwf, rfl, (parseArrCube_sat_iff htag hno xs).mpr hsat⟩
  unfold solveArrCube at h
  dsimp only at h
  change (match solveArrSmall rec ac with
    | some v => some v
    | none =>
      if smallMax < ac.lo then
        match ac.hi with
        | some h => if h < ac.lo then none else solveArrTryLen rec ac smallMax (ac.lo - smallMax)
        | none => solveArrTryLen rec ac smallMax (ac.lo - smallMax)
      else none) = some w at h
  cases hsm : solveArrSmall rec ac with
  | some v =>
    rw [hsm] at h; simp only [Option.some.injEq] at h; subst h
    unfold solveArrSmall at hsm; dsimp only at hsm
    let upper := match ac.hi with | none => smallMax | some h => min h smallMax
    change (if upper < ac.lo then none
      else (List.range (upper + 1 - ac.lo)).findSome? fun k => solveArrTryLen rec ac (ac.lo + k) 0) = some v at hsm
    by_cases hlt : upper < ac.lo
    · simp [hlt] at hsm
    · simp only [hlt, ↓reduceIte] at hsm
      rcases List.exists_of_findSome?_eq_some hsm with ⟨k, hk, hres⟩
      have hklt : k < upper + 1 - ac.lo := List.mem_range.mp hk
      have hHi : match ac.hi with | none => True | some h => ac.lo + k + 0 ≤ h := by
        cases hH : ac.hi with
        | none => trivial
        | some hv =>
          have hup : upper = min hv smallMax := by simp [upper, hH]
          omega
      exact htryLenSound (ac.lo + k) 0 v (Or.inl rfl) (by omega) hHi hres
  | none =>
    rw [hsm] at h; dsimp only at h
    by_cases hlt : smallMax < ac.lo
    · simp only [hlt, ↓reduceIte] at h
      cases hH : ac.hi with
      | none =>
        rw [hH] at h; dsimp only at h
        exact htryLenSound smallMax (ac.lo - smallMax) w (Or.inr (by omega)) (by omega) (by rw [hH]; trivial) h
      | some hv =>
        rw [hH] at h; dsimp only at h
        by_cases hhv : hv < ac.lo
        · simp [hhv] at h
        · simp only [hhv, ↓reduceIte] at h
          exact htryLenSound smallMax (ac.lo - smallMax) w (Or.inr (by omega)) (by omega) (by rw [hH]; omega) h
    · simp [hlt] at h

private theorem tryArrAssign_complete {rec : Form → Option Value} {d : Nat}
    (hComp : ∀ f v, f.depth + 1 ≤ d → v.WellFormed → f.eval v = true → (rec f).isSome = true)
    {ac : ArrCube}
    (he : ∀ p ∈ ac.elems, p.2.depth + 1 ≤ d)
    (ht : ∀ p ∈ ac.tails, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ ac.exTails, p.2.depth + 1 ≤ d)
    {slotCount padCount : Nat} {assign : List Nat} {ys : List Value}
    (hLen : ys.length = slotCount)
    (hWF : ∀ i (hi : i < slotCount), (ys[i]'(hLen ▸ hi)).WellFormed)
    (hSlotSat : ∀ i (hi : i < slotCount), (arrSlotForms ac assign i).all (·.eval (ys[i]'(hLen ▸ hi))) = true)
    (hPad : padCount = 0 ∨ ∃ vPad, vPad.WellFormed ∧ (ac.tails.map Prod.snd).all (·.eval vPad) = true) :
    (tryArrAssign rec ac slotCount padCount assign).isSome = true := by
  have hConjComp : ∀ (fs : List Form) (v : Value),
      (∀ g ∈ fs, g.depth + 1 ≤ d) → v.WellFormed → fs.all (·.eval v) = true →
      (solveConj rec fs).isSome = true := by
    intro fs v hfs hwf hsat
    cases d with
    | zero => exact solveConj_complete_zero hfs
    | succ d' =>
      exact solveConj_complete (d := d') (fun f w hfd hw hev => hComp f w (by omega) hw hev)
        (fun g hg => by have := hfs g hg; omega) hwf hsat
  have hMap : (mapMOption (fun i => solveConj rec (arrSlotForms ac assign i)) (List.range slotCount)).isSome = true := by
    apply mapMOption_complete
    intro i hi
    have hilt : i < slotCount := List.mem_range.mp hi
    exact hConjComp _ (ys[i]'(hLen ▸ hilt)) (arrSlotForms_depth he ht hx assign i) (hWF i hilt) (hSlotSat i hilt)
  unfold tryArrAssign
  cases hm : mapMOption (fun i => solveConj rec (arrSlotForms ac assign i)) (List.range slotCount) with
  | none => rw [hm] at hMap; cases hMap
  | some pvs =>
    cases hp0 : padCount == 0 with
    | true => rfl
    | false =>
      have hpne : padCount ≠ 0 := by intro h0; rw [h0] at hp0; cases hp0
      rcases hPad with h0 | ⟨vPad, hwfP, hsatP⟩
      · exact absurd h0 hpne
      · have htDepth : ∀ g ∈ ac.tails.map Prod.snd, g.depth + 1 ≤ d := by
          intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact ht p hp
        have hP := hConjComp _ vPad htDepth hwfP hsatP
        cases hw : solveConj rec (ac.tails.map Prod.snd) with
        | none => rw [hw] at hP; cases hP
        | some _ => rfl

/-- Deduplicate a list of natural numbers preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: rest => if rest.contains x then dedupNat rest else x :: dedupNat rest

private theorem dedupNat_mem (xs : List Nat) (x : Nat) : x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons a rest ih =>
    simp only [dedupNat]
    split
    · rename_i hc
      rw [ih, List.mem_cons]
      have ha : a ∈ rest := List.contains_iff_mem.mp hc
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hEq => hEq ▸ ha) id⟩
    · simp only [List.mem_cons, ih]

private theorem dedupNat_length_le (xs : List Nat) : (dedupNat xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupNat]
  | cons a rest ih =>
    simp only [dedupNat]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

private theorem pick_arr_assign (exs : List (Nat × Form)) (xs0 : List Value)
    (hex0 : ∀ p ∈ exs, ∃ i, ∃ (hi : i < xs0.length), p.1 ≤ i ∧ p.2.eval xs0[i] = true) :
    ∃ rawAssign : List Nat,
      rawAssign.length = exs.length ∧
      ∀ j (h1 : j < rawAssign.length) (h2 : j < exs.length),
        ∃ (hlt : rawAssign[j] < xs0.length),
          exs[j].1 ≤ rawAssign[j] ∧ exs[j].2.eval (xs0[rawAssign[j]]'hlt) = true := by
  induction exs with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
    rcases hex0 p List.mem_cons_self with ⟨idx, hilt, hge, hev⟩
    rcases ih (fun q hq => hex0 q (List.mem_cons_of_mem _ hq)) with ⟨a, halen, haspec⟩
    refine ⟨idx :: a, by simp [halen], fun j h1 h2 => ?_⟩
    cases j with
    | zero => exact ⟨hilt, hge, hev⟩
    | succ j' => exact haspec j' (by simp at h1; exact h1) (by simp at h2; exact h2)

theorem solveArrCube_complete {rec : Form → Option Value} {d : Nat}
    (hComp : ∀ f v, f.depth + 1 ≤ d → v.WellFormed → f.eval v = true → (rec f).isSome = true)
    {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .arr = true)
    (hno : findPosConst cube = none)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {xs0 : List Value} (hwf0 : (Value.arr xs0).WellFormed)
    (hsat : cube.all (Lit.eval · (.arr xs0)) = true) :
    (solveArrCube rec cube).isSome = true := by
  have ⟨he, ht, hx⟩ := parseArrCube_depths hd
  let ac := parseArrCube cube
  let N := arrPrefixBound ac
  let smallMax := N + ac.exTails.length
  have hac0 : ac.Sat xs0 := (parseArrCube_sat_iff htag hno xs0).mp hsat
  rcases hac0 with ⟨hlo0, hhi0, helems0, htails0, hex0⟩
  have hwfElem : ∀ i (hi : i < xs0.length), xs0[i].WellFormed := fun i hi =>
    Value.wellFormed_arr_iff.mp hwf0 xs0[i] (List.getElem_mem hi)
  rcases pick_arr_assign ac.exTails xs0 hex0 with ⟨rawAssign, hRawLen, hRawSpec⟩
  have hTryLenOk : ∀ (slotCount padCount : Nat) (assign : List Nat) (ys : List Value)
      (hAmem : assign ∈ allArrAssigns slotCount ac.exTails)
      (hYlen : ys.length = slotCount),
      (∀ i (hi : i < slotCount), (ys[i]'(hYlen ▸ hi)).WellFormed) →
      (∀ i (hi : i < slotCount), (arrSlotForms ac assign i).all (·.eval (ys[i]'(hYlen ▸ hi))) = true) →
      (padCount = 0 ∨ ∃ vPad, vPad.WellFormed ∧ (ac.tails.map Prod.snd).all (·.eval vPad) = true) →
      (solveArrTryLen rec ac slotCount padCount).isSome = true := by
    intro slotCount padCount assign ys hAmem hYlen hYwf hYsat hPad
    unfold solveArrTryLen
    have htry := tryArrAssign_complete hComp he ht hx hYlen hYwf hYsat hPad
    cases htr : tryArrAssign rec ac slotCount padCount assign with
    | none => rw [htr] at htry; cases htry
    | some zs =>
      cases hfs : (allArrAssigns slotCount ac.exTails).findSome? (tryArrAssign rec ac slotCount padCount) with
      | some _ => rfl
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hfs assign hAmem
        rw [htr] at hnone; cases hnone
  have hSlotFromSrc : ∀ (slotCount : Nat) (src : Nat → Nat) (assign : List Nat),
      (∀ i, i < slotCount → src i < xs0.length) →
      (∀ i, i < slotCount → i < N → src i = i) →
      (∀ i, i < slotCount → N ≤ i → N ≤ src i) →
      assign.length = ac.exTails.length →
      (∀ j (h1 : j < assign.length) (h2 : j < ac.exTails.length),
        assign[j] < slotCount ∧ src assign[j] = rawAssign[j]'(by omega)) →
      let ys := (List.range slotCount).map fun i =>
        if h : src i < xs0.length then xs0[src i] else .null
      ∃ (hYlen : ys.length = slotCount),
        (∀ i (hi : i < slotCount), (ys[i]'(hYlen ▸ hi)).WellFormed) ∧
        (∀ i (hi : i < slotCount), (arrSlotForms ac assign i).all (·.eval (ys[i]'(hYlen ▸ hi))) = true) := by
    intro slotCount src assign hSrcLt hSrcPre hSrcPost hAlen hAsrc
    let ys := (List.range slotCount).map fun i =>
      if h : src i < xs0.length then xs0[src i] else .null
    have hYlen : ys.length = slotCount := by simp [ys]
    have hYget : ∀ i (hi : i < slotCount), ys[i]'(hYlen ▸ hi) = xs0[src i]'(hSrcLt i hi) := by
      intro i hi
      simp only [ys, List.getElem_map, List.getElem_range, hSrcLt i hi, ↓reduceDIte]
    refine ⟨hYlen, fun i hi => by rw [hYget i hi]; exact hwfElem _ _, fun i hi => ?_⟩
    rw [hYget i hi, List.all_eq_true]
    intro g hg
    simp only [arrSlotForms, List.mem_append] at hg
    rcases hg with (hg1 | hg2) | hg3
    · rcases List.mem_filterMap.mp hg1 with ⟨⟨idx, f⟩, hp, hsome⟩
      split at hsome
      · rename_i hbeq
        have hEq : idx = i := beq_iff_eq.mp hbeq
        subst hEq; injection hsome with hfeq; subst hfeq
        have hiN : idx < N := arrPrefixBound_elems hp
        have hsi := hSrcPre idx hi hiN
        have hev := helems0 (idx, f) hp
        have hlt : idx < xs0.length := by rw [← hsi]; exact hSrcLt idx hi
        rw [List.getElem?_eq_getElem hlt] at hev
        simpa [hsi] using hev
      · cases hsome
    · rcases List.mem_filterMap.mp hg2 with ⟨⟨s, f⟩, hp, hsome⟩
      split at hsome
      · rename_i hsle
        injection hsome with hfeq; subst hfeq
        have hsN : s ≤ N := arrPrefixBound_tails hp
        have hleSrc : s ≤ src i := by
          by_cases hiN : i < N
          · rw [hSrcPre i hi hiN]; exact hsle
          · have := hSrcPost i hi (by omega); omega
        exact htails0 (s, f) hp (src i) (hSrcLt i hi) hleSrc
      · cases hsome
    · have hexJ : ∃ j, ∃ (h1 : j < assign.length) (h2 : j < ac.exTails.length),
          assign[j] = i ∧ ac.exTails[j].2 = g := by
        clear hAsrc
        revert assign hAlen hg3
        induction ac.exTails with
        | nil => intro assign _ hg3; cases assign <;> simp [arrAssignedForms] at hg3
        | cons p rest ih =>
          intro assign hAlen hg3
          rcases p with ⟨s, f⟩
          cases assign with
          | nil => simp at hAlen
          | cons idx tl =>
            simp only [arrAssignedForms] at hg3
            split at hg3
            · rename_i hbeq
              rcases List.mem_cons.mp hg3 with rfl | hr
              · exact ⟨0, by simp, by simp, beq_iff_eq.mp hbeq, rfl⟩
              · rcases ih tl (by simp at hAlen; exact hAlen) hr with ⟨j', h1', h2', ha', hg'⟩
                exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
            · rcases ih tl (by simp at hAlen; exact hAlen) hg3 with ⟨j', h1', h2', ha', hg'⟩
              exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
      rcases hexJ with ⟨j, h1, h2, hAj, hGj⟩
      have ⟨_, hsrcEq⟩ := hAsrc j h1 h2
      rcases hRawSpec j (by omega) h2 with ⟨hltRaw, _, hraw⟩
      rw [← hGj]
      have hidxEq : src i = rawAssign[j]'(by omega) := by rw [← hAj]; exact hsrcEq
      simpa [hidxEq] using hraw
  unfold solveArrCube
  dsimp only
  change (match solveArrSmall rec ac with
    | some v => some v
    | none =>
      if smallMax < ac.lo then
        match ac.hi with
        | some h => if h < ac.lo then none else solveArrTryLen rec ac smallMax (ac.lo - smallMax)
        | none => solveArrTryLen rec ac smallMax (ac.lo - smallMax)
      else none).isSome = true
  cases hsm : solveArrSmall rec ac with
  | some _ => rfl
  | none =>
    by_cases hSmallLo : ac.lo ≤ smallMax
    · exfalso
      have hSmallSat : ∃ L1, ac.lo ≤ L1 ∧ L1 ≤ smallMax ∧
          (match ac.hi with | none => True | some h => L1 ≤ h) ∧
          (solveArrTryLen rec ac L1 0).isSome = true := by
        by_cases hLenSmall : xs0.length ≤ smallMax
        · refine ⟨xs0.length, hlo0, hLenSmall, hhi0, ?_⟩
          have hAmem : rawAssign ∈ allArrAssigns xs0.length ac.exTails :=
            (allArrAssigns_spec xs0.length ac.exTails rawAssign).mpr
              ⟨hRawLen, fun j h1 h2 => by rcases hRawSpec j h1 h2 with ⟨hlt, hge, _⟩; exact ⟨hge, hlt⟩⟩
          rcases hSlotFromSrc xs0.length id rawAssign
            (fun i hi => hi) (fun _ _ _ => rfl) (fun _ _ h => h) hRawLen
            (fun j h1 h2 => by rcases hRawSpec j h1 h2 with ⟨hlt, _, _⟩; exact ⟨hlt, rfl⟩) with
            ⟨hYlen, hYwf, hYsat⟩
          exact hTryLenOk xs0.length 0 rawAssign _ hAmem hYlen hYwf hYsat (Or.inl rfl)
        · let extra := dedupNat (rawAssign.filter (fun idx => decide (N ≤ idx)))
          have hexLen : extra.length ≤ ac.exTails.length :=
            Nat.le_trans (dedupNat_length_le _) (Nat.le_trans (List.length_filter_le _ _) (by omega))
          let L1 := max ac.lo (N + extra.length)
          have hL1Le : L1 ≤ smallMax := by omega
          have hL1Lt0 : L1 < xs0.length := by omega
          have hHi1 : match ac.hi with | none => True | some h => L1 ≤ h := by
            cases hH : ac.hi with | none => trivial | some hv => rw [hH] at hhi0; omega
          let src : Nat → Nat := fun i =>
            if i < N then i
            else if h : i - N < extra.length then extra[i - N]
            else N
          let findPos (x : Nat) : Nat := extra.idxOf x
          let assign := rawAssign.map fun idx => if idx < N then idx else N + findPos idx
          have hexProps : ∀ q ∈ extra, N ≤ q ∧ q < xs0.length := by
            intro q hq
            have hf := (dedupNat_mem _ q).mp hq
            have ⟨hm, hge⟩ := List.mem_filter.mp hf
            rcases List.getElem_of_mem hm with ⟨j, hj, rfl⟩
            rcases hRawSpec j hj (by omega) with ⟨hlt, _, _⟩
            exact ⟨of_decide_eq_true hge, hlt⟩
          have hAmem : assign ∈ allArrAssigns L1 ac.exTails := by
            rw [allArrAssigns_spec]
            refine ⟨by simp [assign, hRawLen], fun j h1 h2 => ?_⟩
            have hjr : j < rawAssign.length := by simp [assign] at h1; exact h1
            simp only [assign, List.getElem_map]
            rcases hRawSpec j hjr h2 with ⟨_, hge, _⟩
            have hsN : ac.exTails[j].1 ≤ N := arrPrefixBound_exTails (List.getElem_mem h2)
            split
            · rename_i hltN; exact ⟨hge, by omega⟩
            · rename_i hgeN
              have hmemEx : rawAssign[j] ∈ extra :=
                (dedupNat_mem _ _).mpr (List.mem_filter.mpr ⟨List.getElem_mem hjr, decide_eq_true (by omega)⟩)
              have hidxLt : findPos rawAssign[j] < extra.length := List.idxOf_lt_length_of_mem hmemEx
              exact ⟨by omega, by omega⟩
          have hSrcLt : ∀ i, i < L1 → src i < xs0.length := by
            intro i _
            simp only [src]
            split
            · omega
            · split
              · rename_i hlt; exact (hexProps _ (List.getElem_mem hlt)).2
              · omega
          have hSrcPre : ∀ i, i < L1 → i < N → src i = i := fun i _ h => by simp [src, h]
          have hSrcPost : ∀ i, i < L1 → N ≤ i → N ≤ src i := by
            intro i _ hge
            simp only [src, show ¬(i < N) by omega, ↓reduceIte]
            split
            · rename_i hlt; exact (hexProps _ (List.getElem_mem hlt)).1
            · exact Nat.le_refl N
          have hAsrc : ∀ j (h1 : j < assign.length) (h2 : j < ac.exTails.length),
              assign[j] < L1 ∧ src assign[j] = rawAssign[j]'(by omega) := by
            intro j h1 h2
            have hjr : j < rawAssign.length := by simp [assign] at h1; exact h1
            simp only [assign, List.getElem_map]
            split
            · rename_i hltN; exact ⟨by omega, by simp [src, hltN]⟩
            · rename_i hgeN
              have hmemEx : rawAssign[j] ∈ extra :=
                (dedupNat_mem _ _).mpr (List.mem_filter.mpr ⟨List.getElem_mem hjr, decide_eq_true (by omega)⟩)
              have hidxLt : findPos rawAssign[j] < extra.length := List.idxOf_lt_length_of_mem hmemEx
              refine ⟨by omega, ?_⟩
              simp only [src, show ¬(N + findPos rawAssign[j] < N) by omega, ↓reduceIte,
                Nat.add_sub_cancel_left, hidxLt, ↓reduceDIte]
              exact List.getElem_idxOf hidxLt
          rcases hSlotFromSrc L1 src assign hSrcLt hSrcPre hSrcPost
            (by simp [assign, hRawLen]) hAsrc with ⟨hYlen, hYwf, hYsat⟩
          exact ⟨L1, Nat.le_max_left _ _, hL1Le, hHi1, hTryLenOk L1 0 assign _ hAmem hYlen hYwf hYsat (Or.inl rfl)⟩
      rcases hSmallSat with ⟨L1, hlo1, hle1, hhi1, hok⟩
      unfold solveArrSmall at hsm; dsimp only at hsm
      let upper := match ac.hi with | none => smallMax | some h => min h smallMax
      change (if upper < ac.lo then none
        else (List.range (upper + 1 - ac.lo)).findSome? fun k => solveArrTryLen rec ac (ac.lo + k) 0) = none at hsm
      have hUpperGe : ac.lo ≤ upper := by
        cases hH : ac.hi with
        | none => simp only [upper, hH]; exact hSmallLo
        | some hv => simp only [upper, hH]; rw [hH] at hhi1; omega
      have hNotLt : ¬(upper < ac.lo) := by omega
      simp only [hNotLt, ↓reduceIte] at hsm
      have hInRange : L1 - ac.lo ∈ List.range (upper + 1 - ac.lo) := by
        rw [List.mem_range]
        cases hH : ac.hi with
        | none => simp only [upper, hH]; omega
        | some hv => simp only [upper, hH]; rw [hH] at hhi1; omega
      have hnone := List.findSome?_eq_none_iff.mp hsm (L1 - ac.lo) hInRange
      have hAdd : ac.lo + (L1 - ac.lo) = L1 := by omega
      rw [hAdd] at hnone
      rw [hnone] at hok; cases hok
    · have hGt : smallMax < ac.lo := by omega
      simp only [hGt, ↓reduceIte]
      have hLoLe : ∀ hv, ac.hi = some hv → ¬(hv < ac.lo) := fun hv hH => by rw [hH] at hhi0; omega
      let extra := dedupNat (rawAssign.filter (fun idx => decide (N ≤ idx)))
      have hexLen : extra.length ≤ ac.exTails.length :=
        Nat.le_trans (dedupNat_length_le _) (Nat.le_trans (List.length_filter_le _ _) (by omega))
      let src : Nat → Nat := fun i =>
        if i < N then i
        else if h : i - N < extra.length then extra[i - N]
        else N
      let findPos (x : Nat) : Nat := extra.idxOf x
      let assign := rawAssign.map fun idx => if idx < N then idx else N + findPos idx
      have hexProps : ∀ q ∈ extra, N ≤ q ∧ q < xs0.length := by
        intro q hq
        have hf := (dedupNat_mem _ q).mp hq
        have ⟨hm, hge⟩ := List.mem_filter.mp hf
        rcases List.getElem_of_mem hm with ⟨j, hj, rfl⟩
        rcases hRawSpec j hj (by omega) with ⟨hlt, _, _⟩
        exact ⟨of_decide_eq_true hge, hlt⟩
      have hAmem : assign ∈ allArrAssigns smallMax ac.exTails := by
        rw [allArrAssigns_spec]
        refine ⟨by simp [assign, hRawLen], fun j h1 h2 => ?_⟩
        have hjr : j < rawAssign.length := by simp [assign] at h1; exact h1
        simp only [assign, List.getElem_map]
        rcases hRawSpec j hjr h2 with ⟨_, hge, _⟩
        have hsN : ac.exTails[j].1 ≤ N := arrPrefixBound_exTails (List.getElem_mem h2)
        split
        · rename_i hltN; exact ⟨hge, by omega⟩
        · rename_i hgeN
          have hmemEx : rawAssign[j] ∈ extra :=
            (dedupNat_mem _ _).mpr (List.mem_filter.mpr ⟨List.getElem_mem hjr, decide_eq_true (by omega)⟩)
          have hidxLt : findPos rawAssign[j] < extra.length := List.idxOf_lt_length_of_mem hmemEx
          exact ⟨by omega, by omega⟩
      have hSrcLt : ∀ i, i < smallMax → src i < xs0.length := by
        intro i _
        simp only [src]
        split
        · omega
        · split
          · rename_i hlt; exact (hexProps _ (List.getElem_mem hlt)).2
          · omega
      have hSrcPre : ∀ i, i < smallMax → i < N → src i = i := fun i _ h => by simp [src, h]
      have hSrcPost : ∀ i, i < smallMax → N ≤ i → N ≤ src i := by
        intro i _ hge
        simp only [src, show ¬(i < N) by omega, ↓reduceIte]
        split
        · rename_i hlt; exact (hexProps _ (List.getElem_mem hlt)).1
        · exact Nat.le_refl N
      have hAsrc : ∀ j (h1 : j < assign.length) (h2 : j < ac.exTails.length),
          assign[j] < smallMax ∧ src assign[j] = rawAssign[j]'(by omega) := by
        intro j h1 h2
        have hjr : j < rawAssign.length := by simp [assign] at h1; exact h1
        simp only [assign, List.getElem_map]
        split
        · rename_i hltN; exact ⟨by omega, by simp [src, hltN]⟩
        · rename_i hgeN
          have hmemEx : rawAssign[j] ∈ extra :=
            (dedupNat_mem _ _).mpr (List.mem_filter.mpr ⟨List.getElem_mem hjr, decide_eq_true (by omega)⟩)
          have hidxLt : findPos rawAssign[j] < extra.length := List.idxOf_lt_length_of_mem hmemEx
          refine ⟨by omega, ?_⟩
          simp only [src, show ¬(N + findPos rawAssign[j] < N) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, hidxLt, ↓reduceDIte]
          exact List.getElem_idxOf hidxLt
      rcases hSlotFromSrc smallMax src assign hSrcLt hSrcPre hSrcPost
        (by simp [assign, hRawLen]) hAsrc with ⟨hYlen, hYwf, hYsat⟩
      have hPadWitness : ∃ vPad, vPad.WellFormed ∧ (ac.tails.map Prod.snd).all (·.eval vPad) = true := by
        refine ⟨xs0[N]'(by omega), hwfElem N (by omega), ?_⟩
        rw [List.all_eq_true]
        intro f hf
        rcases List.mem_map.mp hf with ⟨⟨s, f'⟩, hp, rfl⟩
        have hsN : s ≤ N := arrPrefixBound_tails hp
        exact htails0 (s, f') hp N (by omega) hsN
      have hOk := hTryLenOk smallMax (ac.lo - smallMax) assign _ hAmem hYlen hYwf hYsat (Or.inr hPadWitness)
      cases hH : ac.hi with
      | none => exact hOk
      | some hv => simp only [hLoLe hv hH, ↓reduceIte]; exact hOk

/-! #### Exact Object Cube Solver (`solveObjCube`) -/

/-- Deduplicate a list of strings preserving membership and producing a `Nodup` list. -/
def dedupStr : List String → List String
  | [] => []
  | s :: rest => if rest.contains s then dedupStr rest else s :: dedupStr rest

private theorem dedupStr_mem (xs : List String) (s : String) : s ∈ dedupStr xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [dedupStr]
  | cons a rest ih =>
    simp only [dedupStr]
    split
    · rename_i hc
      rw [ih, List.mem_cons]
      have ha : a ∈ rest := List.contains_iff_mem.mp hc
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hEq => hEq ▸ ha) id⟩
    · simp only [List.mem_cons, ih]

private theorem dedupStr_nodup (xs : List String) : (dedupStr xs).Nodup := by
  induction xs with
  | nil => simp [dedupStr]
  | cons a rest ih =>
    simp only [dedupStr]
    split
    · exact ih
    · rename_i hnc
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      have ha : a ∈ rest := (dedupStr_mem rest a).mp hmem
      exact hnc (List.contains_iff_mem.mpr ha)

private theorem dedupStr_length_le (xs : List String) : (dedupStr xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupStr]
  | cons a rest ih =>
    simp only [dedupStr]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    let ys' := ys.erase a
    have hsub' : ∀ x ∈ rest, x ∈ ys' := by
      intro x hx
      have hne : x ≠ a := fun hEq => hnd.1 (hEq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hsub'
    have hlen : ys'.length + 1 = ys.length := by
      have h1 : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      dsimp only [ys']; omega
    simp only [List.length_cons]; omega

private theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

private theorem lookupField_eq_none_of_not_mem_keys {fs : List (String × Value)} {k : String}
    (h : k ∉ fs.map Prod.fst) : Value.lookupField fs k = none := by
  induction fs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [Value.lookupField_cons_of_ne (Ne.symm h.1)]
    exact ih h.2

/-- Enumerate all subsets (sublists) of a key list. -/
def subsets : List String → List (List String)
  | [] => [[]]
  | k :: rest =>
      let ss := subsets rest
      ss ++ ss.map (k :: ·)

private theorem subsets_nodup_sub {M S : List String} (hnd : M.Nodup) (hS : S ∈ subsets M) :
    S.Nodup ∧ ∀ k ∈ S, k ∈ M := by
  induction M generalizing S with
  | nil =>
    simp only [subsets, List.mem_cons, List.not_mem_nil, or_false] at hS
    subst hS; exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsets, List.mem_append, List.mem_map] at hS
    rcases hS with h1 | ⟨S', hS', rfl⟩
    · have ⟨hnd', hsub'⟩ := ih hnd.2 h1
      exact ⟨hnd', fun k hk => List.mem_cons_of_mem _ (hsub' k hk)⟩
    · have ⟨hnd', hsub'⟩ := ih hnd.2 hS'
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hnd.1 (hsub' a ha), hnd'⟩, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub' k hk')

private theorem filter_mem_subsets (p : String → Bool) (M : List String) :
    M.filter p ∈ subsets M := by
  induction M with
  | nil => simp [subsets]
  | cons k rest ih =>
    simp only [List.filter_cons, subsets, List.mem_append, List.mem_map]
    cases p k with
    | true => right; exact ⟨rest.filter p, ih, rfl⟩
    | false => left; exact ih

/-- Maximum string length in a key list (used to synthesize provably fresh keys). -/
def maxStrLen (ks : List String) : Nat :=
  ks.foldl (fun acc s => max acc s.length) 0

/-- Fresh key strictly longer than every string in `M`, injective in `idx`. -/
def freshKey (M : List String) (idx : Nat) : String :=
  String.ofList (List.replicate (maxStrLen M + 1 + idx) 'a')

private theorem freshKey_length (M : List String) (idx : Nat) :
    (freshKey M idx).length = maxStrLen M + 1 + idx := by
  simp [freshKey]

private theorem freshKey_not_mem (M : List String) (idx : Nat) :
    freshKey M idx ∉ M := by
  intro hmem
  have hle : (freshKey M idx).length ≤ maxStrLen M := (foldl_max_le String.length M 0).2 _ hmem
  rw [freshKey_length] at hle; omega

private theorem freshKey_inj (M : List String) {i j : Nat} (h : freshKey M i = freshKey M j) :
    i = j := by
  have hlen := congrArg String.length h
  rw [freshKey_length, freshKey_length] at hlen; omega

/-- Parsed summary of object literals in a cube. -/
structure ObjCube where
  /-- Minimum required property count. -/
  lo : Nat := 0
  /-- Optional maximum allowed property count. -/
  hi : Option Nat := none
  /-- Keys required to be present. -/
  req : List String := []
  /-- Keys forbidden from being present. -/
  forb : List String := []
  /-- Value constraints on named properties. -/
  props : List (String × Form) := []
  /-- Universal additional-property constraints `(coveredKeys, formula)`. -/
  addUniv : List (List String × Form) := []
  /-- Existential additional-property constraints `(coveredKeys, formula)`. -/
  addEx : List (List String × Form) := []

/-- Parse a list of object-domain literals into an `ObjCube`. -/
def parseObjCube : List Lit → ObjCube
  | [] => {}
  | l :: rest =>
      let oc := parseObjCube rest
      match l with
      | .objMinProps k => { oc with lo := max k oc.lo }
      | .objMaxProps k => { oc with hi := match oc.hi with | none => some k | some h => some (min k h) }
      | .objHasKey k => { oc with req := k :: oc.req }
      | .objNotHasKey k => { oc with forb := k :: oc.forb }
      | .objProp k f => { oc with props := (k, f) :: oc.props }
      | .objAddProps cov f => { oc with addUniv := (cov, f) :: oc.addUniv }
      | .objExistsAdd cov f => { oc with addEx := (cov, f) :: oc.addEx }
      | _ => oc

/-- Satisfaction predicate of an `ObjCube` on an object field list `fs`. -/
def ObjCube.Sat (oc : ObjCube) (fs : List (String × Value)) : Prop :=
  oc.lo ≤ fs.length ∧
  (match oc.hi with | none => True | some h => fs.length ≤ h) ∧
  (∀ k ∈ oc.req, (Value.lookupField fs k).isSome = true) ∧
  (∀ k ∈ oc.forb, (Value.lookupField fs k).isSome = false) ∧
  (∀ p ∈ oc.props, match Value.lookupField fs p.1 with | none => True | some x => p.2.eval x = true) ∧
  (∀ p ∈ oc.addUniv, ∀ kv ∈ fs, p.1.contains kv.1 = false → p.2.eval kv.2 = true) ∧
  (∀ p ∈ oc.addEx, ∃ kv ∈ fs, p.1.contains kv.1 = false ∧ p.2.eval kv.2 = true)

private theorem parseObjCube_depths {cube : List Lit} {d : Nat}
    (hd : ∀ l ∈ cube, l.childDepth ≤ d) :
    (∀ p ∈ (parseObjCube cube).props, p.2.depth + 1 ≤ d) ∧
    (∀ p ∈ (parseObjCube cube).addUniv, p.2.depth + 1 ≤ d) ∧
    (∀ p ∈ (parseObjCube cube).addEx, p.2.depth + 1 ≤ d) := by
  induction cube with
  | nil => simp [parseObjCube]
  | cons l rest ih =>
    have ⟨hp, ha, hx⟩ := ih (fun l' hl' => hd l' (List.mem_cons_of_mem _ hl'))
    have hl := hd l List.mem_cons_self
    cases l with
    | objProp k f =>
      refine ⟨fun p hpm => ?_, ha, hx⟩
      rcases List.mem_cons.mp hpm with rfl | hr
      · exact hl
      · exact hp p hr
    | objAddProps cov f =>
      refine ⟨hp, fun p hpm => ?_, hx⟩
      rcases List.mem_cons.mp hpm with rfl | hr
      · exact hl
      · exact ha p hr
    | objExistsAdd cov f =>
      refine ⟨hp, ha, fun p hpm => ?_⟩
      rcases List.mem_cons.mp hpm with rfl | hr
      · exact hl
      · exact hx p hr
    | _ => exact ⟨hp, ha, hx⟩

private theorem parseObjCube_sat_iff {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .obj = true)
    (hno : findPosConst cube = none) (fs : List (String × Value)) :
    cube.all (Lit.eval · (.obj fs)) = true ↔ (parseObjCube cube).Sat fs := by
  induction cube with
  | nil => simp [parseObjCube, ObjCube.Sat]
  | cons l rest ih =>
    have htagR : ∀ l' ∈ rest, l'.matchesTag .obj = true := fun l' hl' => htag l' (List.mem_cons_of_mem _ hl')
    have hnoR : findPosConst rest = none := by
      cases l <;> simp [findPosConst] at hno <;> exact hno
    have hih := ih htagR hnoR
    have hm := htag l List.mem_cons_self
    cases l with
    | posConst _ => simp [findPosConst] at hno
    | numLe _ | numLt _ | numGe _ | numGt _ | numMult _ | numNotMult _ | numNeq _
    | strMinLen _ | strMaxLen _ | strNeq _
    | arrMinLen _ | arrMaxLen _ | arrElem _ _ | arrTail _ _ | arrExistsTail _ _ => cases hm
    | objMinProps k =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval, decide_eq_true_eq]
      constructor
      · rintro ⟨hk, hlo, hhi, hreq, hforb, hprop, hadd, hex⟩
        exact ⟨Nat.max_le.mpr ⟨hk, hlo⟩, hhi, hreq, hforb, hprop, hadd, hex⟩
      · rintro ⟨hmax, hhi, hreq, hforb, hprop, hadd, hex⟩
        exact ⟨(Nat.max_le.mp hmax).1, (Nat.max_le.mp hmax).2, hhi, hreq, hforb, hprop, hadd, hex⟩
    | objMaxProps k =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval, decide_eq_true_eq]
      cases hHi : (parseObjCube rest).hi with
      | none =>
        constructor
        · rintro ⟨hk, hlo, _, hreq, hforb, hprop, hadd, hex⟩
          exact ⟨hlo, hk, hreq, hforb, hprop, hadd, hex⟩
        · rintro ⟨hlo, hk, hreq, hforb, hprop, hadd, hex⟩
          exact ⟨hk, hlo, trivial, hreq, hforb, hprop, hadd, hex⟩
      | some h =>
        constructor
        · rintro ⟨hk, hlo, hh, hreq, hforb, hprop, hadd, hex⟩
          exact ⟨hlo, Nat.le_min.mpr ⟨hk, hh⟩, hreq, hforb, hprop, hadd, hex⟩
        · rintro ⟨hlo, hmin, hreq, hforb, hprop, hadd, hex⟩
          exact ⟨(Nat.le_min.mp hmin).1, hlo, (Nat.le_min.mp hmin).2, hreq, hforb, hprop, hadd, hex⟩
    | objHasKey k =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval]
      constructor
      · rintro ⟨hk, hlo, hhi, hreq, hforb, hprop, hadd, hex⟩
        refine ⟨hlo, hhi, fun k' hk' => ?_, hforb, hprop, hadd, hex⟩
        rcases List.mem_cons.mp hk' with rfl | hr
        · exact hk
        · exact hreq k' hr
      · rintro ⟨hlo, hhi, hreq, hforb, hprop, hadd, hex⟩
        exact ⟨hreq k List.mem_cons_self, hlo, hhi,
          fun k' hk' => hreq k' (List.mem_cons_of_mem _ hk'), hforb, hprop, hadd, hex⟩
    | objNotHasKey k =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval, Bool.not_eq_true']
      constructor
      · rintro ⟨hk, hlo, hhi, hreq, hforb, hprop, hadd, hex⟩
        refine ⟨hlo, hhi, hreq, fun k' hk' => ?_, hprop, hadd, hex⟩
        rcases List.mem_cons.mp hk' with rfl | hr
        · exact hk
        · exact hforb k' hr
      · rintro ⟨hlo, hhi, hreq, hforb, hprop, hadd, hex⟩
        exact ⟨hforb k List.mem_cons_self, hlo, hhi, hreq,
          fun k' hk' => hforb k' (List.mem_cons_of_mem _ hk'), hprop, hadd, hex⟩
    | objProp k f =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval]
      have hpropIff : (match Value.lookupField fs k with | none => true | some x => f.eval x) = true ↔
          (match Value.lookupField fs k with | none => True | some x => f.eval x = true) := by
        cases Value.lookupField fs k <;> simp
      rw [hpropIff]
      constructor
      · rintro ⟨hp, hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        refine ⟨hlo, hhi, hreq, hforb, fun p hpm => ?_, hadd, hex⟩
        rcases List.mem_cons.mp hpm with rfl | hr
        · exact hp
        · exact hprops p hr
      · rintro ⟨hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        exact ⟨hprops (k, f) List.mem_cons_self, hlo, hhi, hreq, hforb,
          fun p hpm => hprops p (List.mem_cons_of_mem _ hpm), hadd, hex⟩
    | objAddProps cov f =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval]
      have haddIff : (fs.all fun kv => if cov.contains kv.1 then true else f.eval kv.2) = true ↔
          ∀ kv ∈ fs, cov.contains kv.1 = false → f.eval kv.2 = true := by
        rw [List.all_eq_true]
        constructor
        · intro h kv hkv hnc
          have h1 := h kv hkv
          rw [hnc] at h1; exact h1
        · intro h kv hkv
          cases hc : cov.contains kv.1 with
          | true => rfl
          | false => exact h kv hkv hc
      rw [haddIff]
      constructor
      · rintro ⟨ha, hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        refine ⟨hlo, hhi, hreq, hforb, hprops, fun p hpm => ?_, hex⟩
        rcases List.mem_cons.mp hpm with rfl | hr
        · exact ha
        · exact hadd p hr
      · rintro ⟨hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        exact ⟨hadd (cov, f) List.mem_cons_self, hlo, hhi, hreq, hforb, hprops,
          fun p hpm => hadd p (List.mem_cons_of_mem _ hpm), hex⟩
    | objExistsAdd cov f =>
      rw [List.all_cons, Bool.and_eq_true, hih]
      simp only [parseObjCube, ObjCube.Sat, Lit.eval]
      have hexIff : (fs.any fun kv => !cov.contains kv.1 && f.eval kv.2) = true ↔
          ∃ kv ∈ fs, cov.contains kv.1 = false ∧ f.eval kv.2 = true := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨kv, hkv, h⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact ⟨kv, hkv, h⟩
        · rintro ⟨kv, hkv, hc, hf⟩
          exact ⟨kv, hkv, by rw [hc, hf]; rfl⟩
      rw [hexIff]
      constructor
      · rintro ⟨hx, hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        refine ⟨hlo, hhi, hreq, hforb, hprops, hadd, fun p hpm => ?_⟩
        rcases List.mem_cons.mp hpm with rfl | hr
        · exact hx
        · exact hex p hr
      · rintro ⟨hlo, hhi, hreq, hforb, hprops, hadd, hex⟩
        exact ⟨hex (cov, f) List.mem_cons_self, hlo, hhi, hreq, hforb, hprops, hadd,
          fun p hpm => hex p (List.mem_cons_of_mem _ hpm)⟩

/-- Deduplicated master set of all keys explicitly mentioned in an `ObjCube`. -/
def objMasterKeys (oc : ObjCube) : List String :=
  dedupStr (oc.req ++ oc.forb ++ oc.props.map Prod.fst ++
    oc.addUniv.flatMap Prod.fst ++ oc.addEx.flatMap Prod.fst)

private theorem objMasterKeys_nodup (oc : ObjCube) : (objMasterKeys oc).Nodup :=
  dedupStr_nodup _

private theorem mem_objMasterKeys_req {oc : ObjCube} {k : String} (h : k ∈ oc.req) :
    k ∈ objMasterKeys oc := by
  unfold objMasterKeys; rw [dedupStr_mem]; simp [h]

private theorem mem_objMasterKeys_forb {oc : ObjCube} {k : String} (h : k ∈ oc.forb) :
    k ∈ objMasterKeys oc := by
  unfold objMasterKeys; rw [dedupStr_mem]; simp [h]

private theorem mem_objMasterKeys_props {oc : ObjCube} {p : String × Form} (h : p ∈ oc.props) :
    p.1 ∈ objMasterKeys oc := by
  unfold objMasterKeys; rw [dedupStr_mem]
  have hm : p.1 ∈ oc.props.map Prod.fst := List.mem_map.mpr ⟨p, h, rfl⟩
  simp [hm]

private theorem mem_objMasterKeys_addUniv {oc : ObjCube} {p : List String × Form} {k : String}
    (hp : p ∈ oc.addUniv) (hk : k ∈ p.1) : k ∈ objMasterKeys oc := by
  unfold objMasterKeys; rw [dedupStr_mem]
  have hm : k ∈ oc.addUniv.flatMap Prod.fst := List.mem_flatMap.mpr ⟨p, hp, hk⟩
  simp [hm]

private theorem mem_objMasterKeys_addEx {oc : ObjCube} {p : List String × Form} {k : String}
    (hp : p ∈ oc.addEx) (hk : k ∈ p.1) : k ∈ objMasterKeys oc := by
  unfold objMasterKeys; rw [dedupStr_mem]
  have hm : k ∈ oc.addEx.flatMap Prod.fst := List.mem_flatMap.mpr ⟨p, hp, hk⟩
  simp [hm]

/-- Enumerate all assignments mapping each existential additional-property obligation either to an
uncovered key in `S` (`Sum.inl k`) or to an external fresh-key slot `r < m` (`Sum.inr r`). -/
def allObjAssigns (S : List String) (m : Nat) :
    List (List String × Form) → List (List (Sum String Nat))
  | [] => [[]]
  | (cov, _) :: rest =>
      let choices : List (Sum String Nat) :=
        (S.filter (fun k => !cov.contains k)).map Sum.inl ++ (List.range m).map Sum.inr
      let sub := allObjAssigns S m rest
      choices.flatMap fun c => sub.map fun tl => c :: tl

private theorem allObjAssigns_spec (S : List String) (m : Nat)
    (exs : List (List String × Form)) (assign : List (Sum String Nat)) :
    assign ∈ allObjAssigns S m exs ↔
      assign.length = exs.length ∧
      ∀ j (h1 : j < assign.length) (h2 : j < exs.length),
        match assign[j] with
        | .inl k => k ∈ S ∧ exs[j].1.contains k = false
        | .inr r => r < m := by
  induction exs generalizing assign with
  | nil =>
    cases assign with
    | nil => simp [allObjAssigns]
    | cons _ _ => simp [allObjAssigns]
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    simp only [allObjAssigns, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_filter,
      List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨c, hc, tl, htl, rfl⟩
      have ⟨hlen, hspec⟩ := (ih tl).mp htl
      refine ⟨by simp [hlen], fun j h1 h2 => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rcases hc with ⟨k, ⟨hkS, hknc⟩, rfl⟩ | ⟨r, hr, rfl⟩
        · exact ⟨hkS, hknc⟩
        · exact hr
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact hspec j' (by simp at h1; exact h1) (by simp at h2; exact h2)
    · rintro ⟨hlen, hspec⟩
      cases assign with
      | nil => simp at hlen
      | cons c tl =>
        have htl : tl ∈ allObjAssigns S m rest :=
          (ih tl).mpr ⟨by simp at hlen; exact hlen,
            fun j h1 h2 => hspec (j + 1) (by simp [h1]) (by simp [h2])⟩
        have hc0 := hspec 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at hc0
        refine ⟨c, ?_, tl, htl, rfl⟩
        cases c with
        | inl k => left; exact ⟨k, hc0, rfl⟩
        | inr r => right; exact ⟨r, hc0, rfl⟩

/-- Existential formulas assigned to explicit master key `k`. -/
def objAssignedKeyForms (k : String) :
    List (List String × Form) → List (Sum String Nat) → List Form
  | [], _ => []
  | _, [] => []
  | (_, f) :: rest, a :: as =>
      let tl := objAssignedKeyForms k rest as
      match a with
      | .inl k' => if k' == k then f :: tl else tl
      | .inr _ => tl

/-- Existential formulas assigned to external fresh-key slot `r`. -/
def objAssignedSlotForms (r : Nat) :
    List (List String × Form) → List (Sum String Nat) → List Form
  | [], _ => []
  | _, [] => []
  | (_, f) :: rest, a :: as =>
      let tl := objAssignedSlotForms r rest as
      match a with
      | .inr r' => if r' == r then f :: tl else tl
      | .inl _ => tl

private theorem objAssignedKeyForms_mem_ex {k : String}
    {exs : List (List String × Form)} {assign : List (Sum String Nat)} {g : Form}
    (h : g ∈ objAssignedKeyForms k exs assign) : ∃ cov, (cov, g) ∈ exs := by
  induction exs generalizing assign with
  | nil => simp [objAssignedKeyForms] at h
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp [objAssignedKeyForms] at h
    | cons a tl =>
      simp only [objAssignedKeyForms] at h
      cases a with
      | inr _ =>
        rcases ih h with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩
      | inl k' =>
        dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with rfl | hr
          · exact ⟨cov, List.mem_cons_self⟩
          · rcases ih hr with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩
        · rcases ih h with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩

private theorem objAssignedSlotForms_mem_ex {r : Nat}
    {exs : List (List String × Form)} {assign : List (Sum String Nat)} {g : Form}
    (h : g ∈ objAssignedSlotForms r exs assign) : ∃ cov, (cov, g) ∈ exs := by
  induction exs generalizing assign with
  | nil => simp [objAssignedSlotForms] at h
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp [objAssignedSlotForms] at h
    | cons a tl =>
      simp only [objAssignedSlotForms] at h
      cases a with
      | inl _ =>
        rcases ih h with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩
      | inr r' =>
        dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with rfl | hr
          · exact ⟨cov, List.mem_cons_self⟩
          · rcases ih hr with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩
        · rcases ih h with ⟨cov', hm⟩; exact ⟨cov', List.mem_cons_of_mem _ hm⟩

private theorem objAssignedKeyForms_getElem_mem (exs : List (List String × Form))
    (assign : List (Sum String Nat)) (j : Nat)
    (h1 : j < assign.length) (h2 : j < exs.length) {k : String}
    (heq : assign[j] = Sum.inl k) :
    exs[j].2 ∈ objAssignedKeyForms k exs assign := by
  induction exs generalizing assign j with
  | nil => simp at h2
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp at h1
    | cons a tl =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at heq ⊢
        subst heq
        simp [objAssignedKeyForms]
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq ⊢
        have hm := ih tl j' (by simp at h1; exact h1) (by simp at h2; exact h2) heq
        simp only [objAssignedKeyForms]
        cases a with
        | inr _ => exact hm
        | inl k' => dsimp only; split; exact List.mem_cons_of_mem _ hm; exact hm

private theorem objAssignedSlotForms_getElem_mem (exs : List (List String × Form))
    (assign : List (Sum String Nat)) (j : Nat)
    (h1 : j < assign.length) (h2 : j < exs.length) {r : Nat}
    (heq : assign[j] = Sum.inr r) :
    exs[j].2 ∈ objAssignedSlotForms r exs assign := by
  induction exs generalizing assign j with
  | nil => simp at h2
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp at h1
    | cons a tl =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at heq ⊢
        subst heq
        simp [objAssignedSlotForms]
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq ⊢
        have hm := ih tl j' (by simp at h1; exact h1) (by simp at h2; exact h2) heq
        simp only [objAssignedSlotForms]
        cases a with
        | inl _ => exact hm
        | inr r' => dsimp only; split; exact List.mem_cons_of_mem _ hm; exact hm

/-- All child formulas governing explicit master key `k ∈ S` under assignment `assign`. -/
def objKeyForms (oc : ObjCube) (assign : List (Sum String Nat)) (k : String) : List Form :=
  (oc.props.filterMap fun (pk, f) => if pk == k then some f else none) ++
  (oc.addUniv.filterMap fun (cov, f) => if !cov.contains k then some f else none) ++
  objAssignedKeyForms k oc.addEx assign

/-- All child formulas governing external fresh-key slot `r` under assignment `assign`. -/
def objExtraSlotForms (oc : ObjCube) (assign : List (Sum String Nat)) (r : Nat) : List Form :=
  (oc.addUniv.map Prod.snd) ++
  objAssignedSlotForms r oc.addEx assign

private theorem objKeyForms_depth {oc : ObjCube} {d : Nat}
    (hp : ∀ p ∈ oc.props, p.2.depth + 1 ≤ d)
    (ha : ∀ p ∈ oc.addUniv, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ oc.addEx, p.2.depth + 1 ≤ d)
    (assign : List (Sum String Nat)) (k : String) :
    ∀ g ∈ objKeyForms oc assign k, g.depth + 1 ≤ d := by
  intro g hg
  simp only [objKeyForms, List.mem_append] at hg
  rcases hg with (hg1 | hg2) | hg3
  · rcases List.mem_filterMap.mp hg1 with ⟨p, hpm, hsome⟩
    split at hsome
    · injection hsome with hfeq; subst hfeq; exact hp p hpm
    · cases hsome
  · rcases List.mem_filterMap.mp hg2 with ⟨p, hpm, hsome⟩
    split at hsome
    · injection hsome with hfeq; subst hfeq; exact ha p hpm
    · cases hsome
  · rcases objAssignedKeyForms_mem_ex hg3 with ⟨cov, hpm⟩
    exact hx (cov, g) hpm

private theorem objExtraSlotForms_depth {oc : ObjCube} {d : Nat}
    (ha : ∀ p ∈ oc.addUniv, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ oc.addEx, p.2.depth + 1 ≤ d)
    (assign : List (Sum String Nat)) (r : Nat) :
    ∀ g ∈ objExtraSlotForms oc assign r, g.depth + 1 ≤ d := by
  intro g hg
  simp only [objExtraSlotForms, List.mem_append] at hg
  rcases hg with hg1 | hg2
  · rcases List.mem_map.mp hg1 with ⟨p, hpm, rfl⟩
    exact ha p hpm
  · rcases objAssignedSlotForms_mem_ex hg2 with ⟨cov, hpm⟩
    exact hx (cov, g) hpm

/-- Active external fresh-key slots used by an assignment `assign`. -/
def objUsedSlots (m : Nat) (assign : List (Sum String Nat)) : List Nat :=
  (List.range m).filter fun r =>
    assign.any fun a => match a with | .inr r' => r' == r | .inl _ => false

/-- Attempt to construct an object field list for master-key subset `S` and assignment `assign`. -/
def tryObjAssign (rec : Form → Option Value) (oc : ObjCube) (M S : List String)
    (assign : List (Sum String Nat)) : Option (List (String × Value)) :=
  let m := oc.addEx.length
  let usedSlots := objUsedSlots m assign
  let baseLen := S.length + usedSlots.length
  let uPad := oc.lo - baseLen
  let totalLen := baseLen + uPad
  let hiOk := match oc.hi with | none => true | some h => decide (totalLen ≤ h)
  if !hiOk then none
  else
    match mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S,
          mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots with
    | some keyVals, some slotVals =>
        let mainFields := S.zip keyVals ++
          (usedSlots.zip slotVals).map fun (r, v) => (freshKey M r, v)
        if uPad == 0 then
          some mainFields
        else
          match solveConj rec (oc.addUniv.map Prod.snd) with
          | some wPad =>
              some (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad))
          | none => none
    | _, _ => none

/-- Attempt to solve `oc` with exact master-key presence set `S`. -/
def solveObjSubset (rec : Form → Option Value) (oc : ObjCube) (M S : List String) : Option Value :=
  let reqOk := oc.req.all (fun k => S.contains k)
  let forbOk := oc.forb.all (fun k => !S.contains k)
  let hiOk := match oc.hi with | none => true | some h => decide (S.length ≤ h)
  if !(reqOk && forbOk && hiOk) then none
  else
    (allObjAssigns S oc.addEx.length oc.addEx).findSome? (tryObjAssign rec oc M S) |>.map Value.obj

/-- Exact object cube solver (sound and complete for any depth-bounded object cube without `posConst`). -/
def solveObjCube (rec : Form → Option Value) (cube : List Lit) : Option Value :=
  let oc := parseObjCube cube
  let M := objMasterKeys oc
  (subsets M).findSome? (solveObjSubset rec oc M)

private theorem map_fst_zip_eq_left {α β : Type} {xs : List α} {ys : List β}
    (h : ys.length = xs.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    cases ys with
    | nil => simp at h
    | cons b yrest =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih (by simp at h; exact h)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact hnd.1 ((hinj b a hfab) ▸ hb)

private theorem tryObjAssign_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth + 1 ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {oc : ObjCube}
    (hp : ∀ p ∈ oc.props, p.2.depth + 1 ≤ d)
    (ha : ∀ p ∈ oc.addUniv, p.2.depth + 1 ≤ d)
    (hx : ∀ p ∈ oc.addEx, p.2.depth + 1 ≤ d)
    {S : List String} (hSnd : S.Nodup) (hSsub : ∀ k ∈ S, k ∈ objMasterKeys oc)
    (hReq : ∀ k ∈ oc.req, k ∈ S) (hForb : ∀ k ∈ oc.forb, k ∉ S)
    {assign : List (Sum String Nat)}
    (hAssign : assign ∈ allObjAssigns S oc.addEx.length oc.addEx)
    {fs : List (String × Value)}
    (htry : tryObjAssign rec oc (objMasterKeys oc) S assign = some fs) :
    (Value.obj fs).WellFormed ∧ oc.Sat fs := by
  let M := objMasterKeys oc
  let m := oc.addEx.length
  let usedSlots := objUsedSlots m assign
  let baseLen := S.length + usedSlots.length
  let uPad := oc.lo - baseLen
  have hConjSound : ∀ (forms : List Form) (w : Value),
      (∀ g ∈ forms, g.depth + 1 ≤ d) → solveConj rec forms = some w →
      w.WellFormed ∧ forms.all (·.eval w) = true := by
    intro forms w hfs hsc
    cases d with
    | zero => exact solveConj_sound_zero hfs hsc
    | succ d' =>
      exact solveConj_sound (d := d') (fun f w hfd hr => hSound f w (by omega) hr)
        (fun g hg => by have := hfs g hg; omega) hsc
  have hAssignSpec := (allObjAssigns_spec S m oc.addEx assign).mp hAssign
  have hUsedNodup : usedSlots.Nodup := List.nodup_range.sublist List.filter_sublist
  have hUsedLt : ∀ r ∈ usedSlots, r < m := fun r hr =>
    List.mem_range.mp (List.mem_filter.mp hr).1
  unfold tryObjAssign at htry
  dsimp only at htry
  let hiOk := match oc.hi with | none => true | some h => decide (baseLen + uPad ≤ h)
  change (if !hiOk then none else
    match mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S,
          mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots with
    | some keyVals, some slotVals =>
        let mainFields := S.zip keyVals ++ (usedSlots.zip slotVals).map fun (r, v) => (freshKey M r, v)
        if uPad == 0 then some mainFields
        else match solveConj rec (oc.addUniv.map Prod.snd) with
          | some wPad => some (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad))
          | none => none
    | _, _ => none) = some fs at htry
  cases hHiOk : hiOk with
  | false => rw [hHiOk] at htry; simp at htry
  | true =>
    rw [hHiOk] at htry
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htry
    have hHiBound : match oc.hi with | none => True | some h => baseLen + uPad ≤ h := by
      cases hH : oc.hi with
      | none => trivial
      | some hv =>
        have hdec : decide (baseLen + uPad ≤ hv) = true := by simpa [hiOk, hH] using hHiOk
        exact of_decide_eq_true hdec
    cases hmK : mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S with
    | none => rw [hmK] at htry; cases htry
    | some keyVals =>
      cases hmS : mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots with
      | none => rw [hmK, hmS] at htry; cases htry
      | some slotVals =>
        rw [hmK, hmS] at htry
        dsimp only at htry
        have hkLen : keyVals.length = S.length := mapMOption_length hmK
        have hsLen : slotVals.length = usedSlots.length := mapMOption_length hmS
        have hkSpec : ∀ i (hi : i < S.length),
            (keyVals[i]'(hkLen ▸ hi)).WellFormed ∧
            (objKeyForms oc assign S[i]).all (·.eval (keyVals[i]'(hkLen ▸ hi))) = true := by
          intro i hi
          exact hConjSound _ _ (objKeyForms_depth hp ha hx assign S[i]) (mapMOption_getElem hmK i hi)
        have hsSpec : ∀ i (hi : i < usedSlots.length),
            (slotVals[i]'(hsLen ▸ hi)).WellFormed ∧
            (objExtraSlotForms oc assign usedSlots[i]).all (·.eval (slotVals[i]'(hsLen ▸ hi))) = true := by
          intro i hi
          exact hConjSound _ _ (objExtraSlotForms_depth ha hx assign usedSlots[i]) (mapMOption_getElem hmS i hi)
        let mainFields := S.zip keyVals ++ (usedSlots.zip slotVals).map fun p => (freshKey M p.1, p.2)
        have hfinish : ∀ (wPad : Value)
            (hwPad : uPad = 0 ∨ (wPad.WellFormed ∧ (oc.addUniv.map Prod.snd).all (·.eval wPad) = true)),
            fs = mainFields ++ ((List.range uPad).map fun i => (freshKey M (m + i), wPad)) →
            (Value.obj fs).WellFormed ∧ oc.Sat fs := by
          intro wPad hwPad hfsEq
          subst hfsEq
          have hKeysEq : (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad)).map Prod.fst =
              S ++ usedSlots.map (freshKey M) ++ (List.range uPad).map (fun i => freshKey M (m + i)) := by
            simp only [mainFields, List.map_append, map_fst_zip_eq_left hkLen]
            congr 1
            · congr 1
              calc ((usedSlots.zip slotVals).map fun p => (freshKey M p.1, p.2)).map Prod.fst
                  = ((usedSlots.zip slotVals).map Prod.fst).map (freshKey M) := by simp only [List.map_map]; rfl
                _ = usedSlots.map (freshKey M) := by rw [map_fst_zip_eq_left hsLen]
            · simp only [List.map_map]; rfl
          have hKeysNodup : ((mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad)).map Prod.fst).Nodup := by
            rw [hKeysEq, List.nodup_append, List.nodup_append]
            refine ⟨⟨hSnd, nodup_map_inj (fun _ _ h => freshKey_inj M h) hUsedNodup, ?_⟩,
              nodup_map_inj (fun _ _ h => by have := freshKey_inj M h; omega) List.nodup_range, ?_⟩
            · intro a ha b hb hab
              rcases List.mem_map.mp hb with ⟨r, _, rfl⟩
              exact freshKey_not_mem M r (hab ▸ hSsub a ha)
            · intro a ha b hb hab
              rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
              rcases List.mem_append.mp ha with haS | haU
              · exact freshKey_not_mem M (m + i) (hab ▸ hSsub a haS)
              · rcases List.mem_map.mp haU with ⟨r, hr, rfl⟩
                have hlt := hUsedLt r hr
                have heq := freshKey_inj M hab
                omega
          have hUniq : Value.UniqueKeys (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad)) :=
            Value.uniqueKeys_iff_nodup_keys.mpr hKeysNodup
          have hMemKey : ∀ k ∈ S, ∃ i, ∃ (hi : i < S.length), S[i] = k ∧
              (k, keyVals[i]'(hkLen ▸ hi)) ∈ mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad) := by
            intro k hk
            rcases List.getElem_of_mem hk with ⟨i, hi, rfl⟩
            refine ⟨i, hi, rfl, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
            have hiZip : i < (S.zip keyVals).length := by simp [hkLen, hi]
            have hget : (S.zip keyVals)[i]'hiZip = (S[i], keyVals[i]'(hkLen ▸ hi)) := by simp
            rw [← hget]; exact List.getElem_mem hiZip
          have hMemSlot : ∀ r ∈ usedSlots, ∃ i, ∃ (hi : i < usedSlots.length), usedSlots[i] = r ∧
              (freshKey M r, slotVals[i]'(hsLen ▸ hi)) ∈ mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad) := by
            intro r hr
            rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
            refine ⟨i, hi, rfl, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
            have hiZip : i < (usedSlots.zip slotVals).length := by simp [hsLen, hi]
            have hget : (usedSlots.zip slotVals)[i]'hiZip = (usedSlots[i], slotVals[i]'(hsLen ▸ hi)) := by simp
            exact List.mem_map.mpr ⟨(usedSlots.zip slotVals)[i]'hiZip, List.getElem_mem hiZip, by rw [hget]⟩
          have hNotMemOfNotS : ∀ k ∈ M, k ∉ S →
              k ∉ (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad)).map Prod.fst := by
            intro k hkM hkNS hmem
            rw [hKeysEq, List.mem_append, List.mem_append] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact hkNS h1
            · rcases List.mem_map.mp h2 with ⟨r, _, hEq⟩
              exact freshKey_not_mem M r (hEq ▸ hkM)
            · rcases List.mem_map.mp h3 with ⟨i, _, hEq⟩
              exact freshKey_not_mem M (m + i) (hEq ▸ hkM)
          have hLenEq : (mainFields ++ (List.range uPad).map fun i => (freshKey M (m + i), wPad)).length =
              baseLen + uPad := by
            simp only [mainFields, List.length_append, List.length_zip, List.length_map,
              List.length_range, hkLen, hsLen, Nat.min_self, baseLen]
          refine ⟨?_, by omega, by simpa [hLenEq] using hHiBound, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Value.wellFormed_obj_iff]
            refine ⟨hUniq, fun kv hkv => ?_⟩
            simp only [mainFields, List.mem_append] at hkv
            rcases hkv with (h1 | h2) | h3
            · rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
              have hiS : i < S.length := by simp [hkLen] at hi; exact hi
              simp only [List.getElem_zip]
              exact (hkSpec i hiS).1
            · rcases List.mem_map.mp h2 with ⟨p, hpz, rfl⟩
              rcases List.getElem_of_mem hpz with ⟨i, hi, rfl⟩
              have hiU : i < usedSlots.length := by simp [hsLen] at hi; exact hi
              simp only [List.getElem_zip]
              exact (hsSpec i hiU).1
            · rcases List.mem_map.mp h3 with ⟨i, hi, rfl⟩
              rcases hwPad with h0 | ⟨hwfP, _⟩
              · rw [h0] at hi; simp at hi
              · exact hwfP
          · intro k hk
            rcases hMemKey k (hReq k hk) with ⟨i, hi, _, hmem⟩
            rw [Value.lookupField_eq_some_of_uniqueKeys hUniq hmem]; rfl
          · intro k hk
            have hnone := lookupField_eq_none_of_not_mem_keys (hNotMemOfNotS k (mem_objMasterKeys_forb hk) (hForb k hk))
            rw [hnone]; rfl
          · intro p hpm
            rcases p with ⟨pk, f⟩
            by_cases hkS : pk ∈ S
            · rcases hMemKey pk hkS with ⟨i, hi, hSi, hmem⟩
              rw [Value.lookupField_eq_some_of_uniqueKeys hUniq hmem]
              have hall := List.all_eq_true.mp (hkSpec i hi).2
              apply hall f
              simp only [objKeyForms, hSi, List.mem_append]
              left; left
              exact List.mem_filterMap.mpr ⟨(pk, f), hpm, by simp⟩
            · have hnone := lookupField_eq_none_of_not_mem_keys (hNotMemOfNotS pk (mem_objMasterKeys_props hpm) hkS)
              rw [hnone]; trivial
          · intro p hpm kv hkv hnc
            rcases p with ⟨cov, f⟩
            simp only [mainFields, List.mem_append] at hkv
            rcases hkv with (h1 | h2) | h3
            · rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
              have hiS : i < S.length := by simp [hkLen] at hi; exact hi
              simp only [List.getElem_zip] at hnc ⊢
              have hall := List.all_eq_true.mp (hkSpec i hiS).2
              apply hall f
              simp only [objKeyForms, List.mem_append]
              left; right
              exact List.mem_filterMap.mpr ⟨(cov, f), hpm, by rw [hnc]; rfl⟩
            · rcases List.mem_map.mp h2 with ⟨q, hqz, rfl⟩
              rcases List.getElem_of_mem hqz with ⟨i, hi, rfl⟩
              have hiU : i < usedSlots.length := by simp [hsLen] at hi; exact hi
              simp only [List.getElem_zip]
              have hall := List.all_eq_true.mp (hsSpec i hiU).2
              apply hall f
              simp only [objExtraSlotForms, List.mem_append]
              left; exact List.mem_map.mpr ⟨(cov, f), hpm, rfl⟩
            · rcases List.mem_map.mp h3 with ⟨i, hi, rfl⟩
              rcases hwPad with h0 | ⟨_, hallP⟩
              · rw [h0] at hi; simp at hi
              · exact List.all_eq_true.mp hallP f (List.mem_map.mpr ⟨(cov, f), hpm, rfl⟩)
          · intro p hpm
            rcases List.getElem_of_mem hpm with ⟨j, hj, rfl⟩
            have hj1 : j < assign.length := by rw [hAssignSpec.1]; exact hj
            have hspec := hAssignSpec.2 j hj1 hj
            cases hAj : assign[j] with
            | inl k =>
              rw [hAj] at hspec
              rcases hMemKey k hspec.1 with ⟨i, hi, hSi, hmem⟩
              refine ⟨(k, keyVals[i]'(hkLen ▸ hi)), hmem, hspec.2, ?_⟩
              have hall := List.all_eq_true.mp (hkSpec i hi).2
              apply hall oc.addEx[j].2
              simp only [objKeyForms, hSi, List.mem_append]
              right
              exact objAssignedKeyForms_getElem_mem oc.addEx assign j hj1 hj hAj
            | inr r =>
              rw [hAj] at hspec
              have hrUsed : r ∈ usedSlots := by
                simp only [usedSlots, objUsedSlots, List.mem_filter, List.mem_range, List.any_eq_true]
                exact ⟨hspec, assign[j], List.getElem_mem hj1, by rw [hAj]; simp⟩
              rcases hMemSlot r hrUsed with ⟨i, hi, hUi, hmem⟩
              have hnotCov : oc.addEx[j].1.contains (freshKey M r) = false := by
                cases hc : oc.addEx[j].1.contains (freshKey M r) with
                | false => rfl
                | true =>
                  exact absurd (mem_objMasterKeys_addEx (List.getElem_mem hj) (List.contains_iff_mem.mp hc))
                    (freshKey_not_mem M r)
              refine ⟨(freshKey M r, slotVals[i]'(hsLen ▸ hi)), hmem, hnotCov, ?_⟩
              have hall := List.all_eq_true.mp (hsSpec i hi).2
              apply hall oc.addEx[j].2
              simp only [objExtraSlotForms, hUi, List.mem_append]
              right
              exact objAssignedSlotForms_getElem_mem oc.addEx assign j hj1 hj hAj
        cases hp0 : uPad == 0 with
        | true =>
          have huz : uPad = 0 := beq_iff_eq.mp hp0
          simp only [hp0, ↓reduceIte, Option.some.injEq] at htry
          exact hfinish .null (Or.inl huz) (by rw [huz, List.range_zero, List.map_nil, List.append_nil]; exact htry.symm)
        | false =>
          simp only [hp0, Bool.false_eq_true, ↓reduceIte] at htry
          cases hw : solveConj rec (oc.addUniv.map Prod.snd) with
          | none => rw [hw] at htry; cases htry
          | some wPad =>
            rw [hw] at htry; simp only [Option.some.injEq] at htry
            have haDepth : ∀ g ∈ oc.addUniv.map Prod.snd, g.depth + 1 ≤ d := by
              intro g hg; rcases List.mem_map.mp hg with ⟨p, hpm, rfl⟩; exact ha p hpm
            exact hfinish wPad (Or.inr (hConjSound _ _ haDepth hw)) htry.symm

theorem solveObjCube_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth + 1 ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .obj = true)
    (hno : findPosConst cube = none)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {w : Value} (h : solveObjCube rec cube = some w) :
    w.WellFormed ∧ valueTag w = .obj ∧ cube.all (Lit.eval · w) = true := by
  have ⟨hp, ha, hx⟩ := parseObjCube_depths hd
  let oc := parseObjCube cube
  let M := objMasterKeys oc
  unfold solveObjCube at h
  rcases List.exists_of_findSome?_eq_some h with ⟨S, hSMem, hsub⟩
  have ⟨hSnd, hSsub⟩ := subsets_nodup_sub (objMasterKeys_nodup oc) hSMem
  unfold solveObjSubset at hsub; dsimp only at hsub
  let cond := oc.req.all (fun k => S.contains k) && oc.forb.all (fun k => !S.contains k) &&
    (match oc.hi with | none => true | some h => decide (S.length ≤ h))
  change (if !cond then none else
    (allObjAssigns S oc.addEx.length oc.addEx).findSome? (tryObjAssign rec oc M S) |>.map Value.obj) = some w at hsub
  cases hcond : cond with
  | false => rw [hcond] at hsub; simp at hsub
  | true =>
    rw [hcond] at hsub
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsub
    simp only [cond, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
    have hReq : ∀ k ∈ oc.req, k ∈ S := fun k hk => List.contains_iff_mem.mp (hcond.1.1 k hk)
    have hForb : ∀ k ∈ oc.forb, k ∉ S := fun k hk hmem => by
      have hf := hcond.1.2 k hk
      rw [List.contains_iff_mem.mpr hmem] at hf; cases hf
    cases hf : (allObjAssigns S oc.addEx.length oc.addEx).findSome? (tryObjAssign rec oc M S) with
    | none => rw [hf] at hsub; cases hsub
    | some fs =>
      rw [hf] at hsub; simp only [Option.map_some, Option.some.injEq] at hsub; subst hsub
      rcases List.exists_of_findSome?_eq_some hf with ⟨assign, hA, htry⟩
      have ⟨hwf, hsat⟩ := tryObjAssign_sound hSound hp ha hx hSnd hSsub hReq hForb hA htry
      exact ⟨hwf, rfl, (parseObjCube_sat_iff htag hno fs).mpr hsat⟩

private theorem pick_obj_assign (exs : List (List String × Form)) (fs0 : List (String × Value))
    (hex0 : ∀ p ∈ exs, ∃ kv ∈ fs0, p.1.contains kv.1 = false ∧ p.2.eval kv.2 = true) :
    ∃ rawEx : List (String × Value),
      rawEx.length = exs.length ∧
      ∀ j (h1 : j < rawEx.length) (h2 : j < exs.length),
        rawEx[j] ∈ fs0 ∧ exs[j].1.contains rawEx[j].1 = false ∧ exs[j].2.eval rawEx[j].2 = true := by
  induction exs with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
    rcases hex0 p List.mem_cons_self with ⟨kv, hkv, hnc, hev⟩
    rcases ih (fun q hq => hex0 q (List.mem_cons_of_mem _ hq)) with ⟨a, halen, haspec⟩
    refine ⟨kv :: a, by simp [halen], fun j h1 h2 => ?_⟩
    cases j with
    | zero => exact ⟨hkv, hnc, hev⟩
    | succ j' => exact haspec j' (by simp at h1; exact h1) (by simp at h2; exact h2)

private theorem objAssignedKeyForms_mem_exists (exs : List (List String × Form))
    (assign : List (Sum String Nat)) (k : String) (g : Form)
    (hlen : assign.length = exs.length)
    (hg : g ∈ objAssignedKeyForms k exs assign) :
    ∃ j, ∃ (h1 : j < assign.length) (h2 : j < exs.length),
      assign[j] = Sum.inl k ∧ exs[j].2 = g := by
  induction exs generalizing assign with
  | nil => cases assign <;> simp [objAssignedKeyForms] at hg
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp at hlen
    | cons a tl =>
      simp only [objAssignedKeyForms] at hg
      cases a with
      | inr _ =>
        rcases ih tl (by simp at hlen; exact hlen) hg with ⟨j', h1', h2', ha', hg'⟩
        exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
      | inl k' =>
        dsimp only at hg
        split at hg
        · rename_i hbeq
          rcases List.mem_cons.mp hg with rfl | hr
          · exact ⟨0, by simp, by simp, by simp [beq_iff_eq.mp hbeq], rfl⟩
          · rcases ih tl (by simp at hlen; exact hlen) hr with ⟨j', h1', h2', ha', hg'⟩
            exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
        · rcases ih tl (by simp at hlen; exact hlen) hg with ⟨j', h1', h2', ha', hg'⟩
          exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩

private theorem objAssignedSlotForms_mem_exists (exs : List (List String × Form))
    (assign : List (Sum String Nat)) (r : Nat) (g : Form)
    (hlen : assign.length = exs.length)
    (hg : g ∈ objAssignedSlotForms r exs assign) :
    ∃ j, ∃ (h1 : j < assign.length) (h2 : j < exs.length),
      assign[j] = Sum.inr r ∧ exs[j].2 = g := by
  induction exs generalizing assign with
  | nil => cases assign <;> simp [objAssignedSlotForms] at hg
  | cons p rest ih =>
    rcases p with ⟨cov, f⟩
    cases assign with
    | nil => simp at hlen
    | cons a tl =>
      simp only [objAssignedSlotForms] at hg
      cases a with
      | inl _ =>
        rcases ih tl (by simp at hlen; exact hlen) hg with ⟨j', h1', h2', ha', hg'⟩
        exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
      | inr r' =>
        dsimp only at hg
        split at hg
        · rename_i hbeq
          rcases List.mem_cons.mp hg with rfl | hr
          · exact ⟨0, by simp, by simp, by simp [beq_iff_eq.mp hbeq], rfl⟩
          · rcases ih tl (by simp at hlen; exact hlen) hr with ⟨j', h1', h2', ha', hg'⟩
            exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩
        · rcases ih tl (by simp at hlen; exact hlen) hg with ⟨j', h1', h2', ha', hg'⟩
          exact ⟨j' + 1, by simp [h1'], by simp [h2'], ha', hg'⟩

theorem solveObjCube_complete {rec : Form → Option Value} {d : Nat}
    (hComp : ∀ f v, f.depth + 1 ≤ d → v.WellFormed → f.eval v = true → (rec f).isSome = true)
    {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag .obj = true)
    (hno : findPosConst cube = none)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {fs0 : List (String × Value)} (hwf0 : (Value.obj fs0).WellFormed)
    (hsat : cube.all (Lit.eval · (.obj fs0)) = true) :
    (solveObjCube rec cube).isSome = true := by
  have ⟨hp, ha, hx⟩ := parseObjCube_depths hd
  let oc := parseObjCube cube
  let M := objMasterKeys oc
  let m := oc.addEx.length
  have hoc0 : oc.Sat fs0 := (parseObjCube_sat_iff htag hno fs0).mp hsat
  rcases hoc0 with ⟨hlo0, hhi0, hreq0, hforb0, hprops0, hadd0, hex0⟩
  have ⟨hUniq0, hwfVal0⟩ := Value.wellFormed_obj_iff.mp hwf0
  have hConjComp : ∀ (forms : List Form) (v : Value),
      (∀ g ∈ forms, g.depth + 1 ≤ d) → v.WellFormed → forms.all (·.eval v) = true →
      (solveConj rec forms).isSome = true := by
    intro forms v hfs hwf hsatF
    cases d with
    | zero => exact solveConj_complete_zero hfs
    | succ d' =>
      exact solveConj_complete (d := d') (fun f w hfd hw hev => hComp f w (by omega) hw hev)
        (fun g hg => by have := hfs g hg; omega) hwf hsatF
  let S := M.filter (fun k => (Value.lookupField fs0 k).isSome)
  have hSMem : S ∈ subsets M := filter_mem_subsets _ M
  have hSnd : S.Nodup := (objMasterKeys_nodup oc).sublist List.filter_sublist
  let inM := fs0.filter (fun kv => M.contains kv.1)
  let outM := fs0.filter (fun kv => !M.contains kv.1)
  have hPartLen : inM.length + outM.length = fs0.length :=
    length_filter_add_length_filter_not (fun kv : String × Value => M.contains kv.1) fs0
  have hInMLen : inM.length = S.length := by
    have hInMNd : (inM.map Prod.fst).Nodup := by
      have hsub := List.Sublist.map Prod.fst (List.filter_sublist (l := fs0) (p := fun kv => M.contains kv.1))
      exact (Value.uniqueKeys_nodup_keys hUniq0).sublist hsub
    have hPerm : (inM.map Prod.fst).Perm S := by
      rw [List.perm_ext_iff_of_nodup hInMNd hSnd]
      intro k
      simp only [S, inM, List.mem_map, List.mem_filter, List.contains_iff_mem]
      constructor
      · rintro ⟨⟨k', v'⟩, ⟨hmem, hkM⟩, rfl⟩
        exact ⟨hkM, Value.lookupField_isSome_of_mem hmem⟩
      · rintro ⟨hkM, hsome⟩
        cases hl : Value.lookupField fs0 k with
        | none => rw [hl] at hsome; cases hsome
        | some v => exact ⟨(k, v), ⟨Value.mem_of_lookupField hl, hkM⟩, rfl⟩
    simpa using hPerm.length_eq
  rcases pick_obj_assign oc.addEx fs0 hex0 with ⟨rawEx, hRawLen, hRawSpec⟩
  let extKeys := dedupStr ((rawEx.map Prod.fst).filter (fun k => !M.contains k))
  have hExtNd : extKeys.Nodup := dedupStr_nodup _
  have hExtLeM : extKeys.length ≤ m :=
    Nat.le_trans (dedupStr_length_le _) (Nat.le_trans (List.length_filter_le _ _) (by simp [hRawLen, m]))
  have hExtSubOut : ∀ k ∈ extKeys, k ∈ outM.map Prod.fst := by
    intro k hk
    have hf := (dedupStr_mem _ k).mp hk
    have ⟨hm, hnm⟩ := List.mem_filter.mp hf
    rcases List.mem_map.mp hm with ⟨kv, hkv, rfl⟩
    rcases List.getElem_of_mem hkv with ⟨j, hj, rfl⟩
    have hfs := (hRawSpec j hj (by omega)).1
    exact List.mem_map.mpr ⟨rawEx[j], List.mem_filter.mpr ⟨hfs, hnm⟩, rfl⟩
  have hExtLeOut : extKeys.length ≤ outM.length := by
    have := length_le_of_nodup_subset hExtNd hExtSubOut
    simpa using this
  let assign : List (Sum String Nat) := rawEx.map fun kv =>
    if M.contains kv.1 then Sum.inl kv.1 else Sum.inr (extKeys.idxOf kv.1)
  have hAlen : assign.length = m := by simp [assign, hRawLen, m]
  have hAmem : assign ∈ allObjAssigns S m oc.addEx := by
    rw [allObjAssigns_spec]
    refine ⟨hAlen, fun j h1 h2 => ?_⟩
    have hjr : j < rawEx.length := by simp [assign] at h1; exact h1
    have ⟨hfs, hnc, _⟩ := hRawSpec j hjr h2
    simp only [assign, List.getElem_map]
    cases hMc : M.contains rawEx[j].1 with
    | true =>
      simp only [↓reduceIte]
      have hkS : rawEx[j].1 ∈ S :=
        List.mem_filter.mpr ⟨List.contains_iff_mem.mp hMc, Value.lookupField_isSome_of_mem hfs⟩
      exact ⟨hkS, hnc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmemExt : rawEx[j].1 ∈ extKeys :=
        (dedupStr_mem _ _).mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨rawEx[j], List.getElem_mem hjr, rfl⟩,
          by rw [hMc]; rfl⟩)
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmemExt) hExtLeM
  let usedSlots := objUsedSlots m assign
  have hUsedLtExt : ∀ r ∈ usedSlots, r < extKeys.length := by
    intro r hr
    simp only [usedSlots, objUsedSlots, List.mem_filter, List.mem_range, List.any_eq_true] at hr
    rcases hr.2 with ⟨a, haMem, hmatch⟩
    rcases List.getElem_of_mem haMem with ⟨j, hj, rfl⟩
    have hjr : j < rawEx.length := by simp [assign] at hj; exact hj
    simp only [assign, List.getElem_map] at hmatch
    cases hMc : M.contains rawEx[j].1 with
    | true =>
      rw [List.contains_iff_mem] at hMc
      simp [hMc] at hmatch
    | false =>
      simp only [hMc, Bool.false_eq_true, ↓reduceIte] at hmatch
      have hEq : extKeys.idxOf rawEx[j].1 = r := beq_iff_eq.mp hmatch
      rw [← hEq]
      have hmemExt : rawEx[j].1 ∈ extKeys :=
        (dedupStr_mem _ _).mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨rawEx[j], List.getElem_mem hjr, rfl⟩,
          by rw [hMc]; rfl⟩)
      exact List.idxOf_lt_length_of_mem hmemExt
  have hUsedLeExt : usedSlots.length ≤ extKeys.length := by
    have hnd : usedSlots.Nodup := List.nodup_range.sublist List.filter_sublist
    have hsub : ∀ r ∈ usedSlots, r ∈ List.range extKeys.length :=
      fun r hr => List.mem_range.mpr (hUsedLtExt r hr)
    simpa using length_le_of_nodup_subset hnd hsub
  have hBaseLe : S.length + usedSlots.length ≤ fs0.length := by omega
  have hTotalLe : S.length + usedSlots.length + (oc.lo - (S.length + usedSlots.length)) ≤ fs0.length := by omega
  have hKeyMap : (mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S).isSome = true := by
    apply mapMOption_complete
    intro k hkS
    have ⟨hkM, hsome⟩ := List.mem_filter.mp hkS
    cases hl : Value.lookupField fs0 k with
    | none => rw [hl] at hsome; cases hsome
    | some v =>
      have hkv : (k, v) ∈ fs0 := Value.mem_of_lookupField hl
      apply hConjComp _ v (objKeyForms_depth hp ha hx assign k) (hwfVal0 (k, v) hkv)
      rw [List.all_eq_true]
      intro g hg
      simp only [objKeyForms, List.mem_append] at hg
      rcases hg with (hg1 | hg2) | hg3
      · rcases List.mem_filterMap.mp hg1 with ⟨⟨pk, f⟩, hpm, hso⟩
        split at hso
        · rename_i hbeq
          have hEq : pk = k := beq_iff_eq.mp hbeq
          subst hEq; injection hso with hfeq; subst hfeq
          have hp0 := hprops0 (pk, f) hpm
          rw [hl] at hp0; exact hp0
        · cases hso
      · rcases List.mem_filterMap.mp hg2 with ⟨⟨cov, f⟩, hpm, hso⟩
        split at hso
        · rename_i hnc
          injection hso with hfeq; subst hfeq
          have hcf : cov.contains k = false := by cases hc : cov.contains k <;> simp_all
          exact hadd0 (cov, f) hpm (k, v) hkv hcf
        · cases hso
      · rcases objAssignedKeyForms_mem_exists oc.addEx assign k g hAlen hg3 with ⟨j, h1, h2, hAj, hGj⟩
        have hjr : j < rawEx.length := by simp [assign] at h1; exact h1
        have ⟨hfs, _, hev⟩ := hRawSpec j hjr h2
        simp only [assign, List.getElem_map] at hAj
        cases hMc : M.contains rawEx[j].1 with
        | false =>
          rw [hMc] at hAj
          simp at hAj
        | true =>
          simp only [hMc, ↓reduceIte, Sum.inl.injEq] at hAj
          have hfs' : (k, rawEx[j].2) ∈ fs0 := by rw [← hAj]; exact hfs
          have hlk := Value.lookupField_eq_some_of_uniqueKeys hUniq0 hfs'
          rw [hl] at hlk
          injection hlk with hveq
          rw [← hGj, hveq]; exact hev
  have hSlotMap : (mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots).isSome = true := by
    apply mapMOption_complete
    intro r hrUsed
    have hrLt : r < extKeys.length := hUsedLtExt r hrUsed
    have hkOutM : extKeys[r] ∈ outM.map Prod.fst := hExtSubOut extKeys[r] (List.getElem_mem hrLt)
    rcases List.mem_map.mp hkOutM with ⟨kv, hkvOut, hkvK⟩
    rcases kv with ⟨k', v⟩
    dsimp only at hkvK
    have ⟨hkvFs, hkvNotM⟩ := List.mem_filter.mp hkvOut
    have hkvNotM' : k' ∉ M := fun hm => by
      have hc := List.contains_iff_mem.mpr hm
      rw [hc] at hkvNotM; cases hkvNotM
    apply hConjComp _ v (objExtraSlotForms_depth ha hx assign r) (hwfVal0 (k', v) hkvFs)
    rw [List.all_eq_true]
    intro g hg
    simp only [objExtraSlotForms, List.mem_append] at hg
    rcases hg with hg1 | hg2
    · rcases List.mem_map.mp hg1 with ⟨⟨cov, f⟩, hpm, rfl⟩
      have hnc : cov.contains k' = false := by
        cases hc : cov.contains k' with
        | false => rfl
        | true => exact absurd (mem_objMasterKeys_addUniv hpm (List.contains_iff_mem.mp hc)) hkvNotM'
      exact hadd0 (cov, f) hpm (k', v) hkvFs hnc
    · rcases objAssignedSlotForms_mem_exists oc.addEx assign r g hAlen hg2 with ⟨j, h1, h2, hAj, hGj⟩
      have hjr : j < rawEx.length := by simp [assign] at h1; exact h1
      have ⟨hfs, _, hev⟩ := hRawSpec j hjr h2
      simp only [assign, List.getElem_map] at hAj
      cases hMc : M.contains rawEx[j].1 with
      | true =>
        rw [hMc] at hAj
        simp at hAj
      | false =>
        simp only [hMc, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hAj
        have hidxLt : extKeys.idxOf rawEx[j].1 < extKeys.length := by rw [hAj]; exact hrLt
        have hgetIdx : extKeys[extKeys.idxOf rawEx[j].1]'hidxLt = rawEx[j].1 := List.getElem_idxOf hidxLt
        have hkeyEq : rawEx[j].1 = k' := by
          rw [hkvK, ← hgetIdx]
          simp only [hAj]
        have hfs' : (k', rawEx[j].2) ∈ fs0 := by rw [← hkeyEq]; exact hfs
        have hlk1 := Value.lookupField_eq_some_of_uniqueKeys hUniq0 hkvFs
        have hlk2 := Value.lookupField_eq_some_of_uniqueKeys hUniq0 hfs'
        rw [hlk1] at hlk2
        injection hlk2 with hveq
        rw [← hGj, hveq]; exact hev
  have hTryOk : (tryObjAssign rec oc M S assign).isSome = true := by
    unfold tryObjAssign
    dsimp only
    let hiOk := match oc.hi with | none => true | some h => decide (S.length + usedSlots.length + (oc.lo - (S.length + usedSlots.length)) ≤ h)
    have hHiOk : hiOk = true := by
      cases hH : oc.hi with
      | none => simp [hiOk, hH]
      | some hv => rw [hH] at hhi0; simp only [hiOk, hH]; exact decide_eq_true (by omega)
    change (if !hiOk then none
      else match mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S,
                 mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots with
      | some keyVals, some slotVals =>
          let mainFields := S.zip keyVals ++ (usedSlots.zip slotVals).map fun (r, v) => (freshKey M r, v)
          if (oc.lo - (S.length + usedSlots.length)) == 0 then some mainFields
          else match solveConj rec (oc.addUniv.map Prod.snd) with
            | some wPad => some (mainFields ++ (List.range (oc.lo - (S.length + usedSlots.length))).map fun i => (freshKey M (m + i), wPad))
            | none => none
      | _, _ => none).isSome = true
    rw [hHiOk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hmK : mapMOption (fun k => solveConj rec (objKeyForms oc assign k)) S with
    | none => rw [hmK] at hKeyMap; cases hKeyMap
    | some keyVals =>
      cases hmS : mapMOption (fun r => solveConj rec (objExtraSlotForms oc assign r)) usedSlots with
      | none => rw [hmS] at hSlotMap; cases hSlotMap
      | some slotVals =>
        dsimp only
        cases hp0 : (oc.lo - (S.length + usedSlots.length)) == 0 with
        | true => rfl
        | false =>
          have hOutPos : 0 < outM.length := by
            have hne : oc.lo - (S.length + usedSlots.length) ≠ 0 := by
              intro h0; rw [h0] at hp0; cases hp0
            omega
          let kvPad := outM[0]'hOutPos
          have hPadOut : kvPad ∈ outM := List.getElem_mem hOutPos
          have ⟨hPadFs, hPadNotM⟩ := List.mem_filter.mp hPadOut
          have hPadNotM' : kvPad.1 ∉ M := fun hm => by
            have hc := List.contains_iff_mem.mpr hm
            rw [hc] at hPadNotM; cases hPadNotM
          have hPadDepth : ∀ g ∈ oc.addUniv.map Prod.snd, g.depth + 1 ≤ d := by
            intro g hg; rcases List.mem_map.mp hg with ⟨p, hpm, rfl⟩; exact ha p hpm
          have hPadSat : (oc.addUniv.map Prod.snd).all (·.eval kvPad.2) = true := by
            rw [List.all_eq_true]
            intro g hg
            rcases List.mem_map.mp hg with ⟨⟨cov, f⟩, hpm, rfl⟩
            have hnc : cov.contains kvPad.1 = false := by
              cases hc : cov.contains kvPad.1 with
              | false => rfl
              | true => exact absurd (mem_objMasterKeys_addUniv hpm (List.contains_iff_mem.mp hc)) hPadNotM'
            exact hadd0 (cov, f) hpm kvPad hPadFs hnc
          have hPadOk := hConjComp _ kvPad.2 hPadDepth (hwfVal0 kvPad hPadFs) hPadSat
          cases hw : solveConj rec (oc.addUniv.map Prod.snd) with
          | none => rw [hw] at hPadOk; cases hPadOk
          | some _ => rfl
  have hSubOk : (solveObjSubset rec oc M S).isSome = true := by
    unfold solveObjSubset
    dsimp only
    have hReqOk : oc.req.all (fun k => S.contains k) = true := by
      rw [List.all_eq_true]
      intro k hk
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨mem_objMasterKeys_req hk, hreq0 k hk⟩)
    have hForbOk : oc.forb.all (fun k => !S.contains k) = true := by
      rw [List.all_eq_true]
      intro k hk
      rw [Bool.not_eq_true']
      cases hc : S.contains k with
      | false => rfl
      | true =>
        have hsome := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).2
        rw [hforb0 k hk] at hsome; cases hsome
    have hHiSubOk : (match oc.hi with | none => true | some h => decide (S.length ≤ h)) = true := by
      cases hH : oc.hi with
      | none => rfl
      | some hv => rw [hH] at hhi0; exact decide_eq_true (by omega)
    rw [hReqOk, hForbOk, hHiSubOk]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases htr : tryObjAssign rec oc M S assign with
    | none => rw [htr] at hTryOk; cases hTryOk
    | some fs =>
      cases hfs : (allObjAssigns S m oc.addEx).findSome? (tryObjAssign rec oc M S) with
      | some _ => rfl
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hfs assign hAmem
        rw [htr] at hnone; cases hnone
  unfold solveObjCube
  cases hs : solveObjSubset rec oc M S with
  | none => rw [hs] at hSubOk; cases hSubOk
  | some w =>
    cases hfind : (subsets M).findSome? (solveObjSubset rec oc M) with
    | some _ => rfl
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hfind S hSMem
      rw [hs] at hnone; cases hnone

/-! ### Section 5: Depth-Indexed Recursive Decider (`satForm`) & Headline Theorems -/

/-- Solve a single tag-partitioned DNF cube using recursive solver `rec` for strictly shallower
child formulas. -/
def solveCubeWith (rec : Form → Option Value) (tag : JsonTag) (cube : List Lit) : Option Value :=
  match findPosConst cube with
  | some c => solvePosConst tag cube c
  | none =>
      match tag with
      | .null => some .null
      | .bool => some (.bool false)
      | .num => solveNumCube cube
      | .str => solveStrCube cube
      | .arr => solveArrCube rec cube
      | .obj => solveObjCube rec cube

/-- Solve an arbitrary `Form` by partitioning over the 6 JSON tags, normalizing to DNF, and
solving each cube. -/
def solveFormWith (rec : Form → Option Value) (f : Form) : Option Value :=
  allTags.findSome? fun tag =>
    (toDNF tag true f).findSome? (solveCubeWith rec tag)

/-- Depth-indexed satisfiability decision procedure with constructive witness generation. -/
def satFormByDepth : Nat → Form → Option Value
  | 0, f => solveFormWith (fun _ => none) f
  | d + 1, f => solveFormWith (satFormByDepth d) f

/-- Constructive satisfiability decider for any `Form`. -/
def satForm (f : Form) : Option Value :=
  satFormByDepth f.depth f

private theorem solveCubeWith_sound {rec : Form → Option Value} {d : Nat}
    (hSound : ∀ f w, f.depth + 1 ≤ d → rec f = some w → w.WellFormed ∧ f.eval w = true)
    {tag : JsonTag} {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag tag = true)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {w : Value} (h : solveCubeWith rec tag cube = some w) :
    w.WellFormed ∧ valueTag w = tag ∧ cube.all (Lit.eval · w) = true := by
  unfold solveCubeWith at h
  cases hpc : findPosConst cube with
  | some c =>
    rw [hpc] at h; exact solvePosConst_sound h
  | none =>
    rw [hpc] at h
    cases tag with
    | null =>
      injection h with hw; subst hw
      exact ⟨by simp [Value.WellFormed], rfl, solveNull_complete_noPosConst htag hpc⟩
    | bool =>
      injection h with hw; subst hw
      exact ⟨by simp [Value.WellFormed], rfl, solveBool_complete_noPosConst htag hpc⟩
    | num => exact solveNumCube_sound h
    | str => exact solveStrCube_sound h
    | arr => exact solveArrCube_sound hSound htag hpc hd h
    | obj => exact solveObjCube_sound hSound htag hpc hd h

private theorem solveCubeWith_complete {rec : Form → Option Value} {d : Nat}
    (hComp : ∀ f v, f.depth + 1 ≤ d → v.WellFormed → f.eval v = true → (rec f).isSome = true)
    {tag : JsonTag} {cube : List Lit}
    (htag : ∀ l ∈ cube, l.matchesTag tag = true)
    (hd : ∀ l ∈ cube, l.childDepth ≤ d)
    {v : Value} (hwf : v.WellFormed) (hvTag : valueTag v = tag)
    (hsat : cube.all (Lit.eval · v) = true) :
    (solveCubeWith rec tag cube).isSome = true := by
  unfold solveCubeWith
  cases hpc : findPosConst cube with
  | some c =>
    exact solvePosConst_complete (findPosConst_eq_some_mem hpc) hwf hvTag hsat
  | none =>
    cases v with
    | null => simp only [valueTag] at hvTag; subst hvTag; rfl
    | bool _ => simp only [valueTag] at hvTag; subst hvTag; rfl
    | num x0 =>
      simp only [valueTag] at hvTag; subst hvTag
      exact solveNumCube_complete htag hpc hsat
    | str s0 =>
      simp only [valueTag] at hvTag; subst hvTag
      exact solveStrCube_complete htag hpc hsat
    | arr xs0 =>
      simp only [valueTag] at hvTag; subst hvTag
      exact solveArrCube_complete hComp htag hpc hd hwf hsat
    | obj fs0 =>
      simp only [valueTag] at hvTag; subst hvTag
      exact solveObjCube_complete hComp htag hpc hd hwf hsat

theorem satFormByDepth_sound :
    ∀ (d : Nat) (f : Form) (w : Value),
      f.depth ≤ d → satFormByDepth d f = some w → w.WellFormed ∧ f.eval w = true := by
  intro d
  induction d with
  | zero =>
    intro f w hfd h
    unfold satFormByDepth solveFormWith at h
    rcases List.exists_of_findSome?_eq_some h with ⟨tag, _, hcube⟩
    rcases List.exists_of_findSome?_eq_some hcube with ⟨cube, hcMem, hsol⟩
    have hprops := toDNF_props tag true f cube hcMem
    have ⟨hwf, hwTag, hcsat⟩ := solveCubeWith_sound (d := 0)
      (fun _ _ h0 => by omega) (fun l hl => (hprops l hl).1)
      (fun l hl => Nat.le_trans (hprops l hl).2 hfd) hsol
    refine ⟨hwf, ?_⟩
    have hdnf : dnfEval (toDNF tag true f) w = true :=
      List.any_eq_true.mpr ⟨cube, hcMem, hcsat⟩
    simpa [toDNF_eval tag true f hwf hwTag] using hdnf
  | succ d' ih =>
    intro f w hfd h
    unfold satFormByDepth solveFormWith at h
    rcases List.exists_of_findSome?_eq_some h with ⟨tag, _, hcube⟩
    rcases List.exists_of_findSome?_eq_some hcube with ⟨cube, hcMem, hsol⟩
    have hprops := toDNF_props tag true f cube hcMem
    have ⟨hwf, hwTag, hcsat⟩ := solveCubeWith_sound (d := d' + 1)
      (fun g wg hgd hrg => ih g wg (by omega) hrg)
      (fun l hl => (hprops l hl).1)
      (fun l hl => Nat.le_trans (hprops l hl).2 hfd) hsol
    refine ⟨hwf, ?_⟩
    have hdnf : dnfEval (toDNF tag true f) w = true :=
      List.any_eq_true.mpr ⟨cube, hcMem, hcsat⟩
    simpa [toDNF_eval tag true f hwf hwTag] using hdnf

theorem satFormByDepth_complete :
    ∀ (d : Nat) (f : Form) (v : Value),
      f.depth ≤ d → v.WellFormed → f.eval v = true → (satFormByDepth d f).isSome = true := by
  intro d
  induction d with
  | zero =>
    intro f v hfd hwf hev
    let tag := valueTag v
    have hdnf : dnfEval (toDNF tag true f) v = true := by
      rw [toDNF_eval tag true f hwf rfl]; exact hev
    rcases List.any_eq_true.mp hdnf with ⟨cube, hcMem, hcsat⟩
    have hprops := toDNF_props tag true f cube hcMem
    have hsol := solveCubeWith_complete (rec := fun _ => none) (d := 0)
      (fun _ _ h0 => by omega) (fun l hl => (hprops l hl).1)
      (fun l hl => Nat.le_trans (hprops l hl).2 hfd) hwf rfl hcsat
    unfold satFormByDepth solveFormWith
    cases hs : solveCubeWith (fun _ => none) tag cube with
    | none => rw [hs] at hsol; cases hsol
    | some w =>
      cases htc : (toDNF tag true f).findSome? (solveCubeWith (fun _ => none) tag) with
      | none =>
        have := List.findSome?_eq_none_iff.mp htc cube hcMem
        rw [hs] at this; cases this
      | some w2 =>
        cases hall : allTags.findSome? (fun t => (toDNF t true f).findSome? (solveCubeWith (fun _ => none) t)) with
        | some _ => rfl
        | none =>
          have := List.findSome?_eq_none_iff.mp hall tag (valueTag_mem_allTags v)
          rw [htc] at this; cases this
  | succ d' ih =>
    intro f v hfd hwf hev
    let tag := valueTag v
    have hdnf : dnfEval (toDNF tag true f) v = true := by
      rw [toDNF_eval tag true f hwf rfl]; exact hev
    rcases List.any_eq_true.mp hdnf with ⟨cube, hcMem, hcsat⟩
    have hprops := toDNF_props tag true f cube hcMem
    have hsol := solveCubeWith_complete (rec := satFormByDepth d') (d := d' + 1)
      (fun g vg hgd hwg hge => ih g vg (by omega) hwg hge)
      (fun l hl => (hprops l hl).1)
      (fun l hl => Nat.le_trans (hprops l hl).2 hfd) hwf rfl hcsat
    unfold satFormByDepth solveFormWith
    cases hs : solveCubeWith (satFormByDepth d') tag cube with
    | none => rw [hs] at hsol; cases hsol
    | some w =>
      cases htc : (toDNF tag true f).findSome? (solveCubeWith (satFormByDepth d') tag) with
      | none =>
        have := List.findSome?_eq_none_iff.mp htc cube hcMem
        rw [hs] at this; cases this
      | some w2 =>
        cases hall : allTags.findSome? (fun t => (toDNF t true f).findSome? (solveCubeWith (satFormByDepth d') t)) with
        | some _ => rfl
        | none =>
          have := List.findSome?_eq_none_iff.mp hall tag (valueTag_mem_allTags v)
          rw [htc] at this; cases this

/-- **Soundness of `satForm`**: every witness returned by `satForm f` is `WellFormed` and
satisfies `f`. -/
theorem satForm_sound {f : Form} {w : Value} (h : satForm f = some w) :
    w.WellFormed ∧ f.eval w = true :=
  satFormByDepth_sound f.depth f w (Nat.le_refl _) h

/-- **Completeness of `satForm`**: if `f` has any `WellFormed` satisfying value, `satForm f`
returns `some w`. -/
theorem satForm_complete {f : Form} {v : Value} (hwf : v.WellFormed) (hev : f.eval v = true) :
    (satForm f).isSome = true :=
  satFormByDepth_complete f.depth f v (Nat.le_refl _) hwf hev

/-- **Exact Decision Equivalence for `satForm`**: `(satForm f).isSome = true` iff `f` is
satisfiable by a `WellFormed` JSON value. -/
theorem satForm_isSome_iff (f : Form) :
    (satForm f).isSome = true ↔ ∃ v : Value, v.WellFormed ∧ f.eval v = true := by
  constructor
  · intro h
    cases hs : satForm f with
    | none => rw [hs] at h; cases h
    | some w => exact ⟨w, satForm_sound hs⟩
  · rintro ⟨v, hwf, hev⟩
    exact satForm_complete hwf hev

/-! ### Public Decision Procedure API: Satisfiability, Subsumption & Semantic Equivalence -/

/-- Result of the verified JSON Schema satisfiability decision procedure. -/
inductive SatResult where
  | sat (witness : Value)
  | unsat
deriving Repr

/-- **Constructive Satisfiability & Witness Generation Decision Procedure**: returns `.sat w`
with a concrete `WellFormed` JSON witness `w` when `s` is satisfiable, or `.unsat` when no
`WellFormed` JSON value satisfies `s`. -/
def decideSat (s : Schema) : SatResult :=
  match satForm (lowerSchema s) with
  | some w => .sat w
  | none => .unsat

/-- **Subsumption Decision Procedure**: returns `true` iff every `WellFormed` JSON value
validating `s1` also validates `s2` (decided via unsatisfiability of `s1 ∧ ¬s2`). -/
def decideSubsumes (s1 s2 : Schema) : Bool :=
  (satForm (Form.and (lowerSchema s1) (Form.not (lowerSchema s2)))).isNone

/-- **Counterexample-Generating Subsumption Check**: returns `none` iff `s1` is subsumed by `s2`,
or `some w` with a concrete `WellFormed` counterexample satisfying `s1` and failing `s2`. -/
def findSubsumptionCounterexample (s1 s2 : Schema) : Option Value :=
  satForm (Form.and (lowerSchema s1) (Form.not (lowerSchema s2)))

/-- **Semantic Equivalence Decision Procedure**: returns `true` iff `s1` and `s2` accept the
exact same set of `WellFormed` JSON values. -/
def decideEquiv (s1 s2 : Schema) : Bool :=
  decideSubsumes s1 s2 && decideSubsumes s2 s1

/-- Satisfiability of a closed schema over `WellFormed` JSON values (unique object keys). -/
def SatisfiableWF (spec : Specification) (s : Schema) : Prop :=
  ∃ v : Value, v.WellFormed ∧ ValidatesClosed spec s v

/-- Semantic subsumption (`s1 ⊑ s2`) over all `WellFormed` JSON values. -/
def SchemaSubsumesWF (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, v.WellFormed → ValidatesClosed spec s1 v → ValidatesClosed spec s2 v

/-- Semantic equivalence (`s1 ≡ s2`) over all `WellFormed` JSON values. -/
def SchemaEquivWF (spec : Specification) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, v.WellFormed → (ValidatesClosed spec s1 v ↔ ValidatesClosed spec s2 v)

/-- **Witness Soundness of `decideSat`**: if `decideSat s = .sat w`, then `w` is a `WellFormed`
JSON value satisfying `ValidatesClosed spec s w`. -/
theorem decideSat_sat (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true)
    {w : Value} (h : decideSat s = .sat w) :
    w.WellFormed ∧ ValidatesClosed spec s w := by
  unfold decideSat at h
  cases hs : satForm (lowerSchema s) with
  | none => rw [hs] at h; cases h
  | some w' =>
    rw [hs] at h; injection h with hw; subst hw
    have ⟨hwf, hev⟩ := satForm_sound hs
    exact ⟨hwf, (lowerSchema_eval_iff_validatesClosed spec happ hval s hdec w').mp hev⟩

/-- **Refutation Completeness of `decideSat`**: if `decideSat s = .unsat`, then NO `WellFormed`
JSON value validates `s`. -/
theorem decideSat_unsat (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true)
    (h : decideSat s = .unsat) :
    ¬SatisfiableWF spec s := by
  rintro ⟨v, hwf, hvalid⟩
  have hev := (lowerSchema_eval_iff_validatesClosed spec happ hval s hdec v).mpr hvalid
  have hsome := satForm_complete hwf hev
  unfold decideSat at h
  cases hs : satForm (lowerSchema s) with
  | none => rw [hs] at hsome; cases hsome
  | some _ => rw [hs] at h; cases h

/-- **Exact Satisfiability Theorem**: `decideSat` decides `SatisfiableWF` with zero false
positives and zero false negatives across the full 28-keyword decidable fragment. -/
theorem decideSat_iff (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true) :
    (match decideSat s with | .sat _ => true | .unsat => false) = true ↔
      SatisfiableWF spec s := by
  cases h : decideSat s with
  | sat w =>
    simp only [true_iff]
    exact ⟨w, decideSat_sat spec happ hval s hdec h⟩
  | unsat =>
    simp only [Bool.false_eq_true, false_iff]
    exact decideSat_unsat spec happ hval s hdec h

/-- **Soundness & Completeness of `findSubsumptionCounterexample`**: returns `some w` with a
genuine `WellFormed` counterexample (`ValidatesClosed spec s1 w ∧ ¬ValidatesClosed spec s2 w`)
iff `¬SchemaSubsumesWF spec s1 s2`. -/
theorem findSubsumptionCounterexample_some (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true)
    {w : Value} (h : findSubsumptionCounterexample s1 s2 = some w) :
    w.WellFormed ∧ ValidatesClosed spec s1 w ∧ ¬ValidatesClosed spec s2 w := by
  have ⟨hwf, hev⟩ := satForm_sound h
  simp only [Form.eval, Bool.and_eq_true, Bool.not_eq_true'] at hev
  refine ⟨hwf, (lowerSchema_eval_iff_validatesClosed spec happ hval s1 hdec1 w).mp hev.1, fun hv2 => ?_⟩
  have ht := (lowerSchema_eval_iff_validatesClosed spec happ hval s2 hdec2 w).mpr hv2
  rw [hev.2] at ht; cases ht

/-- **Exact Subsumption Decision Theorem**: `decideSubsumes s1 s2 = true` iff `s1` is
semantically subsumed by `s2` over all `WellFormed` JSON values. -/
theorem decideSubsumes_iff (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideSubsumes s1 s2 = true ↔ SchemaSubsumesWF spec s1 s2 := by
  unfold decideSubsumes
  constructor
  · intro hnone v hwf hv1
    have h1 := (lowerSchema_eval_iff_validatesClosed spec happ hval s1 hdec1 v).mpr hv1
    cases h2 : (lowerSchema s2).eval v with
    | true => exact (lowerSchema_eval_iff_validatesClosed spec happ hval s2 hdec2 v).mp h2
    | false =>
      have hboth : (Form.and (lowerSchema s1) (Form.not (lowerSchema s2))).eval v = true := by
        simp [Form.eval, h1, h2]
      have hsome := satForm_complete hwf hboth
      cases hs : satForm (Form.and (lowerSchema s1) (Form.not (lowerSchema s2))) with
      | none => rw [hs] at hsome; cases hsome
      | some _ => rw [hs] at hnone; cases hnone
  · intro hsub
    cases hs : satForm (Form.and (lowerSchema s1) (Form.not (lowerSchema s2))) with
    | none => rfl
    | some w =>
      have ⟨hwf, hv1, hnv2⟩ := findSubsumptionCounterexample_some spec happ hval s1 s2 hdec1 hdec2 hs
      exact absurd (hsub w hwf hv1) hnv2

/-- **Exact Semantic Equivalence Decision Theorem**: `decideEquiv s1 s2 = true` iff `s1` and
`s2` accept the exact same set of `WellFormed` JSON values. -/
theorem decideEquiv_iff (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideEquiv s1 s2 = true ↔ SchemaEquivWF spec s1 s2 := by
  unfold decideEquiv
  rw [Bool.and_eq_true, decideSubsumes_iff spec happ hval s1 s2 hdec1 hdec2,
      decideSubsumes_iff spec happ hval s2 s1 hdec2 hdec1]
  constructor
  · rintro ⟨h12, h21⟩ v hwf
    exact ⟨h12 v hwf, h21 v hwf⟩
  · intro heq
    exact ⟨fun v hwf hv1 => (heq v hwf).mp hv1, fun v hwf hv2 => (heq v hwf).mpr hv2⟩

/-- `Decidable` instance for `SatisfiableWF` on the decidable fragment. -/
def decidableSatisfiableWF (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true) :
    Decidable (SatisfiableWF spec s) :=
  match h : decideSat s with
  | .sat w => isTrue ⟨w, decideSat_sat spec happ hval s hdec h⟩
  | .unsat => isFalse (decideSat_unsat spec happ hval s hdec h)

/-- `Decidable` instance for `SchemaSubsumesWF` on the decidable fragment. -/
def decidableSchemaSubsumesWF (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    Decidable (SchemaSubsumesWF spec s1 s2) :=
  if h : decideSubsumes s1 s2 = true then
    isTrue ((decideSubsumes_iff spec happ hval s1 s2 hdec1 hdec2).mp h)
  else
    isFalse fun hsub => h ((decideSubsumes_iff spec happ hval s1 s2 hdec1 hdec2).mpr hsub)

/-- `Decidable` instance for `SchemaEquivWF` on the decidable fragment. -/
def decidableSchemaEquivWF (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    Decidable (SchemaEquivWF spec s1 s2) :=
  if h : decideEquiv s1 s2 = true then
    isTrue ((decideEquiv_iff spec happ hval s1 s2 hdec1 hdec2).mp h)
  else
    isFalse fun heq => h ((decideEquiv_iff spec happ hval s1 s2 hdec1 hdec2).mpr heq)

/-! #### Draft 2020-12 and JSON Schema v1 Specializations -/

theorem decideSat_sat_draft202012 (s : Schema) (hdec : isDecidableFragment s = true)
    {w : Value} (h : decideSat s = .sat w) :
    w.WellFormed ∧ ValidatesClosed Specification.draft202012 s w :=
  decideSat_sat Specification.draft202012 rfl rfl s hdec h

theorem decideSat_unsat_draft202012 (s : Schema) (hdec : isDecidableFragment s = true)
    (h : decideSat s = .unsat) :
    ¬SatisfiableWF Specification.draft202012 s :=
  decideSat_unsat Specification.draft202012 rfl rfl s hdec h

theorem decideSubsumes_iff_draft202012 (s1 s2 : Schema)
    (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideSubsumes s1 s2 = true ↔ SchemaSubsumesWF Specification.draft202012 s1 s2 :=
  decideSubsumes_iff Specification.draft202012 rfl rfl s1 s2 hdec1 hdec2

theorem decideEquiv_iff_draft202012 (s1 s2 : Schema)
    (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideEquiv s1 s2 = true ↔ SchemaEquivWF Specification.draft202012 s1 s2 :=
  decideEquiv_iff Specification.draft202012 rfl rfl s1 s2 hdec1 hdec2

theorem decideSat_sat_v1 (s : Schema) (hdec : isDecidableFragment s = true)
    {w : Value} (h : decideSat s = .sat w) :
    w.WellFormed ∧ ValidatesClosed Specification.v1 s w :=
  decideSat_sat Specification.v1 rfl rfl s hdec h

theorem decideSat_unsat_v1 (s : Schema) (hdec : isDecidableFragment s = true)
    (h : decideSat s = .unsat) :
    ¬SatisfiableWF Specification.v1 s :=
  decideSat_unsat Specification.v1 rfl rfl s hdec h

theorem decideSubsumes_iff_v1 (s1 s2 : Schema)
    (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideSubsumes s1 s2 = true ↔ SchemaSubsumesWF Specification.v1 s1 s2 :=
  decideSubsumes_iff Specification.v1 rfl rfl s1 s2 hdec1 hdec2

theorem decideEquiv_iff_v1 (s1 s2 : Schema)
    (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideEquiv s1 s2 = true ↔ SchemaEquivWF Specification.v1 s1 s2 :=
  decideEquiv_iff Specification.v1 rfl rfl s1 s2 hdec1 hdec2

end Jsonschema.Decide
