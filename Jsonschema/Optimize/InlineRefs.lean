module

public import Jsonschema.Optimize.Simplify

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec

/-!
# Formally Verified Acyclic Local `$defs` / `$ref` Inlining

Inlines acyclic local `#/$defs/<name>` references into a ref-free, annotation-free schema
so schemas using `$defs` + `$ref` automatically qualify for the verified `simplify` +
`CompiledValidator` fast path!

Key theorems:
- `inlineRefs_preserves_mayNeed`: every inlined schema has `mayNeedAnnotations = false`.
- `inlineRefs_preserves_noVocab`: every inlined schema has `noSubVocabSwitch = true`.
- `evalFuel_inlineRefs_eq`: evaluating the original schema with `$ref`s produces the exact
  same validity as `evalFastNoAnnot` on the inlined schema.
- `inlineLocalDefs_iff_validates`: master soundness & completeness theorem against `Spec.Validates`.
-/

/-! ### 1. Proof-Carrying `Option` Combinators & Helper Lemmas -/

def optMapOptH {α β : Type} : (x : Option α) → (∀ a, x = some a → Option β) → Option (Option β)
  | none, _ => some none
  | some a, f => (f a rfl).map some

def listMapOptH {α β : Type} : (xs : List α) → (∀ x ∈ xs, Option β) → Option (List β)
  | [], _ => some []
  | x :: rest, f =>
    match f x List.mem_cons_self with
    | none => none
    | some b =>
      match listMapOptH rest (fun y hy => f y (List.mem_cons_of_mem _ hy)) with
      | none => none
      | some bs => some (b :: bs)

def assocMapOptH {α β : Type} :
    (ps : List (String × α)) → (∀ p ∈ ps, Option β) → Option (List (String × β))
  | [], _ => some []
  | p :: rest, f =>
    match f p List.mem_cons_self with
    | none => none
    | some b =>
      match assocMapOptH rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | none => none
      | some bs => some ((p.1, b) :: bs)

/-- Pointwise binary relation on two lists of equal length. -/
inductive PairwiseRel {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : PairwiseRel P [] []
  | cons {a b xs ys} : P a b → PairwiseRel P xs ys → PairwiseRel P (a :: xs) (b :: ys)

private theorem listMapOptH_forall2 {α β : Type} {xs : List α} {ys : List β}
    {f : ∀ x ∈ xs, Option β} (h : listMapOptH xs f = some ys) :
    ∀ (P : α → β → Prop),
      (∀ x (hx : x ∈ xs) y, f x hx = some y → P x y) →
      PairwiseRel P xs ys := by
  induction xs generalizing ys with
  | nil =>
    intro P _
    simp only [listMapOptH, Option.some.injEq] at h
    subst h
    exact PairwiseRel.nil
  | cons x rest ih =>
    intro P hP
    unfold listMapOptH at h
    cases hfx : f x List.mem_cons_self with
    | none => rw [hfx] at h; cases h
    | some b =>
      rw [hfx] at h
      cases hrest : listMapOptH rest (fun y hy => f y (List.mem_cons_of_mem _ hy)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h
        injection h with hys
        subst hys
        exact PairwiseRel.cons
          (hP x List.mem_cons_self b hfx)
          (ih hrest P fun z hz w hw => hP z (List.mem_cons_of_mem _ hz) w hw)

private theorem assocMapOptH_forall2 {α β : Type} {ps : List (String × α)} {qs : List (String × β)}
    {f : ∀ p ∈ ps, Option β} (h : assocMapOptH ps f = some qs) :
    ∀ (P : String × α → String × β → Prop),
      (∀ p (hp : p ∈ ps) b, f p hp = some b → P p (p.1, b)) →
      PairwiseRel P ps qs := by
  induction ps generalizing qs with
  | nil =>
    intro P _
    simp only [assocMapOptH, Option.some.injEq] at h
    subst h
    exact PairwiseRel.nil
  | cons p rest ih =>
    intro P hP
    unfold assocMapOptH at h
    cases hfp : f p List.mem_cons_self with
    | none => rw [hfp] at h; cases h
    | some b =>
      rw [hfp] at h
      cases hrest : assocMapOptH rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h
        injection h with hqs
        subst hqs
        exact PairwiseRel.cons
          (hP p List.mem_cons_self b hfp)
          (ih hrest P fun q hq w hw => hP q (List.mem_cons_of_mem _ hq) w hw)

private theorem forall2_length {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairwiseRel P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem forall2_all_eq {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {p : α → Bool} {q : β → Bool}
    (h : PairwiseRel P xs ys) (hpq : ∀ x y, P x y → p x = q y) :
    xs.all p = ys.all q := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp only [List.all_cons, hpq _ _ hxy, ih]

private theorem forall2_any_eq {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {p : α → Bool} {q : β → Bool}
    (h : PairwiseRel P xs ys) (hpq : ∀ x y, P x y → p x = q y) :
    xs.any p = ys.any q := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp only [List.any_cons, hpq _ _ hxy, ih]

private theorem forall2_countP_eq {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {p : α → Bool} {q : β → Bool}
    (h : PairwiseRel P xs ys) (hpq : ∀ x y, P x y → p x = q y) :
    xs.countP p = ys.countP q := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp only [List.countP_cons, hpq _ _ hxy, ih]

private theorem forall2_prefixItems_eq {P : Schema → Schema → Prop}
    {ps ps' : List Schema} {f g : Schema → Value → Bool} {xs : List Value}
    (h : PairwiseRel P ps ps') (hfg : ∀ s s' x, P s s' → f s x = g s' x) :
    prefixItemsFast f ps xs = prefixItemsFast g ps' xs := by
  induction h generalizing xs with
  | nil => rfl
  | cons hss _ ih =>
    cases xs with
    | nil => rfl
    | cons x rxs => simp only [prefixItemsFast, hfg _ _ x hss, ih]

private theorem forall2_mem_left {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairwiseRel P xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, P x y := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hxy _ ih =>
    intro z hz
    cases hz with
    | head => exact ⟨_, List.mem_cons_self, hxy⟩
    | tail _ hrest =>
      rcases ih z hrest with ⟨w, hw, hzw⟩
      exact ⟨w, List.mem_cons_of_mem _ hw, hzw⟩

private theorem forall2_mem_right {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairwiseRel P xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, P x y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons hxy _ ih =>
    intro w hw
    cases hw with
    | head => exact ⟨_, List.mem_cons_self, hxy⟩
    | tail _ hrest =>
      rcases ih w hrest with ⟨z, hz, hzw⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, hzw⟩

/-! ### 2. Acyclic Local `$ref` Inliner (`inlineRefs` & `inlineLocalDefs`) -/

/--
Recursively inline acyclic local `$ref`s (via `lookup`) up to `refFuel` expansions.
- When `isRoot = false`, rejects nodes with `$id` (so no subschema can switch base URI/vocabularies).
- Always rejects `$dynamicRef`, `unevaluatedItems`, and `unevaluatedProperties`.
- Replaces `{ "$ref": r, ... }` by adding the inlined target to `allOf` and clearing `ref` & `defs`.
-/
def inlineRefs (isRoot : Bool) (lookup : String → Option Schema) (refFuel : Nat) (s : Schema) :
    Option Schema :=
  match s with
  | .bool b => some (.bool b)
  | .obj o =>
    if !isRoot && o.id.isSome then none
    else if o.dynamicRef.isSome || o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome then none
    else
      let refTargetOpt : Option (Option Schema) :=
        match o.ref with
        | none => some none
        | some r =>
          match refFuel with
          | 0 => none
          | refFuel' + 1 =>
            match lookup r with
            | none => none
            | some target => (inlineRefs false lookup refFuel' target).map some
      match refTargetOpt with
      | none => none
      | some refTarget? =>
        match
          optMapOptH o.allOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_allOf_lt h hm; inlineRefs false lookup refFuel sub),
          optMapOptH o.anyOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_anyOf_lt h hm; inlineRefs false lookup refFuel sub),
          optMapOptH o.oneOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_oneOf_lt h hm; inlineRefs false lookup refFuel sub),
          optMapOptH o.«not» (fun sub h => have := obj_size_not_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.«if» (fun sub h => have := obj_size_if_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.«then» (fun sub h => have := obj_size_then_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.«else» (fun sub h => have := obj_size_else_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.dependentSchemas (fun ps h => assocMapOptH ps fun p hm => have := obj_size_dep_lt h hm; inlineRefs false lookup refFuel p.2),
          optMapOptH o.prefixItems (fun ss h => listMapOptH ss fun sub hm => have := obj_size_prefix_lt h hm; inlineRefs false lookup refFuel sub),
          optMapOptH o.items (fun sub h => have := obj_size_items_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.contains (fun sub h => have := obj_size_contains_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.properties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_props_lt h hm; inlineRefs false lookup refFuel p.2),
          optMapOptH o.patternProperties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_patProps_lt h hm; inlineRefs false lookup refFuel p.2),
          optMapOptH o.additionalProperties (fun sub h => have := obj_size_addProps_lt h; inlineRefs false lookup refFuel sub),
          optMapOptH o.propertyNames (fun sub h => have := obj_size_propNames_lt h; inlineRefs false lookup refFuel sub)
        with
        | some allOf', some anyOf', some oneOf', some not', some if', some then', some else',
          some dep', some pre', some items', some cont', some props', some patProps', some addProps', some pn' =>
          let finalAllOf :=
            match refTarget? with
            | none => allOf'
            | some t' => some (t' :: allOf'.getD [])
          some (.obj { o with
            ref := none
            defs := []
            allOf := finalAllOf
            anyOf := anyOf'
            oneOf := oneOf'
            «not» := not'
            «if» := if'
            «then» := then'
            «else» := else'
            dependentSchemas := dep'
            prefixItems := pre'
            items := items'
            contains := cont'
            properties := props'
            patternProperties := patProps'
            additionalProperties := addProps'
            propertyNames := pn'
          })
        | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
termination_by (refFuel, s.size)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  all_goals exact Prod.Lex.right _ this

/-- Check that no proper subschema (including inside `$defs`) defines `$id`.
This guarantees crawling `root` produces zero embedded subresources, so `root` is never
shadowed in the `Registry`! -/
def hasNoSubId : Schema → Bool
  | .bool _ => true
  | .obj o => checkAllSubschemasObj schemaHasNoId o

/-- Maximum expanded AST node count budget before aborting local `$ref` inlining (so exponential
`$defs` DAGs abort in microseconds and route straight to the verified Tier-3 `CompiledProgram`
node-table IR). -/
def maxInlineBudget : Nat := 4096

def foldBudgetOpt {α : Type} (b? : Option Nat) (x : Option α)
    (f : ∀ a, x = some a → Nat → Option Nat) : Option Nat :=
  match b?, x with
  | none, _ => none
  | some b, none => some b
  | some b, some a => f a rfl b

def foldBudgetList {α : Type} (b? : Option Nat) (xs : List α)
    (f : ∀ a ∈ xs, Nat → Option Nat) : Option Nat :=
  match b?, xs with
  | none, _ => none
  | some b, [] => some b
  | some b, a :: rest =>
    foldBudgetList (f a List.mem_cons_self b) rest (fun y hy => f y (List.mem_cons_of_mem _ hy))

def foldBudgetAssoc {α : Type} (b? : Option Nat) (ps : List (String × α))
    (f : ∀ p ∈ ps, Nat → Option Nat) : Option Nat :=
  match b?, ps with
  | none, _ => none
  | some b, [] => some b
  | some b, p :: rest =>
    foldBudgetAssoc (f p List.mem_cons_self b) rest (fun q hq => f q (List.mem_cons_of_mem _ hq))

/-- Fast budget-bounded pre-pass checking whether expanding local `$ref`s stays within `budget`
AST nodes, returning remaining budget (`some rem`) or `none` as soon as the budget is exhausted. -/
def checkInlineBudget (lookup : String → Option Schema) (refFuel : Nat) (budget : Nat)
    (s : Schema) : Option Nat :=
  match budget with
  | 0 => none
  | rem + 1 =>
    match s with
    | .bool _ => some rem
    | .obj o =>
      let b0 :=
        match o.ref with
        | none => some rem
        | some r =>
          match refFuel with
          | 0 => none
          | refFuel' + 1 =>
            match lookup r with
            | none => none
            | some target => checkInlineBudget lookup refFuel' rem target
      let b1 := foldBudgetOpt b0 o.allOf fun ss h b =>
        foldBudgetList (some b) ss fun sub hm b' => have := obj_size_allOf_lt h hm; checkInlineBudget lookup refFuel b' sub
      let b2 := foldBudgetOpt b1 o.anyOf fun ss h b =>
        foldBudgetList (some b) ss fun sub hm b' => have := obj_size_anyOf_lt h hm; checkInlineBudget lookup refFuel b' sub
      let b3 := foldBudgetOpt b2 o.oneOf fun ss h b =>
        foldBudgetList (some b) ss fun sub hm b' => have := obj_size_oneOf_lt h hm; checkInlineBudget lookup refFuel b' sub
      let b4 := foldBudgetOpt b3 o.«not» fun sub h b => have := obj_size_not_lt h; checkInlineBudget lookup refFuel b sub
      let b5 := foldBudgetOpt b4 o.«if» fun sub h b => have := obj_size_if_lt h; checkInlineBudget lookup refFuel b sub
      let b6 := foldBudgetOpt b5 o.«then» fun sub h b => have := obj_size_then_lt h; checkInlineBudget lookup refFuel b sub
      let b7 := foldBudgetOpt b6 o.«else» fun sub h b => have := obj_size_else_lt h; checkInlineBudget lookup refFuel b sub
      let b8 := foldBudgetOpt b7 o.dependentSchemas fun ps h b =>
        foldBudgetAssoc (some b) ps fun p hm b' => have := obj_size_dep_lt h hm; checkInlineBudget lookup refFuel b' p.2
      let b9 := foldBudgetOpt b8 o.prefixItems fun ss h b =>
        foldBudgetList (some b) ss fun sub hm b' => have := obj_size_prefix_lt h hm; checkInlineBudget lookup refFuel b' sub
      let b10 := foldBudgetOpt b9 o.items fun sub h b => have := obj_size_items_lt h; checkInlineBudget lookup refFuel b sub
      let b11 := foldBudgetOpt b10 o.contains fun sub h b => have := obj_size_contains_lt h; checkInlineBudget lookup refFuel b sub
      let b12 := foldBudgetOpt b11 o.properties fun ps h b =>
        foldBudgetAssoc (some b) ps fun p hm b' => have := obj_size_props_lt h hm; checkInlineBudget lookup refFuel b' p.2
      let b13 := foldBudgetOpt b12 o.patternProperties fun ps h b =>
        foldBudgetAssoc (some b) ps fun p hm b' => have := obj_size_patProps_lt h hm; checkInlineBudget lookup refFuel b' p.2
      let b14 := foldBudgetOpt b13 o.additionalProperties fun sub h b => have := obj_size_addProps_lt h; checkInlineBudget lookup refFuel b sub
      foldBudgetOpt b14 o.propertyNames fun sub h b => have := obj_size_propNames_lt h; checkInlineBudget lookup refFuel b sub
termination_by (refFuel, s.size)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  all_goals exact Prod.Lex.right _ this

/-- Top-level verified local `$defs` / `$ref` inliner for a root schema.
Aborts in `O(maxInlineBudget)` time on exponential `$defs` DAGs so they compile straight to
Tier-3 `CompiledProgram`. -/
def inlineLocalDefs (root : Schema) (maxRefDepth : Nat := 16) : Option Schema :=
  if hasNoSubId root &&
      (checkInlineBudget (Registry.localRefLookup root) maxRefDepth maxInlineBudget root).isSome then
    inlineRefs true (Registry.localRefLookup root) maxRefDepth root
  else
    none

/-! ### 3. Structural Invariant Proofs (`mayNeedAnnotations = false`, `noVocabSwitch = true`) -/

private theorem optMapOptH_some {α β : Type} {x : Option α} {y : Option β}
    {f : ∀ a, x = some a → Option β} (h : optMapOptH x f = some y) :
    (x = none ∧ y = none) ∨ ∃ a, ∃ (ha : x = some a), ∃ b, y = some b ∧ f a ha = some b := by
  cases x with
  | none =>
    simp only [optMapOptH, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | some a =>
    simp only [optMapOptH, Option.map] at h
    cases hf : f a rfl with
    | none => rw [hf] at h; cases h
    | some b =>
      rw [hf] at h
      injection h with hy
      exact Or.inr ⟨a, rfl, b, hy.symm, hf⟩

private theorem listMayNeed_of_forall {ss : List Schema}
    (h : ∀ s ∈ ss, s.mayNeedAnnotations = false) : Schema.listMayNeed ss = false := by
  induction ss with
  | nil => rfl
  | cons x rest ih =>
    simp only [Schema.listMayNeed, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Bool.or_self]

private theorem assocMayNeed_of_forall {ps : List (String × Schema)}
    (h : ∀ p ∈ ps, p.2.mayNeedAnnotations = false) : Schema.assocMayNeed ps = false := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, x⟩
    simp only [Schema.assocMayNeed, h (k, x) List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), Bool.or_self]

/--
Every schema produced by `inlineRefs` has `mayNeedAnnotations = false`, `noSubVocabSwitch = true`,
and when `isRoot = false`, `noVocabSwitch = true` and `schemaHasNoId s = true`.
-/
theorem inlineRefs_invariants (isRoot : Bool) (lookup : String → Option Schema)
    (refFuel : Nat) (s s' : Schema)
    (h : inlineRefs isRoot lookup refFuel s = some s') :
    s'.mayNeedAnnotations = false ∧
    noSubVocabSwitch s' = true ∧
    (isRoot = false → noVocabSwitch s' = true ∧ schemaHasNoId s = true) := by
  have hstrong : ∀ (rf : Nat) (sz : Nat) (isRoot : Bool) (s s' : Schema),
      s.size ≤ sz → inlineRefs isRoot lookup rf s = some s' →
      s'.mayNeedAnnotations = false ∧
      noSubVocabSwitch s' = true ∧
      (isRoot = false → noVocabSwitch s' = true ∧ schemaHasNoId s = true) := by
    intro rf
    induction rf with
    | zero =>
      intro sz
      induction sz with
      | zero => intro _ s _ hle _; have := Schema.size_pos s; omega
      | succ k ihsz =>
        intro isRoot s s' hle hinl
        cases s with
        | bool b =>
          rw [inlineRefs.eq_def] at hinl
          injection hinl with hs'; subst hs'
          exact ⟨rfl, rfl, fun _ => ⟨noVocabSwitch_bool b, rfl⟩⟩
        | obj o =>
          rw [inlineRefs.eq_def] at hinl
          dsimp only at hinl
          split at hinl; · cases hinl
          rename_i hIdOk
          split at hinl; · cases hinl
          rename_i hNoSpec
          have hSpecBool : o.dynamicRef.isSome = false ∧ o.unevaluatedItems.isSome = false ∧
              o.unevaluatedProperties.isSome = false := by
            cases h1 : o.dynamicRef.isSome <;> cases h2 : o.unevaluatedItems.isSome <;>
              cases h3 : o.unevaluatedProperties.isSome <;> simp_all
          have hRefNone : o.ref = none := by
            cases hr : o.ref with
            | none => rfl
            | some r => simp [hr] at hinl
          simp only [hRefNone] at hinl
          split at hinl
          case h_2 => cases hinl
          rename_i allOf' anyOf' oneOf' not' if' then' else' dep' pre' items' cont' props' patProps' addProps' pn'
            heqAll heqAny heqOne heqNot heqIf heqThen heqElse heqDep heqPre heqIt heqCont heqProp heqPat heqAdd heqPn
          injection hinl with hs'; subst hs'
          have ihSub : ∀ sub sub', sub.size < (Schema.obj o).size →
              inlineRefs false lookup 0 sub = some sub' →
              sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true := fun sub sub' hlt hsub => by
            have := ihsz false sub sub' (by omega) hsub
            exact ⟨this.1, (this.2.2 rfl).1⟩
          have hAll : Schema.optListMayNeed allOf' = false ∧ optBool allOf' (·.all noVocabSwitch) = true := by
            rcases optMapOptH_some heqAll with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                (fun sub hm sub' hsub => ihSub sub sub' (obj_size_allOf_lt hss hm) hsub)
              exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                     List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
          have hAny : Schema.optListMayNeed anyOf' = false ∧ optBool anyOf' (·.all noVocabSwitch) = true := by
            rcases optMapOptH_some heqAny with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                (fun sub hm sub' hsub => ihSub sub sub' (obj_size_anyOf_lt hss hm) hsub)
              exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                     List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
          have hOne : Schema.optListMayNeed oneOf' = false ∧ optBool oneOf' (·.all noVocabSwitch) = true := by
            rcases optMapOptH_some heqOne with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                (fun sub hm sub' hsub => ihSub sub sub' (obj_size_oneOf_lt hss hm) hsub)
              exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                     List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
          have hNot : Schema.optMayNeed not' = false ∧ optBool not' noVocabSwitch = true := by
            rcases optMapOptH_some heqNot with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_not_lt hsub) hb
          have hIf : Schema.optMayNeed if' = false ∧ optBool if' noVocabSwitch = true := by
            rcases optMapOptH_some heqIf with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_if_lt hsub) hb
          have hThen : Schema.optMayNeed then' = false ∧ optBool then' noVocabSwitch = true := by
            rcases optMapOptH_some heqThen with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_then_lt hsub) hb
          have hElse : Schema.optMayNeed else' = false ∧ optBool else' noVocabSwitch = true := by
            rcases optMapOptH_some heqElse with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_else_lt hsub) hb
          have hDep : Schema.optAssocMayNeed dep' = false ∧ optBool dep' (·.all fun p => noVocabSwitch p.2) = true := by
            rcases optMapOptH_some heqDep with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                (fun p hm b hb => ihSub p.2 b (obj_size_dep_lt hps hm) hb)
              exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                     List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
          have hPre : Schema.optListMayNeed pre' = false ∧ optBool pre' (·.all noVocabSwitch) = true := by
            rcases optMapOptH_some heqPre with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                (fun sub hm sub' hsub => ihSub sub sub' (obj_size_prefix_lt hss hm) hsub)
              exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                     List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
          have hIt : Schema.optMayNeed items' = false ∧ optBool items' noVocabSwitch = true := by
            rcases optMapOptH_some heqIt with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_items_lt hsub) hb
          have hCont : Schema.optMayNeed cont' = false ∧ optBool cont' noVocabSwitch = true := by
            rcases optMapOptH_some heqCont with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_contains_lt hsub) hb
          have hProp : Schema.optAssocMayNeed props' = false ∧ optBool props' (·.all fun p => noVocabSwitch p.2) = true := by
            rcases optMapOptH_some heqProp with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                (fun p hm b hb => ihSub p.2 b (obj_size_props_lt hps hm) hb)
              exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                     List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
          have hPat : Schema.optAssocMayNeed patProps' = false ∧ optBool patProps' (·.all fun p => noVocabSwitch p.2) = true := by
            rcases optMapOptH_some heqPat with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
            · exact ⟨rfl, rfl⟩
            · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                (fun p hm b hb => ihSub p.2 b (obj_size_patProps_lt hps hm) hb)
              exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                     List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
          have hAdd : Schema.optMayNeed addProps' = false ∧ optBool addProps' noVocabSwitch = true := by
            rcases optMapOptH_some heqAdd with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_addProps_lt hsub) hb
          have hPn : Schema.optMayNeed pn' = false ∧ optBool pn' noVocabSwitch = true := by
            rcases optMapOptH_some heqPn with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
            · exact ⟨rfl, rfl⟩
            · exact ihSub sub b (obj_size_propNames_lt hsub) hb
          let oFinal : SchemaObj := { o with
            ref := none, defs := [], allOf := allOf', anyOf := anyOf',
            oneOf := oneOf', «not» := not', «if» := if', «then» := then', «else» := else',
            dependentSchemas := dep', prefixItems := pre', items := items', contains := cont',
            properties := props', patternProperties := patProps', additionalProperties := addProps',
            propertyNames := pn' }
          have hMay : (Schema.obj oFinal).mayNeedAnnotations = false := by
            simp [oFinal, Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, hSpecBool.1, hSpecBool.2.1, hSpecBool.2.2,
              hAll.1, hAny.1, hOne.1, hNot.1, hIf.1, hThen.1, hElse.1, hDep.1, hPre.1, hIt.1, hCont.1,
              hProp.1, hPat.1, hAdd.1, hPn.1]
          have hNoSub : noSubVocabSwitch (Schema.obj oFinal) = true := by
            simp [oFinal, noSubVocabSwitch, hAll.2, hAny.2, hOne.2, hNot.2, hIf.2, hThen.2, hElse.2,
              hDep.2, hPre.2, hIt.2, hCont.2, hProp.2, hPat.2, hAdd.2, hPn.2]
          refine ⟨hMay, hNoSub, fun hnr => ?_⟩
          have hidNone : o.id = none := by
            cases hi : o.id <;> simp_all
          refine ⟨?_, by simp [schemaHasNoId, hidNone]⟩
          change noVocabSwitch (Schema.obj oFinal) = true
          rw [noVocabSwitch_obj_unfold, hNoSub]
          simp [oFinal, hidNone]
    | succ rf' ihrf =>
      intro sz
      induction sz with
      | zero => intro _ s _ hle _; have := Schema.size_pos s; omega
      | succ k ihsz =>
        intro isRoot s s' hle hinl
        cases s with
        | bool b =>
          rw [inlineRefs.eq_def] at hinl
          injection hinl with hs'; subst hs'
          exact ⟨rfl, rfl, fun _ => ⟨noVocabSwitch_bool b, rfl⟩⟩
        | obj o =>
          rw [inlineRefs.eq_def] at hinl
          dsimp only at hinl
          split at hinl; · cases hinl
          rename_i hIdOk
          split at hinl; · cases hinl
          rename_i hNoSpec
          have hSpecBool : o.dynamicRef.isSome = false ∧ o.unevaluatedItems.isSome = false ∧
              o.unevaluatedProperties.isSome = false := by
            cases h1 : o.dynamicRef.isSome <;> cases h2 : o.unevaluatedItems.isSome <;>
              cases h3 : o.unevaluatedProperties.isSome <;> simp_all
          cases hRefRes : (match o.ref with
            | none => some none
            | some r =>
              match lookup r with
              | none => none
              | some target => (inlineRefs false lookup rf' target).map some) with
          | none => rw [hRefRes] at hinl; cases hinl
          | some refTarget? =>
            rw [hRefRes] at hinl
            dsimp only at hinl
            split at hinl
            case h_2 => cases hinl
            rename_i allOf' anyOf' oneOf' not' if' then' else' dep' pre' items' cont' props' patProps' addProps' pn'
              heqAll heqAny heqOne heqNot heqIf heqThen heqElse heqDep heqPre heqIt heqCont heqProp heqPat heqAdd heqPn
            injection hinl with hs'; subst hs'
            have hRefInv : ∀ t', refTarget? = some t' →
                t'.mayNeedAnnotations = false ∧ noVocabSwitch t' = true := by
              intro t' ht'
              cases hr : o.ref with
              | none => rw [hr] at hRefRes; injection hRefRes with h1; rw [← h1] at ht'; cases ht'
              | some r =>
                rw [hr] at hRefRes; dsimp only at hRefRes
                cases hlk : lookup r with
                | none => rw [hlk] at hRefRes; cases hRefRes
                | some target =>
                  rw [hlk] at hRefRes; dsimp only at hRefRes
                  cases hti : inlineRefs false lookup rf' target with
                  | none => rw [hti] at hRefRes; cases hRefRes
                  | some t0 =>
                    rw [hti] at hRefRes
                    simp only [Option.map, Option.some.injEq] at hRefRes
                    rw [← hRefRes] at ht'
                    injection ht' with hteq; subst hteq
                    have := ihrf target.size false target t0 (Nat.le_refl _) hti
                    exact ⟨this.1, (this.2.2 rfl).1⟩
            have ihSub : ∀ sub sub', sub.size < (Schema.obj o).size →
                inlineRefs false lookup (rf' + 1) sub = some sub' →
                sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true := fun sub sub' hlt hsub => by
              have := ihsz false sub sub' (by omega) hsub
              exact ⟨this.1, (this.2.2 rfl).1⟩
            have hAll0 : Schema.optListMayNeed allOf' = false ∧ optBool allOf' (·.all noVocabSwitch) = true := by
              rcases optMapOptH_some heqAll with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                  (fun sub hm sub' hsub => ihSub sub sub' (obj_size_allOf_lt hss hm) hsub)
                exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                       List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
            have hAll : Schema.optListMayNeed (match (generalizing := false) refTarget? with | none => allOf' | some t' => some (t' :: allOf'.getD [])) = false ∧
                optBool (match (generalizing := false) refTarget? with | none => allOf' | some t' => some (t' :: allOf'.getD [])) (·.all noVocabSwitch) = true := by
              cases hrt : refTarget? with
              | none => exact hAll0
              | some t' =>
                have ⟨hm, hn⟩ := hRefInv t' hrt
                cases hall : allOf' with
                | none =>
                  simp [Schema.optListMayNeed, Schema.listMayNeed, optBool, hm, hn]
                | some bs =>
                  rw [hall] at hAll0
                  simp only [Schema.optListMayNeed, optBool] at hAll0
                  simp [Schema.optListMayNeed, Schema.listMayNeed, optBool, hm, hn, hAll0.1, hAll0.2]
            have hAny : Schema.optListMayNeed anyOf' = false ∧ optBool anyOf' (·.all noVocabSwitch) = true := by
              rcases optMapOptH_some heqAny with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                  (fun sub hm sub' hsub => ihSub sub sub' (obj_size_anyOf_lt hss hm) hsub)
                exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                       List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
            have hOne : Schema.optListMayNeed oneOf' = false ∧ optBool oneOf' (·.all noVocabSwitch) = true := by
              rcases optMapOptH_some heqOne with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                  (fun sub hm sub' hsub => ihSub sub sub' (obj_size_oneOf_lt hss hm) hsub)
                exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                       List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
            have hNot : Schema.optMayNeed not' = false ∧ optBool not' noVocabSwitch = true := by
              rcases optMapOptH_some heqNot with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_not_lt hsub) hb
            have hIf : Schema.optMayNeed if' = false ∧ optBool if' noVocabSwitch = true := by
              rcases optMapOptH_some heqIf with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_if_lt hsub) hb
            have hThen : Schema.optMayNeed then' = false ∧ optBool then' noVocabSwitch = true := by
              rcases optMapOptH_some heqThen with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_then_lt hsub) hb
            have hElse : Schema.optMayNeed else' = false ∧ optBool else' noVocabSwitch = true := by
              rcases optMapOptH_some heqElse with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_else_lt hsub) hb
            have hDep : Schema.optAssocMayNeed dep' = false ∧ optBool dep' (·.all fun p => noVocabSwitch p.2) = true := by
              rcases optMapOptH_some heqDep with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                  (fun p hm b hb => ihSub p.2 b (obj_size_dep_lt hps hm) hb)
                exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                       List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
            have hPre : Schema.optListMayNeed pre' = false ∧ optBool pre' (·.all noVocabSwitch) = true := by
              rcases optMapOptH_some heqPre with ⟨_, rfl⟩ | ⟨ss, hss, bs, rfl, hbs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := listMapOptH_forall2 hbs (fun sub sub' => sub'.mayNeedAnnotations = false ∧ noVocabSwitch sub' = true)
                  (fun sub hm sub' hsub => ihSub sub sub' (obj_size_prefix_lt hss hm) hsub)
                exact ⟨listMayNeed_of_forall fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.1,
                       List.all_eq_true.mpr fun b hb => (forall2_mem_right hf2 b hb).choose_spec.2.2⟩
            have hIt : Schema.optMayNeed items' = false ∧ optBool items' noVocabSwitch = true := by
              rcases optMapOptH_some heqIt with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_items_lt hsub) hb
            have hCont : Schema.optMayNeed cont' = false ∧ optBool cont' noVocabSwitch = true := by
              rcases optMapOptH_some heqCont with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_contains_lt hsub) hb
            have hProp : Schema.optAssocMayNeed props' = false ∧ optBool props' (·.all fun p => noVocabSwitch p.2) = true := by
              rcases optMapOptH_some heqProp with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                  (fun p hm b hb => ihSub p.2 b (obj_size_props_lt hps hm) hb)
                exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                       List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
            have hPat : Schema.optAssocMayNeed patProps' = false ∧ optBool patProps' (·.all fun p => noVocabSwitch p.2) = true := by
              rcases optMapOptH_some heqPat with ⟨_, rfl⟩ | ⟨ps, hps, qs, rfl, hqs⟩
              · exact ⟨rfl, rfl⟩
              · have hf2 := assocMapOptH_forall2 hqs (fun _ q => q.2.mayNeedAnnotations = false ∧ noVocabSwitch q.2 = true)
                  (fun p hm b hb => ihSub p.2 b (obj_size_patProps_lt hps hm) hb)
                exact ⟨assocMayNeed_of_forall fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.1,
                       List.all_eq_true.mpr fun q hq => (forall2_mem_right hf2 q hq).choose_spec.2.2⟩
            have hAdd : Schema.optMayNeed addProps' = false ∧ optBool addProps' noVocabSwitch = true := by
              rcases optMapOptH_some heqAdd with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_addProps_lt hsub) hb
            have hPn : Schema.optMayNeed pn' = false ∧ optBool pn' noVocabSwitch = true := by
              rcases optMapOptH_some heqPn with ⟨_, rfl⟩ | ⟨sub, hsub, b, rfl, hb⟩
              · exact ⟨rfl, rfl⟩
              · exact ihSub sub b (obj_size_propNames_lt hsub) hb
            let oFinal : SchemaObj := { o with
              ref := none, defs := [],
              allOf := match (generalizing := false) refTarget? with | none => allOf' | some t' => some (t' :: allOf'.getD []),
              anyOf := anyOf', oneOf := oneOf', «not» := not', «if» := if', «then» := then', «else» := else',
              dependentSchemas := dep', prefixItems := pre', items := items', contains := cont',
              properties := props', patternProperties := patProps', additionalProperties := addProps',
              propertyNames := pn' }
            have hMay : (Schema.obj oFinal).mayNeedAnnotations = false := by
              simp [oFinal, Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, hSpecBool.1, hSpecBool.2.1, hSpecBool.2.2,
                hAll.1, hAny.1, hOne.1, hNot.1, hIf.1, hThen.1, hElse.1, hDep.1, hPre.1, hIt.1, hCont.1,
                hProp.1, hPat.1, hAdd.1, hPn.1]
            have hNoSub : noSubVocabSwitch (Schema.obj oFinal) = true := by
              simp [oFinal, noSubVocabSwitch, hAll.2, hAny.2, hOne.2, hNot.2, hIf.2, hThen.2, hElse.2,
                hDep.2, hPre.2, hIt.2, hCont.2, hProp.2, hPat.2, hAdd.2, hPn.2]
            refine ⟨hMay, hNoSub, fun hnr => ?_⟩
            have hidNone : o.id = none := by
              cases hi : o.id <;> simp_all
            refine ⟨?_, by simp [schemaHasNoId, hidNone]⟩
            change noVocabSwitch (Schema.obj oFinal) = true
            rw [noVocabSwitch_obj_unfold, hNoSub]
            simp [oFinal, hidNone]
  exact hstrong refFuel s.size isRoot s s' (Nat.le_refl _) h

theorem inlineLocalDefs_invariants {root inlined : Schema} {maxRefDepth : Nat}
    (h : inlineLocalDefs root maxRefDepth = some inlined) :
    inlined.mayNeedAnnotations = false ∧ noSubVocabSwitch inlined = true := by
  unfold inlineLocalDefs at h
  split at h
  · have hinv := inlineRefs_invariants true (Registry.localRefLookup root) maxRefDepth root inlined h
    exact ⟨hinv.1, hinv.2.1⟩
  · cases h

/-! ### 4. Master Semantic Equivalence Proof (`evalFuel_inlineRefs_eq` & `inlineLocalDefs_iff_validates`) -/

private theorem enterSubschema_preserves_of_inlineFalse {reg : Registry} {ctx : EvalCtx}
    {lookup : String → Option Schema} {rf : Nat} {sub sub' : Schema}
    (kws : List String)
    (hinl : inlineRefs false lookup rf sub = some sub') :
    (ctx.enterSubschema reg kws sub).spec = ctx.spec ∧
    (ctx.enterSubschema reg kws sub).dynamicScope = ctx.dynamicScope := by
  have hnoId : schemaHasNoId sub = true := (inlineRefs_invariants false lookup rf sub sub' hinl).2.2 rfl |>.2
  cases sub with
  | bool _ => simp [EvalCtx.enterSubschema]
  | obj o =>
    simp only [schemaHasNoId, Option.isNone_iff_eq_none] at hnoId
    simp [EvalCtx.enterSubschema, hnoId]

private theorem foldStep_patProps_outer_inline {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {fs : List (String × Value)} {patProps patProps' : List (String × Schema)}
    (hf2 : PairwiseRel (fun p q => p.1 = q.1 ∧
        ∀ pk pval, (pk, pval) ∈ fs → Regex.test p.1 pk = true →
          ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push pk)) p.2 pval = .ok out ∧
            out.valid = evalFastNoAnnot ctx.spec.vocabularies q.2 pval) patProps patProps') :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      ∃ ks' an' er',
        foldStep (fun (ok, ks, an, er) (pat, sub) =>
          foldStep (fun (ok1, ks1, an1, er1) (k', val) =>
            if Regex.test pat k' then
              let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push k')
              (evalFuel reg k subCtx sub val).map fun res =>
                let ks2 := if ks1.contains k' then ks1 else ks1 ++ [k']
                if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
                else (false, ks2, an1, er1 ++ res.errors)
            else .ok (ok1, ks1, an1, er1)) (ok, ks, an, er) fs) (ok0, ks0, an0, er0) patProps =
        .ok (ok0 && patProps'.all (fun (pat, sub') => fs.all fun (k', val) => if Regex.test pat k' then evalFastNoAnnot ctx.spec.vocabularies sub' val else true),
             ks', an', er') := by
  induction hf2 with
  | nil => intro ok0 ks0 an0 er0; exact ⟨ks0, an0, er0, by simp [foldStep]⟩
  | cons hhead htail ih =>
    rename_i p q rest rest'
    rcases p with ⟨pat, sub⟩
    rcases q with ⟨pat', sub'⟩
    rcases hhead with ⟨hpatEq, hsubEq⟩
    simp only at hpatEq hsubEq
    subst hpatEq
    intro ok0 ks0 an0 er0
    simp only [foldStep, List.all_cons]
    rcases foldStep_patProps_inner_eq (pat := pat) (fs := fs)
      (f := fun kv => evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push kv.1)) sub kv.2)
      (g := fun kv => evalFastNoAnnot ctx.spec.vocabularies sub' kv.2)
      (fun kv hkv hrx => hsubEq kv.1 kv.2 hkv hrx) ok0 ks0 an0 er0 with ⟨ks1, an1, er1, hinner⟩
    have hinner' : foldStep (fun (ok1, ks1, an1, er1) (k', val) =>
        if Regex.test pat k' then
          let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc (ctx.instanceLocation.push k')
          (evalFuel reg k subCtx sub val).map fun res =>
            let ks2 := if ks1.contains k' then ks1 else ks1 ++ [k']
            if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
            else (false, ks2, an1, er1 ++ res.errors)
        else .ok (ok1, ks1, an1, er1)) (ok0, ks0, an0, er0) fs =
        .ok (ok0 && fs.all (fun (k', val) => if Regex.test pat k' then evalFastNoAnnot ctx.spec.vocabularies sub' val else true),
             ks1, an1, er1) :=
      foldStep_eq_of_eq (fun _ _ => rfl) hinner
    rw [hinner', StepResult.bind]
    rcases ih (ok0 && fs.all (fun (k', val) => if Regex.test pat k' then evalFastNoAnnot ctx.spec.vocabularies sub' val else true)) ks1 an1 er1 with
      ⟨ks2, an2, er2, hout⟩
    rw [hout]
    simp only [Bool.and_assoc]
    exact ⟨ks2, an2, er2, rfl⟩

/--
**Core Inlining Equivalence Theorem**:
Whenever `inlineRefs isRoot (Registry.localRefLookup root) refFuel s = some s'` succeeds on a
registered root resource (with `core` and `applicator` vocabularies active), evaluating `s`
in the full declarative specification yields the exact same boolean validity as `evalFastNoAnnot`
on the inlined ref-free schema `s'`!
-/
theorem evalFuel_inlineRefs_eq {reg : Registry} {baseUri : String} {res : Resource}
    {spec : Specification} {root : Schema}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = spec)
    (hcore : spec.vocabularies.core = true)
    (happ : spec.vocabularies.applicator = true) :
    ∀ (fuel : Nat) (isRoot : Bool) (refFuel : Nat) (ctx : EvalCtx) (s s' : Schema) (v : Value),
      ctx.spec = spec →
      ctx.dynamicScope.currentBaseUri = baseUri →
      inlineRefs isRoot (Registry.localRefLookup root) refFuel s = some s' →
      s'.size ≤ fuel →
      ∃ out, evalFuel reg fuel ctx s v = .ok out ∧
        out.valid = evalFastNoAnnot spec.vocabularies s' v := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ s' _ _ _ _ hle
    have := Schema.size_pos s'; omega
  | succ k ih =>
    intro isRoot refFuel ctx s s' v hcs hcb hinl hle
    cases s with
    | bool b =>
      rw [inlineRefs.eq_def] at hinl
      injection hinl with hs'; subst hs'
      cases b <;> exact ⟨_, rfl, by rw [evalFastNoAnnot.eq_def]; rfl⟩
    | obj o =>
      rw [inlineRefs.eq_def] at hinl
      dsimp only at hinl
      split at hinl; · cases hinl
      rename_i hIdOk
      split at hinl; · cases hinl
      rename_i hNoSpec
      have hSpecBool : o.dynamicRef = none ∧ o.unevaluatedItems = none ∧ o.unevaluatedProperties = none := by
        cases h1 : o.dynamicRef <;> cases h2 : o.unevaluatedItems <;>
          cases h3 : o.unevaluatedProperties <;> simp_all
      cases hRefOpt : (match o.ref with
        | none => some none
        | some r =>
          match refFuel with
          | 0 => none
          | refFuel' + 1 =>
            match Registry.localRefLookup root r with
            | none => none
            | some target => (inlineRefs false (Registry.localRefLookup root) refFuel' target).map some) with
      | none => rw [hRefOpt] at hinl; cases hinl
      | some refTarget? =>
        rw [hRefOpt] at hinl
        dsimp only at hinl
        split at hinl
        case h_2 => cases hinl
        rename_i allOf' anyOf' oneOf' not' if' then' else' dep' pre' items' cont' props' patProps' addProps' pn'
          heqAll heqAny heqOne heqNot heqIf heqThen heqElse heqDep heqPre heqIt heqCont heqProp heqPat heqAdd heqPn
        injection hinl with hs'; subst hs'
        let finalAllOf := match (generalizing := false) refTarget? with | none => allOf' | some t' => some (t' :: allOf'.getD [])
        let oFinal : SchemaObj := { o with
          ref := none, defs := [], allOf := finalAllOf, anyOf := anyOf', oneOf := oneOf',
          «not» := not', «if» := if', «then» := then', «else» := else', dependentSchemas := dep',
          prefixItems := pre', items := items', contains := cont', properties := props',
          patternProperties := patProps', additionalProperties := addProps', propertyNames := pn' }
        have hleFinal : (Schema.obj oFinal).size ≤ k + 1 := hle
        have ihChild : ∀ (kws : List String) (loc : JsonPointer) (sub sub' : Schema) (val : Value),
            inlineRefs false (Registry.localRefLookup root) refFuel sub = some sub' →
            sub'.size < (Schema.obj oFinal).size →
            ∃ out, evalFuel reg k ((ctx.enterSubschema reg kws sub).withInstanceLoc loc) sub val = .ok out ∧
              out.valid = evalFastNoAnnot spec.vocabularies sub' val := by
          intro kws loc sub sub' val hsub hlt
          have ⟨hsp, hds⟩ := enterSubschema_preserves_of_inlineFalse (reg := reg) (ctx := ctx) kws hsub
          exact ih false refFuel ((ctx.enterSubschema reg kws sub).withInstanceLoc loc) sub sub' val
            (by simp [EvalCtx.withInstanceLoc, hsp, hcs])
            (by simp [EvalCtx.withInstanceLoc, hds, hcb]) hsub (by omega)
        have ihSame : ∀ (kws : List String) (sub sub' : Schema) (val : Value),
            inlineRefs false (Registry.localRefLookup root) refFuel sub = some sub' →
            sub'.size < (Schema.obj oFinal).size →
            ∃ out, evalFuel reg k (ctx.enterSubschema reg kws sub) sub val = .ok out ∧
              out.valid = evalFastNoAnnot spec.vocabularies sub' val := by
          intro kws sub sub' val hsub hlt
          have ⟨hsp, hds⟩ := enterSubschema_preserves_of_inlineFalse (reg := reg) (ctx := ctx) kws hsub
          exact ih false refFuel (ctx.enterSubschema reg kws sub) sub sub' val
            (by rw [hsp, hcs]) (by rw [hds, hcb]) hsub (by omega)
        have hcsCore : ctx.spec.vocabularies.core = true := by rw [hcs]; exact hcore
        have hcsApp : ctx.spec.vocabularies.applicator = true := by rw [hcs]; exact happ
        let a0 : ObjAcc := {
          valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
          annots := []
          errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
        }
        -- Step 1: $ref
        have hStep1 : ∃ a1, evalRefStep reg (evalFuel reg k) ctx o v a0 = .ok a1 ∧
            a1.valid = (a0.valid && match (generalizing := false) refTarget? with | none => true | some t' => evalFastNoAnnot spec.vocabularies t' v) := by
          unfold evalRefStep
          simp only [hcsCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hro : o.ref with
          | none =>
            rw [hro] at hRefOpt; dsimp only at hRefOpt
            injection hRefOpt with hrt
            rw [← hrt]; exact ⟨a0, rfl, by simp⟩
          | some r =>
            rw [hro] at hRefOpt; dsimp only at hRefOpt
            cases refFuel with
            | zero => cases hRefOpt
            | succ rf' =>
              cases hlk : Registry.localRefLookup root r with
              | none => rw [hlk] at hRefOpt; cases hRefOpt
              | some target =>
                rw [hlk] at hRefOpt; dsimp only at hRefOpt
                cases hti : inlineRefs false (Registry.localRefLookup root) rf' target with
                | none => rw [hti] at hRefOpt; cases hRefOpt
                | some t' =>
                  rw [hti] at hRefOpt
                  simp only [Option.map, Option.some.injEq] at hRefOpt
                  have hrt : refTarget? = some t' := hRefOpt.symm
                  have hres := Registry.resolveRef_of_localRefLookup hget hbase hschema hspec hcb hlk
                  rcases hres with ⟨t, ht, hts, htsp, htcur⟩
                  have htsize : t'.size < (Schema.obj oFinal).size :=
                    obj_size_allOf_lt (o := oFinal) (subs := t' :: allOf'.getD []) (by simp [oFinal, finalAllOf, hrt]) List.mem_cons_self
                  rcases ih false rf' (ctx.fromResolved t) target t' v htsp htcur hti (by omega) with
                    ⟨out, hout, hval⟩
                  simp only [hcs, ht, hts, hout, StepResult.map, hrt]
                  cases hv : out.valid <;>
                    exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, ← hval, hv]⟩
        rcases hStep1 with ⟨a1, ha1, hv1⟩
        -- Step 2: $dynamicRef = none
        have ha2 : evalDynamicRefStep reg (evalFuel reg k) ctx o v a1 = .ok a1 := by
          unfold evalDynamicRefStep; simp [hcsCore, hSpecBool.1]
        -- Step 3: allOf
        have hStep3 : ∃ a3, evalAllOfStep reg (evalFuel reg k) ctx o v a1 = .ok a3 ∧
            a3.valid = (a1.valid && match (generalizing := false) allOf' with | none => true | some bs => bs.all (evalFastNoAnnot spec.vocabularies · v)) := by
          unfold evalAllOfStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases optMapOptH_some heqAll with ⟨hnone, heq'⟩ | ⟨subs, hsubs, bs, heq', hbs⟩
          · rw [hnone, heq']; exact ⟨a1, rfl, by simp⟩
          · rw [hsubs, heq']; dsimp only
            have hmemSize : ∀ b ∈ bs, b.size < (Schema.obj oFinal).size := by
              intro b hb
              cases hrt : refTarget? with
              | none => exact obj_size_allOf_lt (o := oFinal) (subs := bs) (by simp [oFinal, finalAllOf, hrt, heq']) hb
              | some t' => exact obj_size_allOf_lt (o := oFinal) (subs := t' :: bs) (by simp [oFinal, finalAllOf, hrt, heq']) (List.mem_cons_of_mem _ hb)
            have hf2' := listMapOptH_forall2 hbs (fun x y => inlineRefs false (Registry.localRefLookup root) refFuel x = some y) (fun _ _ _ h => h)
            let g (sub : Schema) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
              | some b => evalFastNoAnnot spec.vocabularies b v | none => false
            have hfg : ∀ (i : Nat), ∀ sub ∈ subs, ∃ out, evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v = .ok out ∧ out.valid = g sub := by
              intro i sub hm
              rcases forall2_mem_left hf2' sub hm with ⟨b, hb, hsub⟩
              rcases ihSame ["allOf", toString i] sub b v hsub (hmemSize b hb) with ⟨out, ho, hv⟩
              exact ⟨out, ho, by simp [g, hsub, hv]⟩
            rcases foldStepIdx_allOf_eq hfg true [] [] with ⟨an', er', hfold⟩
            simp only [Bool.true_and] at hfold
            have hallEq : subs.all g = bs.all (evalFastNoAnnot spec.vocabularies · v) :=
              forall2_all_eq hf2' fun x y hxy => by simp [g, hxy]
            rw [hfold, hallEq]; simp only [StepResult.map]
            cases bs.all (evalFastNoAnnot spec.vocabularies · v) <;>
              exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩
        rcases hStep3 with ⟨a3, ha3, hv3⟩
        -- Step 4: anyOf
        have hStep4 : ∃ a4, evalAnyOfStep reg (evalFuel reg k) ctx o v a3 = .ok a4 ∧
            a4.valid = (a3.valid && match (generalizing := false) anyOf' with | none => true | some bs => bs.any (evalFastNoAnnot spec.vocabularies · v)) := by
          unfold evalAnyOfStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases optMapOptH_some heqAny with ⟨hnone, heq'⟩ | ⟨subs, hsubs, bs, heq', hbs⟩
          · rw [hnone, heq']; exact ⟨a3, rfl, by simp⟩
          · rw [hsubs, heq']; dsimp only
            have hf2' := listMapOptH_forall2 hbs (fun x y => inlineRefs false (Registry.localRefLookup root) refFuel x = some y) (fun _ _ _ h => h)
            let g (sub : Schema) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
              | some b => evalFastNoAnnot spec.vocabularies b v | none => false
            have hfg : ∀ (i : Nat), ∀ sub ∈ subs, ∃ out, evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v = .ok out ∧ out.valid = g sub := by
              intro i sub hm
              rcases forall2_mem_left hf2' sub hm with ⟨b, hb, hsub⟩
              rcases ihSame ["anyOf", toString i] sub b v hsub (obj_size_anyOf_lt (o := oFinal) heq' hb) with ⟨out, ho, hv⟩
              exact ⟨out, ho, by simp [g, hsub, hv]⟩
            rcases foldStepIdx_anyOf_eq hfg false [] [] with ⟨an', er', hfold⟩
            simp only [Bool.false_or] at hfold
            have hanyEq : subs.any g = bs.any (evalFastNoAnnot spec.vocabularies · v) :=
              forall2_any_eq hf2' fun x y hxy => by simp [g, hxy]
            rw [hfold, hanyEq]; simp only [StepResult.map]
            cases bs.any (evalFastNoAnnot spec.vocabularies · v) <;>
              exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩
        rcases hStep4 with ⟨a4, ha4, hv4⟩
        -- Step 5: oneOf
        have hStep5 : ∃ a5, evalOneOfStep reg (evalFuel reg k) ctx o v a4 = .ok a5 ∧
            a5.valid = (a4.valid && match (generalizing := false) oneOf' with | none => true | some bs => bs.countP (evalFastNoAnnot spec.vocabularies · v) == 1) := by
          unfold evalOneOfStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases optMapOptH_some heqOne with ⟨hnone, heq'⟩ | ⟨subs, hsubs, bs, heq', hbs⟩
          · rw [hnone, heq']; exact ⟨a4, rfl, by simp⟩
          · rw [hsubs, heq']; dsimp only
            have hf2' := listMapOptH_forall2 hbs (fun x y => inlineRefs false (Registry.localRefLookup root) refFuel x = some y) (fun _ _ _ h => h)
            let g (sub : Schema) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
              | some b => evalFastNoAnnot spec.vocabularies b v | none => false
            have hfg : ∀ (i : Nat), ∀ sub ∈ subs, ∃ out, evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v = .ok out ∧ out.valid = g sub := by
              intro i sub hm
              rcases forall2_mem_left hf2' sub hm with ⟨b, hb, hsub⟩
              rcases ihSame ["oneOf", toString i] sub b v hsub (obj_size_oneOf_lt (o := oFinal) heq' hb) with ⟨out, ho, hv⟩
              exact ⟨out, ho, by simp [g, hsub, hv]⟩
            rcases foldStepIdx_oneOf_eq hfg 0 [] [] with ⟨an', er', hfold⟩
            simp only [Nat.zero_add] at hfold
            have hcntEq : subs.countP g = bs.countP (evalFastNoAnnot spec.vocabularies · v) :=
              forall2_countP_eq hf2' fun x y hxy => by simp [g, hxy]
            rw [hfold, hcntEq]; simp only [StepResult.map]
            cases (bs.countP (evalFastNoAnnot spec.vocabularies · v) == 1) <;>
              exact ⟨_, rfl, by simp [ObjAcc.addAnnots, ObjAcc.addError]⟩
        rcases hStep5 with ⟨a5, ha5, hv5⟩
        -- Step 6: not
        have hStep6 : ∃ a6, evalNotStep reg (evalFuel reg k) ctx o v a5 = .ok a6 ∧
            a6.valid = (a5.valid && match (generalizing := false) not' with | none => true | some b => !(evalFastNoAnnot spec.vocabularies b v)) := by
          unfold evalNotStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases optMapOptH_some heqNot with ⟨hnone, heq'⟩ | ⟨sub, hsub, b, heq', hb⟩
          · rw [hnone, heq']; exact ⟨a5, rfl, by simp⟩
          · rw [hsub, heq']; dsimp only
            rcases ihSame ["not"] sub b v hb (obj_size_not_lt (o := oFinal) heq') with ⟨out, ho, hv⟩
            rw [ho]; simp only [StepResult.map]
            cases hvv : out.valid <;> exact ⟨_, rfl, by simp [ObjAcc.addError, ← hv, hvv]⟩
        rcases hStep6 with ⟨a6, ha6, hv6⟩
        -- Step 7: if / then / else
        have hStep7 : ∃ a7, evalIfThenElseStep reg (evalFuel reg k) ctx o v a6 = .ok a7 ∧
            a7.valid = (a6.valid && match (generalizing := false) if' with
              | none => true
              | some ifB =>
                if evalFastNoAnnot spec.vocabularies ifB v then
                  match (generalizing := false) then' with | none => true | some tB => evalFastNoAnnot spec.vocabularies tB v
                else
                  match (generalizing := false) else' with | none => true | some eB => evalFastNoAnnot spec.vocabularies eB v) := by
          unfold evalIfThenElseStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases optMapOptH_some heqIf with ⟨hnone, heqIf'⟩ | ⟨ifS, hifS, ifB, heqIf', hifB⟩
          · rw [hnone, heqIf']; exact ⟨a6, rfl, by simp⟩
          · rw [hifS, heqIf']; dsimp only
            rcases ihSame ["if"] ifS ifB v hifB (obj_size_if_lt (o := oFinal) heqIf') with ⟨ifOut, hifOut, hifVal⟩
            rw [hifOut, StepResult.bind]
            cases hvif : ifOut.valid with
            | true =>
              have hfb : evalFastNoAnnot spec.vocabularies ifB v = true := by rw [← hifVal, hvif]
              simp only [hfb, ↓reduceIte]
              rcases optMapOptH_some heqThen with ⟨htn, heqT'⟩ | ⟨tS, htS, tB, heqT', htB⟩
              · rw [htn, heqT']; exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
              · rw [htS, heqT']; dsimp only
                rcases ihSame ["then"] tS tB v htB (obj_size_then_lt (o := oFinal) heqT') with ⟨tOut, htOut, htVal⟩
                rw [htOut]; simp only [StepResult.map]
                cases hvt : tOut.valid <;> exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, ObjAcc.addAnnots, ← htVal, hvt]⟩
            | false =>
              have hfb : evalFastNoAnnot spec.vocabularies ifB v = false := by rw [← hifVal, hvif]
              simp only [hfb, Bool.false_eq_true, ↓reduceIte]
              rcases optMapOptH_some heqElse with ⟨hen, heqE'⟩ | ⟨eS, heS, eB, heqE', heB⟩
              · rw [hen, heqE']; exact ⟨_, rfl, by simp⟩
              · rw [heS, heqE']; dsimp only
                rcases ihSame ["else"] eS eB v heB (obj_size_else_lt (o := oFinal) heqE') with ⟨eOut, heOut, heVal⟩
                rw [heOut]; simp only [StepResult.map]
                cases hve : eOut.valid <;> exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, ← heVal, hve]⟩
        rcases hStep7 with ⟨a7, ha7, hv7⟩
        -- Step 8: dependentSchemas
        have hStep8 : ∃ a8, evalDependentSchemasStep reg (evalFuel reg k) ctx o v a7 = .ok a8 ∧
            a8.valid = (a7.valid && match (generalizing := false) v with
              | .obj fs => (match (generalizing := false) dep' with
                  | none => true
                  | some qs => qs.all fun p => if (Value.lookupField fs p.1).isSome then evalFastNoAnnot spec.vocabularies p.2 (.obj fs) else true)
              | _ => true) := by
          unfold evalDependentSchemasStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | obj fs =>
            rcases optMapOptH_some heqDep with ⟨hnone, heq'⟩ | ⟨deps, hdeps, qs, heq', hqs⟩
            · rw [hnone, heq']; exact ⟨a7, rfl, by simp⟩
            · rw [hdeps, heq']; dsimp only
              have hf2' := assocMapOptH_forall2 hqs (fun p q => p.1 = q.1 ∧ inlineRefs false (Registry.localRefLookup root) refFuel p.2 = some q.2) (fun p _ _ h => ⟨rfl, h⟩)
              let g (_ : String) (sub : Schema) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
                | some b => evalFastNoAnnot spec.vocabularies b (.obj fs) | none => false
              have hfg : ∀ prop sub, (prop, sub) ∈ deps → (Value.lookupField fs prop).isSome = true →
                  ∃ out, evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs) = .ok out ∧ out.valid = g prop sub := by
                intro prop sub hm _
                rcases forall2_mem_left hf2' (prop, sub) hm with ⟨q, hq, _, hsub⟩
                rcases ihSame ["dependentSchemas", prop] sub q.2 (.obj fs) hsub (obj_size_dep_lt (o := oFinal) heq' hq) with ⟨out, ho, hv⟩
                exact ⟨out, ho, by simp [g, hsub, hv]⟩
              rcases foldStep_all_cond_eq (cond := fun k => (Value.lookupField fs k).isSome) hfg true [] [] with ⟨an', er', hfold⟩
              simp only [Bool.true_and] at hfold
              have hallEq : deps.all (fun (k, sub) => if (Value.lookupField fs k).isSome then g k sub else true) =
                  qs.all (fun q => if (Value.lookupField fs q.1).isSome then evalFastNoAnnot spec.vocabularies q.2 (.obj fs) else true) :=
                forall2_all_eq hf2' fun p q ⟨hk, hsub⟩ => by simp [hk, g, hsub]
              rw [hfold, hallEq]; simp only [StepResult.map]
              cases qs.all (fun q => if (Value.lookupField fs q.1).isSome then evalFastNoAnnot spec.vocabularies q.2 (.obj fs) else true) <;>
                exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
          | null | bool _ | num _ | str _ | arr _ =>
            cases o.dependentSchemas <;> exact ⟨a7, rfl, by simp⟩
        rcases hStep8 with ⟨a8, ha8, hv8⟩
        -- Step 9: prefixItems
        have hStep9 : ∃ a9, evalPrefixItemsStep reg (evalFuel reg k) ctx o v a8 = .ok a9 ∧
            a9.valid = (a8.valid && match (generalizing := false) v with
              | .arr xs => (match (generalizing := false) pre' with
                  | none => true
                  | some bs => prefixItemsFast (evalFastNoAnnot spec.vocabularies) bs xs)
              | _ => true) := by
          unfold evalPrefixItemsStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | arr xs =>
            rcases optMapOptH_some heqPre with ⟨hnone, heq'⟩ | ⟨ps, hps, bs, heq', hbs⟩
            · rw [hnone, heq']; exact ⟨a8, rfl, by simp⟩
            · rw [hps, heq']; dsimp only
              have hf2' := listMapOptH_forall2 hbs (fun x y => inlineRefs false (Registry.localRefLookup root) refFuel x = some y) (fun _ _ _ h => h)
              let g (sub : Schema) (x : Value) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
                | some b => evalFastNoAnnot spec.vocabularies b x | none => false
              have hfg : ∀ (i : Nat), ∀ sub ∈ ps, ∀ x, xs[i]? = some x →
                  ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc (ctx.instanceLocation.pushIndex i)) sub x = .ok out ∧ out.valid = g sub x := by
                intro i sub hm x _
                rcases forall2_mem_left hf2' sub hm with ⟨b, hb, hsub⟩
                rcases ihChild ["prefixItems", toString i] (ctx.instanceLocation.pushIndex i) sub b x hsub (obj_size_prefix_lt (o := oFinal) heq' hb) with ⟨out, ho, hv⟩
                exact ⟨out, ho, by simp [g, hsub, hv]⟩
              rcases foldStepIdx_prefixItems_eq hfg 0 ps (fun _ h => h) true none [] [] with ⟨mIdx', an', er', hfold⟩
              simp only [Bool.true_and, List.drop_zero] at hfold
              have hpreEq : prefixItemsFast g ps xs = prefixItemsFast (evalFastNoAnnot spec.vocabularies) bs xs :=
                forall2_prefixItems_eq hf2' fun x y val hxy => by simp [g, hxy]
              erw [hfold]; rw [hpreEq]; simp only [StepResult.map]
              cases prefixItemsFast (evalFastNoAnnot spec.vocabularies) bs xs <;>
                cases mIdx' <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
          | null | bool _ | num _ | str _ | obj _ =>
            cases o.prefixItems <;> exact ⟨a8, rfl, by simp⟩
        rcases hStep9 with ⟨a9, ha9, hv9⟩
        -- Step 10: items
        have hStep10 : ∃ a10, evalItemsStep reg (evalFuel reg k) ctx o v a9 = .ok a10 ∧
            a10.valid = (a9.valid && match (generalizing := false) v with
              | .arr xs => (match (generalizing := false) items' with
                  | none => true
                  | some itB => (xs.drop (match (generalizing := false) pre' with | some bs => bs.length | none => 0)).all (evalFastNoAnnot spec.vocabularies itB ·))
              | _ => true) := by
          unfold evalItemsStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hPreLen : (match o.prefixItems with | some ps => ps.length | none => 0) =
              (match (generalizing := false) pre' with | some bs => bs.length | none => 0) := by
            rcases optMapOptH_some heqPre with ⟨h1, h2⟩ | ⟨ps, h1, bs, h2, hbs⟩
            · rw [h1, h2]
            · rw [h1, h2]
              exact forall2_length (listMapOptH_forall2 hbs (fun _ _ => True) fun _ _ _ _ => trivial)
          cases v with
          | arr xs =>
            rcases optMapOptH_some heqIt with ⟨hnone, heq'⟩ | ⟨itS, hitS, itB, heq', hitB⟩
            · rw [hnone, heq']; exact ⟨a9, rfl, by simp⟩
            · rw [hitS, heq']; dsimp only
              have hfg : ∀ (i : Nat), ∀ item ∈ xs, ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["items"] itS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) itS item = .ok out ∧
                  out.valid = evalFastNoAnnot spec.vocabularies itB item :=
                fun i item _ => ihChild ["items"] (ctx.instanceLocation.pushIndex i) itS itB item hitB (obj_size_items_lt (o := oFinal) heq')
              rcases foldStepIdx_items_eq (startIdx := match o.prefixItems with | some ps => ps.length | none => 0) (idx := 0)
                hfg true false [] [] with ⟨app', an', er', hfold⟩
              simp only [Bool.true_and, Nat.sub_zero] at hfold
              erw [hfold]; rw [hPreLen]; simp only [StepResult.map]
              cases (xs.drop (match (generalizing := false) pre' with | some bs => bs.length | none => 0)).all (evalFastNoAnnot spec.vocabularies itB ·) <;>
                cases app' <;> exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
          | null | bool _ | num _ | str _ | obj _ =>
            cases o.items <;> exact ⟨a9, rfl, by simp⟩
        rcases hStep10 with ⟨a10, ha10, hv10⟩
        -- Step 11: contains
        have hStep11 : ∃ a11, evalContainsStep reg (evalFuel reg k) ctx o v a10 = .ok a11 ∧
            a11.valid = (a10.valid && match (generalizing := false) v with
              | .arr xs => (match (generalizing := false) cont' with
                  | none => true
                  | some cB => containsFast (evalFastNoAnnot spec.vocabularies cB ·)
                      (if spec.vocabularies.validation then o.minContains.getD 1 else 1)
                      (if spec.vocabularies.validation then o.maxContains else none) xs)
              | _ => true) := by
          unfold evalContainsStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | arr xs =>
            rcases optMapOptH_some heqCont with ⟨hnone, heq'⟩ | ⟨cS, hcS, cB, heq', hcB⟩
            · rw [hnone, heq']; exact ⟨a10, rfl, by simp⟩
            · rw [hcS, heq']; dsimp only
              have hfg : ∀ (i : Nat), ∀ item ∈ xs, ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["contains"] cS).withInstanceLoc (ctx.instanceLocation.pushIndex i)) cS item = .ok out ∧
                  out.valid = evalFastNoAnnot spec.vocabularies cB item :=
                fun i item _ => ihChild ["contains"] (ctx.instanceLocation.pushIndex i) cS cB item hcB (obj_size_contains_lt (o := oFinal) heq')
              rcases foldStepIdx_contains_eq (idx := 0) hfg [] [] with ⟨idcs, an', hfold, hlen⟩
              simp only [List.length_nil, Nat.zero_add] at hlen
              erw [hfold]; simp only [StepResult.map, hlen]
              rw [containsFast_eq]
              have hcsVal : ctx.spec.vocabularies.validation = spec.vocabularies.validation := by rw [hcs]
              rw [hcsVal]
              refine ⟨_, rfl, ?_⟩
              cases spec.vocabularies.validation <;> cases o.maxContains <;>
                simp [ObjAcc.addAnnots, ObjAcc.addError] <;> split <;> simp_all
          | null | bool _ | num _ | str _ | obj _ =>
            cases o.contains <;> exact ⟨a10, rfl, by simp⟩
        rcases hStep11 with ⟨a11, ha11, hv11⟩
        -- Step 12: properties
        have hStep12 : ∃ a12, evalPropertiesStep reg (evalFuel reg k) ctx o v a11 = .ok a12 ∧
            a12.valid = (a11.valid && match (generalizing := false) v with
              | .obj fs => (match (generalizing := false) props' with
                  | none => true
                  | some qs => qs.all fun p => match Value.lookupField fs p.1 with | none => true | some val => evalFastNoAnnot spec.vocabularies p.2 val)
              | _ => true) := by
          unfold evalPropertiesStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | obj fs =>
            rcases optMapOptH_some heqProp with ⟨hnone, heq'⟩ | ⟨props, hprops, qs, heq', hqs⟩
            · rw [hnone, heq']; exact ⟨a11, rfl, by simp⟩
            · rw [hprops, heq']; dsimp only
              have hf2' := assocMapOptH_forall2 hqs (fun p q => p.1 = q.1 ∧ inlineRefs false (Registry.localRefLookup root) refFuel p.2 = some q.2) (fun _ _ _ h => ⟨rfl, h⟩)
              let g (_ : String) (sub : Schema) (val : Value) : Bool := match inlineRefs false (Registry.localRefLookup root) refFuel sub with
                | some b => evalFastNoAnnot spec.vocabularies b val | none => false
              have hfg : ∀ k' sub, (k', sub) ∈ props → ∀ val, Value.lookupField fs k' = some val →
                  ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["properties", k'] sub).withInstanceLoc (ctx.instanceLocation.push k')) sub val = .ok out ∧ out.valid = g k' sub val := by
                intro k' sub hm val _
                rcases forall2_mem_left hf2' (k', sub) hm with ⟨q, hq, _, hsub⟩
                rcases ihChild ["properties", k'] (ctx.instanceLocation.push k') sub q.2 val hsub (obj_size_props_lt (o := oFinal) heq' hq) with ⟨out, ho, hv⟩
                exact ⟨out, ho, by simp [g, hsub, hv]⟩
              rcases foldStep_keys_opt_eq (getOpt := Value.lookupField fs) hfg true [] [] [] with ⟨ks', an', er', hfold⟩
              simp only [Bool.true_and] at hfold
              rw [foldStep_eq_of_eq (fun ⟨_, _, _, _⟩ ⟨pk, _⟩ => by cases Value.lookupField fs pk <;> rfl) hfold]
              simp only [StepResult.map]
              refine ⟨_, rfl, ?_⟩
              have hif : ∀ (b1 b2 : Bool), b1 = b2 →
                  (if b1 = true then (a11.addAnnots an').addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (ks'.map .str)⟩]
                   else { valid := false, annots := a11.annots, errors := a11.errors ++ er' }).valid = (a11.valid && b2) := by
                intro b1 b2 heq; subst heq; cases b1 <;> simp [ObjAcc.addAnnots]
              refine hif _ _ (forall2_all_eq hf2' fun ⟨pk, ps⟩ ⟨qk, qs⟩ ⟨hk, hsub⟩ => ?_)
              dsimp only at hk hsub ⊢
              rw [hk]; cases Value.lookupField fs qk <;> simp [g, hsub]
          | null | bool _ | num _ | str _ | arr _ =>
            cases o.properties <;> exact ⟨a11, rfl, by simp⟩
        rcases hStep12 with ⟨a12, ha12, hv12⟩
        -- Step 13: patternProperties
        have hStep13 : ∃ a13, evalPatternPropertiesStep reg (evalFuel reg k) ctx o v a12 = .ok a13 ∧
            a13.valid = (a12.valid && match (generalizing := false) v with
              | .obj fs => (match (generalizing := false) patProps' with
                  | none => true
                  | some qs => qs.all fun (pat, sub') => fs.all fun (k', val) => if Regex.test pat k' then evalFastNoAnnot spec.vocabularies sub' val else true)
              | _ => true) := by
          unfold evalPatternPropertiesStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | obj fs =>
            rcases optMapOptH_some heqPat with ⟨hnone, heq'⟩ | ⟨patProps, hpatProps, qs, heq', hqs⟩
            · rw [hnone, heq']; exact ⟨a12, rfl, by simp⟩
            · rw [hpatProps, heq']; dsimp only
              have hf2' := assocMapOptH_forall2 hqs (fun p q => p.1 = q.1 ∧ inlineRefs false (Registry.localRefLookup root) refFuel p.2 = some q.2) (fun _ _ _ h => ⟨rfl, h⟩)
              have hf2Eval : PairwiseRel (fun p q => p.1 = q.1 ∧
                  ∀ pk pval, (pk, pval) ∈ fs → Regex.test p.1 pk = true →
                    ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push pk)) p.2 pval = .ok out ∧
                      out.valid = evalFastNoAnnot ctx.spec.vocabularies q.2 pval) patProps qs := by
                have haux : ∀ (ps : List (String × Schema)) (qs0 : List (String × Schema)),
                    PairwiseRel (fun p q => p.1 = q.1 ∧ inlineRefs false (Registry.localRefLookup root) refFuel p.2 = some q.2) ps qs0 →
                    (∀ q ∈ qs0, q.2.size < (Schema.obj oFinal).size) →
                    PairwiseRel (fun p q => p.1 = q.1 ∧
                      ∀ pk pval, (pk, pval) ∈ fs → Regex.test p.1 pk = true →
                        ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push pk)) p.2 pval = .ok out ∧
                          out.valid = evalFastNoAnnot ctx.spec.vocabularies q.2 pval) ps qs0 := by
                  intro ps qs0 hrel hsz
                  induction hrel with
                  | nil => exact PairwiseRel.nil
                  | cons hhd htl ih' =>
                    rename_i p0 q0 rps rqs
                    refine PairwiseRel.cons ⟨hhd.1, fun pk pval _ _ => ?_⟩
                      (ih' fun q hq => hsz q (List.mem_cons_of_mem _ hq))
                    rcases ihChild ["patternProperties", p0.1] (ctx.instanceLocation.push pk) p0.2 q0.2 pval hhd.2 (hsz q0 List.mem_cons_self) with ⟨out, ho, hv⟩
                    exact ⟨out, ho, by rw [hv, hcs]⟩
                exact haux patProps qs hf2' fun q hq => obj_size_patProps_lt (o := oFinal) heq' hq
              rcases foldStep_patProps_outer_inline hf2Eval true [] [] [] with ⟨ks', an', er', hfold⟩
              simp only [Bool.true_and, hcs] at hfold
              rw [hfold]; simp only [StepResult.map]
              cases qs.all (fun (pat, sub') => fs.all fun (k', val) => if Regex.test pat k' then evalFastNoAnnot spec.vocabularies sub' val else true) <;>
                exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
          | null | bool _ | num _ | str _ | arr _ =>
            cases o.patternProperties <;> exact ⟨a12, rfl, by simp⟩
        rcases hStep13 with ⟨a13, ha13, hv13⟩
        -- Step 14: additionalProperties
        have hStep14 : ∃ a14, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o v a13 = .ok a14 ∧
            a14.valid = (a13.valid && match (generalizing := false) v with
              | .obj fs => (match (generalizing := false) addProps' with
                  | none => true
                  | some addB =>
                    let propList := props'.getD []
                    let patList := patProps'.getD []
                    let isCov (k' : String) : Bool := propList.any (fun (pk, _) => pk == k') || patList.any (fun (pat, _) => Regex.test pat k')
                    fs.all fun (k', val) => if isCov k' then true else evalFastNoAnnot spec.vocabularies addB val)
              | _ => true) := by
          unfold evalAdditionalPropertiesStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hPropKeys : ∀ k', (o.properties.getD []).any (fun (pk, _) => pk == k') =
              (props'.getD []).any (fun (pk, _) => pk == k') := by
            intro k'
            rcases optMapOptH_some heqProp with ⟨hnone, h2⟩ | ⟨ps, hps, qs, h2, hqs⟩
            · rw [hnone, h2]
            · rw [hps, h2]
              have hf2' := assocMapOptH_forall2 hqs (fun p q => p.1 = q.1) (fun _ _ _ _ => rfl)
              exact forall2_any_eq hf2' fun p q hpq => by simp [hpq]
          have hPatKeys : ∀ k', (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k') =
              (patProps'.getD []).any (fun (pat, _) => Regex.test pat k') := by
            intro k'
            rcases optMapOptH_some heqPat with ⟨hnone, h2⟩ | ⟨ps, hps, qs, h2, hqs⟩
            · rw [hnone, h2]
            · rw [hps, h2]
              have hf2' := assocMapOptH_forall2 hqs (fun p q => p.1 = q.1) (fun _ _ _ _ => rfl)
              exact forall2_any_eq hf2' fun p q hpq => by simp [hpq]
          cases v with
          | obj fs =>
            rcases optMapOptH_some heqAdd with ⟨hnone, heq'⟩ | ⟨addS, haddS, addB, heq', haddB⟩
            · rw [hnone, heq']; exact ⟨a13, rfl, by simp⟩
            · rw [haddS, heq']; dsimp only
              let isCov0 (k' : String) : Bool :=
                (o.properties.getD []).any (fun (pk, _) => pk == k') ||
                (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k')
              let isCov1 (k' : String) : Bool :=
                (props'.getD []).any (fun (pk, _) => pk == k') ||
                (patProps'.getD []).any (fun (pat, _) => Regex.test pat k')
              have hCovEq : ∀ k', isCov0 k' = isCov1 k' := fun k' => by simp [isCov0, isCov1, hPropKeys, hPatKeys]
              have hfg : ∀ kv ∈ fs, isCov0 kv.1 = false →
                  ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push kv.1)) addS kv.2 = .ok out ∧
                    out.valid = evalFastNoAnnot spec.vocabularies addB kv.2 :=
                fun kv _ _ => ihChild ["additionalProperties"] (ctx.instanceLocation.push kv.1) addS addB kv.2 haddB (obj_size_addProps_lt (o := oFinal) heq')
              rcases foldStep_addProps_eq (isCov := isCov0) hfg true [] [] [] with ⟨ks', an', er', hfold⟩
              simp only [Bool.true_and] at hfold
              have hfold' : foldStep (fun (ok, ks, an, er) (k', val) =>
                  if isCov0 k' then .ok (ok, ks, an, er)
                  else
                    let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push k')
                    (evalFuel reg k subCtx addS val).map fun res =>
                      if res.valid then (ok, ks ++ [k'], an ++ res.annotations, er)
                      else (false, ks ++ [k'], an, er ++ res.errors)) (true, [], [], []) fs =
                .ok (fs.all (fun (k', val) => if isCov1 k' then true else evalFastNoAnnot spec.vocabularies addB val), ks', an', er') := by
                have h1 := foldStep_eq_of_eq (fun _ _ => rfl) hfold
                rw [h1]
                congr 2; congr 1; funext ⟨k', val⟩; rw [hCovEq k']
              rw [hfold']; simp only [StepResult.map]
              cases fs.all (fun (k', val) => if isCov1 k' then true else evalFastNoAnnot spec.vocabularies addB val) <;>
                exact ⟨_, rfl, by simp [ObjAcc.addAnnots]⟩
          | null | bool _ | num _ | str _ | arr _ =>
            cases o.additionalProperties <;> exact ⟨a13, rfl, by simp⟩
        rcases hStep14 with ⟨a14, ha14, hv14⟩
        -- Step 15: propertyNames
        have hStep15 : ∃ a15, evalPropertyNamesStep reg (evalFuel reg k) ctx o v a14 = .ok a15 ∧
            a15.valid = (a14.valid && match (generalizing := false) v with
              | .obj fs => (match (generalizing := false) pn' with
                  | none => true
                  | some pnB => fs.all fun (k', _) => evalFastNoAnnot spec.vocabularies pnB (.str k'))
              | _ => true) := by
          unfold evalPropertyNamesStep
          simp only [hcsApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | obj fs =>
            rcases optMapOptH_some heqPn with ⟨hnone, heq'⟩ | ⟨pnS, hpnS, pnB, heq', hpnB⟩
            · rw [hnone, heq']; exact ⟨a14, rfl, by simp⟩
            · rw [hpnS, heq']; dsimp only
              have hfg : ∀ kv ∈ fs, ∃ out, evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str kv.1) = .ok out ∧
                  out.valid = evalFastNoAnnot spec.vocabularies pnB (.str kv.1) :=
                fun kv _ => ihSame ["propertyNames"] pnS pnB (.str kv.1) hpnB (obj_size_propNames_lt (o := oFinal) heq')
              rcases foldStep_propNames_eq
                  (f := fun k' => evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str k'))
                  (g := fun k' => evalFastNoAnnot spec.vocabularies pnB (.str k')) hfg true [] with ⟨er', hfold⟩
              simp only [Bool.true_and] at hfold
              erw [hfold]; simp only [StepResult.map]
              cases fs.all (fun (k', _) => evalFastNoAnnot spec.vocabularies pnB (.str k')) <;>
                exact ⟨_, rfl, by simp⟩
          | null | bool _ | num _ | str _ | arr _ =>
            cases o.propertyNames <;> exact ⟨a14, rfl, by simp⟩
        rcases hStep15 with ⟨a15, ha15, hv15⟩
        -- Steps 16 & 17: unevaluatedItems & unevaluatedProperties = none
        have ha16 : evalUnevaluatedItemsStep reg (evalFuel reg k) ctx o v a15 = .ok a15 := by
          unfold evalUnevaluatedItemsStep
          by_cases hu : ctx.spec.vocabularies.unevaluated = true <;> simp [hu, hSpecBool.2.1]
        have ha17 : evalUnevaluatedPropertiesStep reg (evalFuel reg k) ctx o v a15 = .ok a15 := by
          unfold evalUnevaluatedPropertiesStep
          by_cases hu : ctx.spec.vocabularies.unevaluated = true <;> simp [hu, hSpecBool.2.2]
        -- Combine full `evalObjBody`!
        have hbody : evalObjBody reg (evalFuel reg k) ctx o v = .ok a15 := by
          unfold evalObjBody; dsimp only
          change (evalRefStep reg (evalFuel reg k) ctx o v a0).bind _ = _
          rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind,
            ha4, StepResult.bind, ha5, StepResult.bind, ha6, StepResult.bind,
            ha7, StepResult.bind, ha8, StepResult.bind, ha9, StepResult.bind,
            ha10, StepResult.bind, ha11, StepResult.bind, ha12, StepResult.bind,
            ha13, StepResult.bind, ha14, StepResult.bind, ha15, StepResult.bind,
            ha16, StepResult.bind, ha17]
        refine ⟨_, by rw [evalFuel, evalNode, hbody]; rfl, ?_⟩
        have h0 := collectValidationErrors_isEmpty_iff ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
        have hAllCombine : ((match (generalizing := false) refTarget? with | none => true | some t' => evalFastNoAnnot spec.vocabularies t' v) &&
            (match (generalizing := false) allOf' with | none => true | some bs => bs.all (evalFastNoAnnot spec.vocabularies · v))) =
            (match (generalizing := false) finalAllOf with | none => true | some bs => bs.all (evalFastNoAnnot spec.vocabularies · v)) := by
          cases refTarget? with
          | none => simp [finalAllOf]
          | some t' =>
            cases allOf' with
            | none => simp [finalAllOf]
            | some bs => simp [finalAllOf]
        have hval : a15.valid = evalFastNoAnnot spec.vocabularies (.obj oFinal) v := by
          rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, happ]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hv15, hv14, hv13, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv1]
          have hvalEq : evalValidationB spec.vocabularies oFinal v = evalValidationB spec.vocabularies o v := by
            unfold evalValidationB; rfl
          rw [hvalEq]
          simp only [a0, h0]
          simp only [hcs, Bool.and_assoc]
          rw [← Bool.and_assoc (match (generalizing := false) refTarget? with | none => true | some t' => evalFastNoAnnot spec.vocabularies t' v),
              hAllCombine]
          dsimp only [oFinal]
          cases v <;> (simp only [Bool.and_true, Bool.true_and, containsFast_eq]; rfl)
        rw [← hval]
        cases hv : a15.valid <;> simp [hv, EvalOutcome.pass, EvalOutcome.fail]

/--
**Master Verified Local `$ref` Inlining Theorem**:
If `inlineLocalDefs root maxRefDepth = some inlined` succeeds for a registered resource `root`,
then `evalFastNoAnnot` on `inlined` is **sound and complete** with respect to the full
declarative JSON Schema specification `Spec.Validates`!
-/
theorem inlineLocalDefs_iff_validates
    {reg : Registry} {ctx : EvalCtx} {root inlined : Schema}
    {baseUri : String} {res : Resource} {maxRefDepth : Nat}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = ctx.spec)
    (hcb : ctx.dynamicScope.currentBaseUri = baseUri)
    (hcore : ctx.spec.vocabularies.core = true)
    (happ : ctx.spec.vocabularies.applicator = true)
    (hinl : inlineLocalDefs root maxRefDepth = some inlined)
    (v : Value) :
    evalFastNoAnnot ctx.spec.vocabularies inlined v = true ↔ Validates reg ctx root v := by
  unfold inlineLocalDefs at hinl
  split at hinl
  · rcases evalFuel_inlineRefs_eq hget hbase hschema hspec hcore happ
      inlined.size true maxRefDepth ctx root inlined v rfl hcb hinl (Nat.le_refl _) with
      ⟨out, hout, hval⟩
    have hEv : EvaluatesTo reg ctx root v out := ⟨inlined.size, hout⟩
    constructor
    · intro hf
      exact ⟨out, hEv, by rw [hval, hf]⟩
    · rintro ⟨out', hEv', hok⟩
      have heq := evaluatesTo_det hEv hEv'
      rw [heq, hok] at hval
      exact hval.symm
  · cases hinl

end Jsonschema.Optimize
