module

public import Jsonschema.Optimize.CompiledIR
public import Jsonschema.Spec.Properties

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec

/-!
# Formally Verified Compiled Node-Table IR (`$ref` DAGs, Recursive `$ref`s & Local `unevaluated*`)

Extends the verified fast compiler (`CompiledIR.lean`) to eliminate the fallback cliff on:
1. **Recursive local `$ref` schemas** (`"$ref": "#"`, `"#/$defs/<name>"`, linked lists, trees,
   mutually recursive `$defs`) with zero URI/pointer lookup and zero recursion-depth errors
   via a compile-time verified in-place acyclicity rank certificate (`checkProgramRanks`).
2. **Large DAG `$defs` schemas** (compiles each `$def` once into a dense `Array TableNode`,
   avoiding exponential AST blowup from inlining).
3. **Local `unevaluatedProperties` & `unevaluatedItems`** (with or without local `$ref`s!)
   via a compact `O(1)` `LocalTrack` structure instead of allocating full `List Annotation`
   trees, `JsonPointer` paths, or metadata annotations.

Main headline theorem:
- `evalProgram_iff_validates`: whenever `compileProgram ctx.spec.vocabularies root = some prog`
  succeeds for a registered resource `root`, `evalProgram prog v = true ↔ Spec.Validates reg ctx root v`!
-/

/-! ### 1. Compact Local Evaluation Tracker (`LocalTrack`) -/

/-- Compact summary of evaluated object properties and array indices at the *current*
instance location only (everything `unevaluatedProperties` / `unevaluatedItems` can observe). -/
structure LocalTrack where
  allProps : Bool := false
  props : Std.HashSet String := ∅
  allItems : Bool := false
  maxPrefix : Option Nat := none
  items : Std.HashSet Nat := ∅

namespace LocalTrack

def empty : LocalTrack := {}

@[inline] def isPropEval (t : @& LocalTrack) (k : @& String) : Bool :=
  t.allProps || t.props.contains k

@[inline] def isItemEval (t : @& LocalTrack) (i : Nat) : Bool :=
  t.allItems ||
  (match t.maxPrefix with | some m => decide (i ≤ m) | none => false) ||
  t.items.contains i

@[inline] def markProp (t : LocalTrack) (k : String) : LocalTrack :=
  if t.allProps then t else { t with props := t.props.insert k }

@[inline] def markAllProps (t : LocalTrack) : LocalTrack :=
  { t with allProps := true, props := ∅ }

@[inline] def markPrefix (t : LocalTrack) (m : Nat) : LocalTrack :=
  if t.allItems then t
  else
    let mp := match t.maxPrefix with | none => some m | some prev => some (max prev m)
    { t with maxPrefix := mp }

@[inline] def markItem (t : LocalTrack) (i : Nat) : LocalTrack :=
  if t.allItems then t else { t with items := t.items.insert i }

@[inline] def markAllItems (t : LocalTrack) : LocalTrack :=
  { t with allItems := true, maxPrefix := none, items := ∅ }

def merge (a b : LocalTrack) : LocalTrack :=
  let allP := a.allProps || b.allProps
  let props :=
    if allP then ∅
    else if a.props.isEmpty then b.props
    else if b.props.isEmpty then a.props
    else b.props.fold (fun acc k => acc.insert k) a.props
  let allI := a.allItems || b.allItems
  let mp :=
    if allI then none
    else match a.maxPrefix, b.maxPrefix with
      | none, m => m
      | m, none => m
      | some x, some y => some (max x y)
  let items :=
    if allI then ∅
    else if a.items.isEmpty then b.items
    else if b.items.isEmpty then a.items
    else b.items.fold (fun acc i => acc.insert i) a.items
  { allProps := allP, props := props, allItems := allI, maxPrefix := mp, items := items }

private theorem foldl_insert_contains {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (ks : List α) (s : Std.HashSet α) (x : α) :
    (ks.foldl (fun acc k => acc.insert k) s).contains x = (s.contains x || ks.any (· == x)) := by
  induction ks generalizing s with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Std.HashSet.contains_insert]
    ac_rfl

private theorem hashSet_fold_insert_contains {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (a b : Std.HashSet α) (x : α) :
    (b.fold (fun acc k => acc.insert k) a).contains x = (a.contains x || b.contains x) := by
  rw [Std.HashSet.fold_eq_foldl_toList, foldl_insert_contains]
  congr 1
  cases hb : b.contains x with
  | true =>
    have hm : x ∈ b.toList := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)
    exact List.any_eq_true.mpr ⟨x, hm, beq_self_eq_true x⟩
  | false =>
    cases h : b.toList.any (· == x) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨y, hym, hyx⟩
      have heq : y = x := beq_iff_eq.mp hyx
      subst heq
      have hc : b.contains y = true := Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hym)
      rw [hc] at hb; cases hb

theorem isPropEval_empty (k : String) : empty.isPropEval k = false := by
  simp [empty, isPropEval]

theorem isItemEval_empty (i : Nat) : empty.isItemEval i = false := by
  simp [empty, isItemEval]

theorem isPropEval_markProp (t : LocalTrack) (k p : String) :
    (t.markProp k).isPropEval p = (k == p || t.isPropEval p) := by
  unfold markProp isPropEval
  cases ha : t.allProps with
  | true => simp [ha]
  | false => simp [Std.HashSet.contains_insert]

theorem isPropEval_markAllProps (t : LocalTrack) (p : String) :
    t.markAllProps.isPropEval p = true := by
  simp [markAllProps, isPropEval]

theorem isItemEval_markPrefix (t : LocalTrack) (m i : Nat) :
    (t.markPrefix m).isItemEval i = (decide (i ≤ m) || t.isItemEval i) := by
  cases t with
  | mk allProps props allItems maxPrefix items =>
    unfold markPrefix isItemEval
    cases allItems with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases maxPrefix with
      | none => simp
      | some prev =>
        have hmax : decide (i ≤ max prev m) = (decide (i ≤ m) || decide (i ≤ prev)) := by
          by_cases h1 : i ≤ m <;> by_cases h2 : i ≤ prev <;> simp [h1, h2] <;> omega
        simp only [hmax, Bool.or_assoc]

theorem isItemEval_markItem (t : LocalTrack) (j i : Nat) :
    (t.markItem j).isItemEval i = (decide (j = i) || t.isItemEval i) := by
  cases t with
  | mk allProps props allItems maxPrefix items =>
    unfold markItem isItemEval
    cases allItems with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Std.HashSet.contains_insert]
      have hbeq : (j == i) = decide (j = i) := by by_cases h : j = i <;> simp [h]
      rw [hbeq]
      ac_rfl

theorem isItemEval_markAllItems (t : LocalTrack) (i : Nat) :
    t.markAllItems.isItemEval i = true := by
  simp [markAllItems, isItemEval]

theorem isPropEval_merge (a b : LocalTrack) (k : String) :
    (a.merge b).isPropEval k = (a.isPropEval k || b.isPropEval k) := by
  cases a with
  | mk ap1 p1 ai1 mp1 it1 =>
  cases b with
  | mk ap2 p2 ai2 mp2 it2 =>
  unfold merge isPropEval
  cases ap1 <;> cases ap2
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases he1 : p1.isEmpty with
    | true =>
      have h0 := (Std.HashSet.isEmpty_iff_forall_contains.mp he1) k
      simp [h0]
    | false =>
      cases he2 : p2.isEmpty with
      | true =>
        have h0 := (Std.HashSet.isEmpty_iff_forall_contains.mp he2) k
        simp [h0]
      | false =>
        simp [hashSet_fold_insert_contains]
  · simp
  · simp
  · simp

theorem isItemEval_merge (a b : LocalTrack) (i : Nat) :
    (a.merge b).isItemEval i = (a.isItemEval i || b.isItemEval i) := by
  cases a with
  | mk ap1 p1 ai1 mp1 it1 =>
  cases b with
  | mk ap2 p2 ai2 mp2 it2 =>
  unfold merge isItemEval
  cases ai1 <;> cases ai2
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hitems :
        (if it1.isEmpty = true then it2
         else if it2.isEmpty = true then it1
         else it2.fold (fun acc i => acc.insert i) it1).contains i =
        (it1.contains i || it2.contains i) := by
      cases he1 : it1.isEmpty with
      | true =>
        have h0 := (Std.HashSet.isEmpty_iff_forall_contains.mp he1) i
        simp [h0]
      | false =>
        cases he2 : it2.isEmpty with
        | true =>
          have h0 := (Std.HashSet.isEmpty_iff_forall_contains.mp he2) i
          simp [h0]
        | false =>
          simp [hashSet_fold_insert_contains]
    have hmp :
        (match (match mp1, mp2 with
          | none, m => m
          | m, none => m
          | some x, some y => some (max x y)) with
         | some m => decide (i ≤ m) | none => false) =
        ((match mp1 with | some m => decide (i ≤ m) | none => false) ||
         (match mp2 with | some m => decide (i ≤ m) | none => false)) := by
      cases mp1 <;> cases mp2 <;> try simp
      rename_i x y
      by_cases h1 : i ≤ x <;> by_cases h2 : i ≤ y <;> simp [h1, h2] <;> omega
    rw [hitems, hmp]
    ac_rfl
  · simp
  · simp
  · simp

/-- `LocalTrack.agrees t v annots loc` states that `t` records the *exact* same evaluated
object keys and array indices for `v` at `loc` as the full specification annotation list `annots`. -/
def agrees (t : LocalTrack) (v : Value) (annots : List Annotation) (loc : JsonPointer) : Prop :=
  match v with
  | .obj fs => ∀ kv ∈ fs, t.isPropEval kv.1 = Annotation.isPropEvaluatedAt annots loc kv.1
  | .arr xs => ∀ i < xs.length, t.isItemEval i = Annotation.isItemEvaluatedAt annots loc i
  | _ => True

theorem agrees_empty (v : Value) (loc : JsonPointer) :
    agrees empty v [] loc := by
  cases v <;> simp [agrees, isPropEval_empty, isItemEval_empty,
    Annotation.isPropEvaluatedAt_nil, Annotation.isItemEvaluatedAt_nil]

theorem agrees_merge {t1 t2 : LocalTrack} {v : Value} {a1 a2 : List Annotation} {loc : JsonPointer}
    (h1 : agrees t1 v a1 loc) (h2 : agrees t2 v a2 loc) :
    agrees (t1.merge t2) v (a1 ++ a2) loc := by
  cases v with
  | obj fs =>
    intro kv hkv
    rw [isPropEval_merge, Annotation.isPropEvaluatedAt_append, h1 kv hkv, h2 kv hkv]
  | arr xs =>
    intro i hi
    rw [isItemEval_merge, Annotation.isItemEvaluatedAt_append, h1 i hi, h2 i hi]
  | null | bool _ | num _ | str _ => trivial

theorem agrees_append_irrel {t : LocalTrack} {v : Value} {a1 a2 : List Annotation} {loc : JsonPointer}
    (h1 : agrees t v a1 loc)
    (hirrelP : ∀ p, Annotation.isPropEvaluatedAt a2 loc p = false)
    (hirrelI : ∀ i, Annotation.isItemEvaluatedAt a2 loc i = false) :
    agrees t v (a1 ++ a2) loc := by
  cases v with
  | obj fs =>
    intro kv hkv
    rw [Annotation.isPropEvaluatedAt_append, h1 kv hkv, hirrelP, Bool.or_false]
  | arr xs =>
    intro i hi
    rw [Annotation.isItemEvaluatedAt_append, h1 i hi, hirrelI, Bool.or_false]
  | null | bool _ | num _ | str _ => trivial

end LocalTrack

/-! ### 2. Annotation Instance-Location Prefix Invariant -/

/-- `p.isPrefixOf q` holds when `q` extends `p` by zero or more JSON Pointer segments. -/
def ptrPrefix (p q : JsonPointer) : Prop :=
  ∃ suf : List String, q.tokens = p.tokens ++ suf

theorem ptrPrefix_refl (p : JsonPointer) : ptrPrefix p p :=
  ⟨[], by simp⟩

theorem ptrPrefix_trans {a b c : JsonPointer} (h1 : ptrPrefix a b) (h2 : ptrPrefix b c) :
    ptrPrefix a c := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

theorem ptrPrefix_push (p : JsonPointer) (k : String) : ptrPrefix p (p.push k) :=
  ⟨[k], rfl⟩

theorem ptrPrefix_pushIndex (p : JsonPointer) (i : Nat) : ptrPrefix p (p.pushIndex i) :=
  ⟨[toString i], rfl⟩

theorem ptrPrefix_push_ne {p q : JsonPointer} {k : String} (h : ptrPrefix (p.push k) q) :
    (q == p) = false := by
  rcases h with ⟨suf, hsuf⟩
  cases p with
  | mk pts =>
    cases q with
    | mk qts =>
      change (qts == pts) = false
      cases hbeq : (qts == pts) with
      | false => rfl
      | true =>
        have heq : qts = pts := beq_iff_eq.mp hbeq
        subst heq
        simp only [JsonPointer.push] at hsuf
        have hlen := congrArg List.length hsuf
        simp only [List.length_append, List.length_singleton] at hlen
        omega

theorem ptrPrefix_pushIndex_ne {p q : JsonPointer} {i : Nat} (h : ptrPrefix (p.pushIndex i) q) :
    (q == p) = false :=
  ptrPrefix_push_ne (k := toString i) h

theorem isPropEvaluatedAt_of_strict_prefix {annots : List Annotation} {loc : JsonPointer} {k : String}
    (h : ∀ a ∈ annots, ptrPrefix (loc.push k) a.instanceLocation) (p : String) :
    Annotation.isPropEvaluatedAt annots loc p = false := by
  induction annots with
  | nil => rfl
  | cons a rest ih =>
    simp only [Annotation.isPropEvaluatedAt, List.any_cons]
    have hne : (a.instanceLocation != loc) = true := by
      simp [bne, ptrPrefix_push_ne (h a List.mem_cons_self)]
    have ha : a.evaluatesPropAt loc p = false := by
      unfold Annotation.evaluatesPropAt
      simp [hne]
    rw [ha, Bool.false_or]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem isItemEvaluatedAt_of_strict_prefix {annots : List Annotation} {loc : JsonPointer} {idx : Nat}
    (h : ∀ a ∈ annots, ptrPrefix (loc.pushIndex idx) a.instanceLocation) (i : Nat) :
    Annotation.isItemEvaluatedAt annots loc i = false := by
  induction annots with
  | nil => rfl
  | cons a rest ih =>
    simp only [Annotation.isItemEvaluatedAt, List.any_cons]
    have hne : (a.instanceLocation != loc) = true := by
      simp [bne, ptrPrefix_pushIndex_ne (h a List.mem_cons_self)]
    have ha : a.evaluatesItemAt loc i = false := by
      unfold Annotation.evaluatesItemAt
      simp [hne]
    rw [ha, Bool.false_or]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem collectDirectAnnotations_prefix (ctx : EvalCtx) (o : SchemaObj) (v : Value) :
    ∀ a ∈ collectDirectAnnotations ctx o v, ptrPrefix ctx.instanceLocation a.instanceLocation := by
  intro a ha
  unfold collectDirectAnnotations at ha
  simp only [List.mem_append, List.mem_map] at ha
  rcases ha with ((hmeta | hfmt) | hcont) | ⟨⟨k, val⟩, _, rfl⟩
  · split at hmeta
    · cases hmeta
    · simp only [List.mem_append] at hmeta
      rcases hmeta with (((((h | h) | h) | h) | h) | h) | h <;>
        (split at h <;> simp at h) <;> subst h <;> exact ptrPrefix_refl _
  · split at hfmt
    · cases hfmt
    · split at hfmt <;> simp at hfmt
      subst hfmt; exact ptrPrefix_refl _
  · split at hcont
    · cases hcont
    · cases v with
      | str _ =>
        simp only [List.mem_append] at hcont
        rcases hcont with (h | h) | h <;>
          (split at h <;> simp at h) <;> subst h <;> exact ptrPrefix_refl _
      | null | bool _ | num _ | arr _ | obj _ => cases hcont
  · exact ptrPrefix_refl _

/-- Every annotation emitted by `evalFuel reg fuel ctx s v` lies at or beneath `ctx.instanceLocation`. -/
theorem evalFuel_annots_prefix (reg : Registry) (fuel : Nat) (ctx : EvalCtx) (s : Schema)
    (v : Value) (out : EvalOutcome) (h : evalFuel reg fuel ctx s v = .ok out) :
    ∀ a ∈ out.annotations, ptrPrefix ctx.instanceLocation a.instanceLocation := by
  induction fuel generalizing ctx s v out with
  | zero => simp [evalFuel] at h
  | succ k ih =>
    rw [evalFuel] at h
    unfold evalNode at h
    cases s with
    | bool b =>
      cases b <;> simp [EvalOutcome.pass, EvalOutcome.fail] at h <;> subst h <;> intro a ha <;> cases ha
    | obj o =>
      dsimp only at h
      cases hbody : evalObjBody reg (evalFuel reg k) ctx o v with
      | err _ => rw [hbody] at h; cases h
      | outOfFuel => rw [hbody] at h; cases h
      | ok acc =>
        rw [hbody] at h
        simp only [StepResult.map, StepResult.ok.injEq] at h
        subst h
        -- Only valid outcomes retain annotations
        by_cases hv : acc.valid = true
        · simp only [hv, ↓reduceIte, EvalOutcome.pass]
          -- Prove step-by-step preservation of `∀ a ∈ acc.annots, ptrPrefix ctx.instanceLocation a.instanceLocation`
          let P (annots : List Annotation) : Prop :=
            ∀ a ∈ annots, ptrPrefix ctx.instanceLocation a.instanceLocation
          have hP_append : ∀ {l1 l2}, P l1 → P l2 → P (l1 ++ l2) := fun h1 h2 a ha => by
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact h1 a ha1
            · exact h2 a ha2
          have hP_add : ∀ {acc' : ObjAcc} {an}, P acc'.annots → P an → P (acc'.addAnnots an).annots :=
            fun h1 h2 => hP_append h1 h2
          have hP_merge : ∀ {acc' : ObjAcc} {res : EvalOutcome},
              P acc'.annots → P res.annotations → P (acc'.mergeOutcome res).annots := by
            intro acc' res h1 h2
            unfold ObjAcc.mergeOutcome
            cases res.valid <;> simp
            · exact h1
            · exact hP_append h1 h2
          have hP_singleton : ∀ (kw : String) (val : Value),
              P [⟨ctx.instanceLocation, ctx.schemaLocation, kw, val⟩] := fun _ _ a ha => by
            simp only [List.mem_singleton] at ha; subst ha; exact ptrPrefix_refl _
          have hP_foldStep : ∀ {α β : Type} {xs : List α} {init : β} {outB : β}
              {f : β → α → StepResult β} {Q : β → Prop},
              Q init →
              (∀ b x b', Q b → f b x = .ok b' → Q b') →
              foldStep f init xs = .ok outB → Q outB := by
            intro α β xs
            induction xs with
            | nil => intro init outB f Q hq _ hf; simp [foldStep] at hf; subst hf; exact hq
            | cons x rest ihr =>
              intro init outB f Q hq hstep hf
              simp only [foldStep] at hf
              cases hfx : f init x with
              | err _ => rw [hfx] at hf; cases hf
              | outOfFuel => rw [hfx] at hf; cases hf
              | ok b1 =>
                rw [hfx] at hf
                exact ihr (hstep init x b1 hq hfx) hstep hf
          have hP_foldStepIdx : ∀ {α β : Type} {xs : List α} {idx : Nat} {init : β} {outB : β}
              {f : β → Nat → α → StepResult β} {Q : β → Prop},
              Q init →
              (∀ b i x b', Q b → f b i x = .ok b' → Q b') →
              foldStepIdx f idx init xs = .ok outB → Q outB := by
            intro α β xs
            induction xs with
            | nil => intro idx init outB f Q hq _ hf; simp [foldStepIdx] at hf; subst hf; exact hq
            | cons x rest ihr =>
              intro idx init outB f Q hq hstep hf
              simp only [foldStepIdx] at hf
              cases hfx : f init idx x with
              | err _ => rw [hfx] at hf; cases hf
              | outOfFuel => rw [hfx] at hf; cases hf
              | ok b1 =>
                rw [hfx] at hf
                exact ihr (hstep init idx x b1 hq hfx) hstep hf
          have hP_child : ∀ {subCtx : EvalCtx} {subS : Schema} {subV : Value} {res : EvalOutcome},
              ptrPrefix ctx.instanceLocation subCtx.instanceLocation →
              evalFuel reg k subCtx subS subV = .ok res → P res.annotations :=
            fun {subCtx subS subV res} hpre hsub a ha =>
              ptrPrefix_trans hpre (ih subCtx subS subV res hsub a ha)
          have h_enter_loc : ∀ (kws : List String) (sub : Schema),
              (EvalCtx.enterSubschema reg ctx kws sub).instanceLocation = ctx.instanceLocation := by
            intro kws sub
            unfold EvalCtx.enterSubschema
            cases sub with
            | bool _ => rfl
            | obj so =>
              dsimp only
              split
              · split <;> rfl
              · rfl
          have hP_enter : ∀ {kws : List String} {subS : Schema} {subV : Value} {res : EvalOutcome},
              evalFuel reg k (EvalCtx.enterSubschema reg ctx kws subS) subS subV = .ok res →
              P res.annotations := by
            intro kws subS subV res hsub
            exact hP_child (subCtx := EvalCtx.enterSubschema reg ctx kws subS) (by rw [h_enter_loc]; exact ptrPrefix_refl _) hsub
          have hP_fromRes : ∀ {t : ResolvedTarget} {subS : Schema} {subV : Value} {res : EvalOutcome},
              evalFuel reg k (ctx.fromResolved t) subS subV = .ok res → P res.annotations := by
            intro t subS subV res hsub
            exact hP_child (subCtx := ctx.fromResolved t) (ptrPrefix_refl _) hsub
          -- Unpack `evalObjBody` bind chain
          unfold evalObjBody at hbody
          dsimp only at hbody
          have hbind : ∀ {α β : Type} {x : StepResult α} {f : α → StepResult β} {y : β},
              x.bind f = .ok y → ∃ a, x = .ok a ∧ f a = .ok y := by
            intro α β x f y hb
            cases x with
            | ok a => exact ⟨a, rfl, hb⟩
            | err _ => cases hb
            | outOfFuel => cases hb
          have hmap : ∀ {α β : Type} {x : StepResult α} {f : α → β} {y : β},
              x.map f = .ok y → ∃ a, x = .ok a ∧ f a = y := by
            intro α β x f y hm
            cases x with
            | ok a => simp only [StepResult.map, StepResult.ok.injEq] at hm; exact ⟨a, rfl, hm⟩
            | err _ => cases hm
            | outOfFuel => cases hm
          rcases hbind hbody with ⟨a1, hs1, hbody⟩
          rcases hbind hbody with ⟨a2, hs2, hbody⟩
          rcases hbind hbody with ⟨a3, hs3, hbody⟩
          rcases hbind hbody with ⟨a4, hs4, hbody⟩
          rcases hbind hbody with ⟨a5, hs5, hbody⟩
          rcases hbind hbody with ⟨a6, hs6, hbody⟩
          rcases hbind hbody with ⟨a7, hs7, hbody⟩
          rcases hbind hbody with ⟨a8, hs8, hbody⟩
          rcases hbind hbody with ⟨a9, hs9, hbody⟩
          rcases hbind hbody with ⟨a10, hs10, hbody⟩
          rcases hbind hbody with ⟨a11, hs11, hbody⟩
          rcases hbind hbody with ⟨a12, hs12, hbody⟩
          rcases hbind hbody with ⟨a13, hs13, hbody⟩
          rcases hbind hbody with ⟨a14, hs14, hbody⟩
          rcases hbind hbody with ⟨a15, hs15, hbody⟩
          rcases hbind hbody with ⟨a16, hs16, hs17⟩
          have hP0 : P [] := fun _ ha => by cases ha
          have hP1 : P a1.annots := by
            unfold evalRefStep at hs1
            split at hs1
            · injection hs1 with h1; rw [← h1]; exact hP0
            · split at hs1
              · injection hs1 with h1; rw [← h1]; exact hP0
              · split at hs1
                · cases hs1
                · rcases hmap hs1 with ⟨res, hres, rfl⟩
                  exact hP_merge hP0 (hP_fromRes hres)
          have hP2 : P a2.annots := by
            unfold evalDynamicRefStep at hs2
            split at hs2
            · injection hs2 with h2; rw [← h2]; exact hP1
            · split at hs2
              · injection hs2 with h2; rw [← h2]; exact hP1
              · split at hs2
                · cases hs2
                · rcases hmap hs2 with ⟨res, hres, rfl⟩
                  exact hP_merge hP1 (hP_fromRes hres)
          have hP3 : P a3.annots := by
            unfold evalAllOfStep at hs3
            split at hs3
            · injection hs3 with h3; rw [← h3]; exact hP2
            · split at hs3
              · injection hs3 with h3; rw [← h3]; exact hP2
              · rcases hmap hs3 with ⟨⟨okA, anA, erA⟩, hfold, rfl⟩
                have han : P anA := hP_foldStepIdx (Q := fun st => P st.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, an0, er0⟩ i sub ⟨ok1, an1, er1⟩ hq hst => by
                    rcases hmap hst with ⟨res, hres, heq⟩
                    cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                    · rcases heq with ⟨_, rfl, _⟩; exact hq
                    · rcases heq with ⟨_, rfl, _⟩; exact hP_append hq (hP_enter hres)) hfold
                cases okA with
                | false => exact hP2
                | true => exact hP_add hP2 han
          have hP4 : P a4.annots := by
            unfold evalAnyOfStep at hs4
            split at hs4
            · injection hs4 with h4; rw [← h4]; exact hP3
            · split at hs4
              · injection hs4 with h4; rw [← h4]; exact hP3
              · rcases hmap hs4 with ⟨⟨okA, anA, erA⟩, hfold, rfl⟩
                have han : P anA := hP_foldStepIdx (Q := fun st => P st.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, an0, er0⟩ i sub ⟨ok1, an1, er1⟩ hq hst => by
                    rcases hmap hst with ⟨res, hres, heq⟩
                    cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                    · rcases heq with ⟨_, rfl, _⟩; exact hq
                    · rcases heq with ⟨_, rfl, _⟩; exact hP_append hq (hP_enter hres)) hfold
                cases okA with
                | false => exact hP3
                | true => exact hP_add hP3 han
          have hP5 : P a5.annots := by
            unfold evalOneOfStep at hs5
            split at hs5
            · injection hs5 with h5; rw [← h5]; exact hP4
            · split at hs5
              · injection hs5 with h5; rw [← h5]; exact hP4
              · rcases hmap hs5 with ⟨⟨cnt, anO, erO⟩, hfold, rfl⟩
                have han : P anO := hP_foldStepIdx (Q := fun st => P st.2.1) (fun _ h => by cases h)
                  (fun ⟨c0, an0, er0⟩ i sub ⟨c1, an1, er1⟩ hq hst => by
                    rcases hmap hst with ⟨res, hres, heq⟩
                    cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                    · rcases heq with ⟨_, rfl, _⟩; exact hq
                    · rcases heq with ⟨_, rfl, _⟩; exact hP_append hq (hP_enter hres)) hfold
                by_cases hc : (cnt == 1) = true
                · simp only [hc, ↓reduceIte]; exact hP_add hP4 han
                · simp only [hc]; exact hP4
          have hP6 : P a6.annots := by
            unfold evalNotStep at hs6
            split at hs6
            · injection hs6 with h6; rw [← h6]; exact hP5
            · split at hs6
              · injection hs6 with h6; rw [← h6]; exact hP5
              · rcases hmap hs6 with ⟨res, _, rfl⟩
                cases res.valid <;> exact hP5
          have hP7 : P a7.annots := by
            unfold evalIfThenElseStep at hs7
            split at hs7
            · injection hs7 with h7; rw [← h7]; exact hP6
            · split at hs7
              · injection hs7 with h7; rw [← h7]; exact hP6
              · rcases hbind hs7 with ⟨ifRes, hif, hrest⟩
                cases hfv : ifRes.valid with
                | true =>
                  simp only [hfv, ↓reduceIte] at hrest
                  have hP6' : P (a6.addAnnots ifRes.annotations).annots :=
                    hP_add hP6 (hP_enter hif)
                  split at hrest
                  · injection hrest with h7; rw [← h7]; exact hP6'
                  · rcases hmap hrest with ⟨tRes, ht, rfl⟩
                    exact hP_merge hP6' (hP_enter ht)
                | false =>
                  simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hrest
                  split at hrest
                  · injection hrest with h7; rw [← h7]; exact hP6
                  · rcases hmap hrest with ⟨eRes, he, rfl⟩
                    exact hP_merge hP6 (hP_enter he)
          have hP8 : P a8.annots := by
            unfold evalDependentSchemasStep at hs8
            split at hs8
            · injection hs8 with h8; rw [← h8]; exact hP7
            · split at hs8
              · rcases hmap hs8 with ⟨⟨okD, anD, erD⟩, hfold, rfl⟩
                have han : P anD := hP_foldStep (Q := fun st => P st.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, an0, er0⟩ ⟨prop, sub⟩ ⟨ok1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, rfl, _⟩; exact hP_append hq (hP_enter hres)
                    · injection hst with heq; rcases heq with ⟨_, rfl, _⟩; exact hq) hfold
                cases okD with
                | false => exact hP7
                | true => exact hP_add hP7 han
              · injection hs8 with h8; rw [← h8]; exact hP7
          have hP9 : P a9.annots := by
            unfold evalPrefixItemsStep at hs9
            split at hs9
            · injection hs9 with h9; rw [← h9]; exact hP8
            · split at hs9
              · rcases hmap hs9 with ⟨⟨okP, maxIdx?, anP, erP⟩, hfold, rfl⟩
                have han : P anP := hP_foldStepIdx (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, m0, an0, er0⟩ i sub ⟨ok1, m1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_pushIndex _ i) hres)) hfold
                cases okP with
                | false => exact hP8
                | true =>
                  cases maxIdx? with
                  | none => exact hP_add hP8 han
                  | some _ => exact hP_add (hP_add hP8 han) (hP_singleton _ _)
              · injection hs9 with h9; rw [← h9]; exact hP8
          have hP10 : P a10.annots := by
            unfold evalItemsStep at hs10
            split at hs10
            · injection hs10 with h10; rw [← h10]; exact hP9
            · split at hs10
              · rcases hmap hs10 with ⟨⟨okI, appI, anI, erI⟩, hfold, rfl⟩
                have han : P anI := hP_foldStepIdx (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, ap0, an0, er0⟩ i item ⟨ok1, ap1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst <;> split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_pushIndex _ i) hres)
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_pushIndex _ i) hres)) hfold
                cases okI with
                | false => exact hP9
                | true =>
                  cases appI with
                  | false => exact hP_add hP9 han
                  | true => exact hP_add (hP_add hP9 han) (hP_singleton _ _)
              · injection hs10 with h10; rw [← h10]; exact hP9
          have hP11 : P a11.annots := by
            unfold evalContainsStep at hs11
            split at hs11
            · injection hs11 with h11; rw [← h11]; exact hP10
            · split at hs11
              · rcases hmap hs11 with ⟨⟨idxs, anC⟩, hfold, rfl⟩
                have han : P anC := hP_foldStepIdx (Q := fun st => P st.2) (fun _ h => by cases h)
                  (fun ⟨is0, an0⟩ i item ⟨is1, an1⟩ hq hst => by
                    rcases hmap hst with ⟨res, hres, heq⟩
                    cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                    · rcases heq with ⟨_, rfl⟩; exact hq
                    · rcases heq with ⟨_, rfl⟩; exact hP_append hq (hP_child (ptrPrefix_pushIndex _ i) hres)) hfold
                dsimp only
                split <;> split <;> split <;>
                  first | exact hP_add (hP_add hP10 han) (hP_singleton _ _) | exact hP10
              · injection hs11 with h11; rw [← h11]; exact hP10
          have hP12 : P a12.annots := by
            unfold evalPropertiesStep at hs12
            split at hs12
            · injection hs12 with h12; rw [← h12]; exact hP11
            · split at hs12
              · rcases hmap hs12 with ⟨⟨okP, ksP, anP, erP⟩, hfold, rfl⟩
                have han : P anP := hP_foldStep (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, ks0, an0, er0⟩ ⟨pk, sub⟩ ⟨ok1, ks1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_push _ pk) hres)) hfold
                cases okP with
                | false => exact hP11
                | true => exact hP_add (hP_add hP11 han) (hP_singleton _ _)
              · injection hs12 with h12; rw [← h12]; exact hP11
          have hP13 : P a13.annots := by
            unfold evalPatternPropertiesStep at hs13
            split at hs13
            · injection hs13 with h13; rw [← h13]; exact hP12
            · split at hs13
              · rcases hmap hs13 with ⟨⟨okP, ksP, anP, erP⟩, hfold, rfl⟩
                have han : P anP := hP_foldStep (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun st0 ⟨pat, sub⟩ st1 hq hinner =>
                    hP_foldStep (Q := fun st => P st.2.2.1) hq
                      (fun ⟨ok0, ks0, an0, er0⟩ ⟨pk, val⟩ ⟨ok1, ks1, an1, er1⟩ hq' hst => by
                        dsimp only at hst
                        split at hst
                        · rcases hmap hst with ⟨res, hres, heq⟩
                          cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                          · rcases heq with ⟨_, _, rfl, _⟩; exact hq'
                          · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq' (hP_child (ptrPrefix_push _ pk) hres)
                        · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq') hinner) hfold
                cases okP with
                | false => exact hP12
                | true => exact hP_add (hP_add hP12 han) (hP_singleton _ _)
              · injection hs13 with h13; rw [← h13]; exact hP12
          have hP14 : P a14.annots := by
            unfold evalAdditionalPropertiesStep at hs14
            split at hs14
            · injection hs14 with h14; rw [← h14]; exact hP13
            · split at hs14
              · rcases hmap hs14 with ⟨⟨okA, ksA, anA, erA⟩, hfold, rfl⟩
                have han : P anA := hP_foldStep (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, ks0, an0, er0⟩ ⟨pk, val⟩ ⟨ok1, ks1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_push _ pk) hres)) hfold
                cases okA with
                | false => exact hP13
                | true => exact hP_add (hP_add hP13 han) (hP_singleton _ _)
              · injection hs14 with h14; rw [← h14]; exact hP13
          have hP15 : P a15.annots := by
            unfold evalPropertyNamesStep at hs15
            split at hs15
            · injection hs15 with h15; rw [← h15]; exact hP14
            · split at hs15
              · rcases hmap hs15 with ⟨⟨okPn, erPn⟩, _, rfl⟩
                cases okPn <;> exact hP14
              · injection hs15 with h15; rw [← h15]; exact hP14
          have hP16 : P a16.annots := by
            unfold evalUnevaluatedItemsStep at hs16
            split at hs16
            · injection hs16 with h16; rw [← h16]; exact hP15
            · split at hs16
              · rcases hmap hs16 with ⟨⟨okU, appU, anU, erU⟩, hfold, rfl⟩
                have han : P anU := hP_foldStepIdx (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, ap0, an0, er0⟩ i item ⟨ok1, ap1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_pushIndex _ i) hres)) hfold
                cases okU with
                | false => exact hP15
                | true =>
                  cases appU with
                  | false => exact hP_add hP15 han
                  | true => exact hP_add (hP_add hP15 han) (hP_singleton _ _)
              · injection hs16 with h16; rw [← h16]; exact hP15
          have hP17 : P acc.annots := by
            unfold evalUnevaluatedPropertiesStep at hs17
            split at hs17
            · injection hs17 with h17; rw [← h17]; exact hP16
            · split at hs17
              · rcases hmap hs17 with ⟨⟨okU, ksU, anU, erU⟩, hfold, rfl⟩
                have han : P anU := hP_foldStep (Q := fun st => P st.2.2.1) (fun _ h => by cases h)
                  (fun ⟨ok0, ks0, an0, er0⟩ ⟨pk, val⟩ ⟨ok1, ks1, an1, er1⟩ hq hst => by
                    dsimp only at hst
                    split at hst
                    · injection hst with heq; rcases heq with ⟨_, _, rfl, _⟩; exact hq
                    · rcases hmap hst with ⟨res, hres, heq⟩
                      cases hv' : res.valid <;> simp only [hv', ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hq
                      · rcases heq with ⟨_, _, rfl, _⟩; exact hP_append hq (hP_child (ptrPrefix_push _ pk) hres)) hfold
                cases okU with
                | false => exact hP16
                | true => exact hP_add (hP_add hP16 han) (hP_singleton _ _)
              · injection hs17 with h17; rw [← h17]; exact hP16
          exact hP_append hP17 (collectDirectAnnotations_prefix ctx o v)
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]
          intro a ha; cases ha

/-! ### 3. Node-Table IR (`TableObj`, `TableNode`, `CompiledProgram`) -/

/-- Compiled object node inside a `CompiledProgram` node table: supports dense integer `$ref`
targets AND local `unevaluatedItems` / `unevaluatedProperties` alongside all compiled checks. -/
structure TableObj (α : Type) where
  checkValidation : Bool
  checkApplicator : Bool
  checkUnevaluated : Bool
  hasTypeCheck : Bool
  typeMask : UInt8
  enum? : Option CompiledEnum
  const? : Option Value
  multipleOf? : Option Decimal
  maximum? : Option Decimal
  exclusiveMaximum? : Option Decimal
  minimum? : Option Decimal
  exclusiveMinimum? : Option Decimal
  minLength? : Option Nat
  maxLength? : Option Nat
  pattern? : Option (Option Regex.Compiled)
  maxItems? : Option Nat
  minItems? : Option Nat
  uniqueItems : Bool
  maxProperties? : Option Nat
  minProperties? : Option Nat
  required? : Option (List String)
  dependentRequired? : Option (List (String × List String))
  ref? : Option Nat
  allOf? : Option (List α)
  anyOf? : Option (List α)
  oneOf? : Option (List α)
  not? : Option α
  ifThenElse? : Option (α × Option α × Option α)
  prefixItems? : Option (List α)
  items? : Option (Nat × α)
  contains? : Option (α × Nat × Option Nat)
  dependentSchemas? : Option (List (String × α))
  properties? : Option (List (String × α))
  patternProperties : List (Option Regex.Compiled × α)
  additionalProperties? : Option (Std.HashSet String × α)
  propertyNames? : Option α
  unevaluatedItems? : Option α
  unevaluatedProperties? : Option α
  needsFieldLookup : Bool
  hasObjFieldScan : Bool
  hasUneval : Bool

/-- Node inside a compiled node table. `.pure cs` delegates directly to the zero-overhead
`CompiledSchema` evaluator for `$ref`-free, annotation-free subtrees. -/
inductive TableNode where
  | pure (cs : CompiledSchema)
  | bool (b : Bool)
  | obj (o : TableObj TableNode)

/-- Compiled schema program: dense array of compiled nodes (index 0 = root, indices `1..N` = `$defs`)
paired with a compile-time verified in-place acyclicity rank certificate `ranks`. -/
structure CompiledProgram where
  nodes : Array TableNode
  ranks : Array Nat
  maxRank : Nat
  hasUneval : Bool

/-! ### 4. Helper Lemmas for Value & List Sizes -/

private theorem value_listSize_drop_le (xs : List Value) (n : Nat) :
    Value.listSize (xs.drop n) ≤ Value.listSize xs := by
  induction xs generalizing n with
  | nil => simp [Value.listSize]
  | cons x rest ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ m =>
      simp only [List.drop_succ_cons, Value.listSize]
      have := ih m
      omega

private theorem lookupField_mem {fs : List (String × Value)} {k : String} {val : Value}
    (h : Value.lookupField fs k = some val) : (k, val) ∈ fs := by
  induction fs with
  | nil => simp [Value.lookupField] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [Value.lookupField] at h
    split at h
    · rename_i heq
      have hk : k' = k := beq_iff_eq.mp heq
      injection h with hv
      subst hk; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupFieldAdaptive_size_lt (fs : List (String × Value))
    (useMap : Bool) (k : String) (val : Value)
    (h : lookupFieldAdaptive fs (if useMap then some (Value.buildFirstFieldMap fs) else none) k = some val) :
    val.size < (Value.obj fs).size := by
  rw [lookupFieldAdaptive_eq] at h
  exact Value.size_lt_obj_val (lookupField_mem h)

/-! ### 5. Direct-Style Total Node-Table Evaluator (`evalTableNode`) -/

private theorem value_listSize_drop_add_le (xs : List Value) (n : Nat) :
    Value.listSize (xs.drop n) + 1 ≤ 1 + Value.listSize xs := by
  have := value_listSize_drop_le xs n
  omega

private theorem lex3_of_le_lt {a1 a2 b c1 c2 : Nat} (ha : a1 ≤ a2) (hc : c1 < c2) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a1, b, c1) (a2, b, c2) := by
  by_cases hlt : a1 < a2
  · exact Prod.Lex.left _ _ hlt
  · have heq : a1 = a2 := by omega
    subst heq
    exact Prod.Lex.right _ (Prod.Lex.right _ hc)

mutual
/-- Fast, total, direct-style evaluator for `TableNode`.
Terminates lexicographically on `(v.size, inPlaceFuel, sizeOf tn)` — zero recursion-depth fuel
on values, zero `Option Bool` boxing, zero `List Annotation` allocation! -/
def evalTableNode (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (tn : @& TableNode) (v : @& Value) (needTrack : Bool) : Bool × LocalTrack :=
  match tn with
  | .pure cs => (evalCompiled cs v, LocalTrack.empty)
  | .bool b => (b, LocalTrack.empty)
  | .obj ⟨checkValidation, checkApplicator, checkUnevaluated, hasTypeCheck, typeMask, enum?, const?,
      multipleOf?, maximum?, exclusiveMaximum?, minimum?, exclusiveMinimum?,
      minLength?, maxLength?, pattern?, maxItems?, minItems?, uniqueItems,
      maxProperties?, minProperties?, required?, dependentRequired?,
      ref?, allOf?, anyOf?, oneOf?, not?, ifThenElse?,
      prefixItems?, items?, contains?,
      dependentSchemas?, properties?, patternProperties, additionalProperties?, propertyNames?,
      unevaluatedItems?, unevaluatedProperties?,
      needsFieldLookup, hasObjFieldScan, hasUneval⟩ =>
    let okUniv :=
      if !checkValidation then true
      else
        (if hasTypeCheck then checkTypeMask typeMask v else true) &&
        optBool enum? (fun ce => checkCompiledEnum ce v) &&
        optBool const? (fun c => checkConstB c v)
    bif !okUniv then (false, LocalTrack.empty) else
    let trackHere := needTrack || (checkUnevaluated && hasUneval)
    match v with
    | .obj fs =>
      let okObjSize :=
        if !checkValidation then true
        else
          optBool maxProperties? (fun k => decide (fs.length ≤ k)) &&
          optBool minProperties? (fun k => decide (fs.length ≥ k))
      bif !okObjSize then (false, LocalTrack.empty) else
      let useMap := needsFieldLookup && fs.length > 4
      let fieldMap? : Option (Std.HashMap String Value) :=
        if useMap then some (Value.buildFirstFieldMap fs) else none
      let okObjVal :=
        if !checkValidation then true
        else
          optBool required? (fun req => checkReqList fs fieldMap? req) &&
          optBool dependentRequired? (fun deps => checkDepReqList fs fieldMap? deps)
      bif !okObjVal then (false, LocalTrack.empty) else
      let (okRef, tr1) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target (.obj fs) trackHere
      bif !okRef then (false, LocalTrack.empty) else
      let (okApp, tr2) :=
        if !checkApplicator then (true, tr1)
        else
          let (okLog, trL) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? (.obj fs) trackHere tr1
          bif !okLog then (false, LocalTrack.empty) else
          let (okDep, trD) :=
            match dependentSchemas? with
            | none => (true, trL)
            | some deps => evalTableDepSchemas nodes maxRank inPlaceFuel deps fs fieldMap? trackHere trL
          bif !okDep then (false, LocalTrack.empty) else
          let (okProps, trP) :=
            match properties? with
            | none => (true, trD)
            | some props =>
              evalTableProps nodes maxRank inPlaceFuel props fs fieldMap?
                (fun k val h => lookupFieldAdaptive_size_lt fs useMap k val h) trackHere trD
          bif !okProps then (false, LocalTrack.empty) else
          if hasObjFieldScan then
            evalTableObjFields nodes maxRank inPlaceFuel patternProperties additionalProperties? propertyNames? fs trackHere trP
          else (true, trP)
      bif !okApp then (false, LocalTrack.empty) else
      let (okUneval, trFinal) :=
        if !checkUnevaluated then (true, tr2)
        else
          match unevaluatedProperties? with
          | none => (true, tr2)
          | some upS =>
            let okUp := evalTableUnevalProps nodes maxRank inPlaceFuel upS tr2 fs
            bif okUp then (true, if needTrack then tr2.markAllProps else LocalTrack.empty)
            else (false, LocalTrack.empty)
      bif !okUneval then (false, LocalTrack.empty)
      else (true, if needTrack then trFinal else LocalTrack.empty)
    | .arr xs =>
      let okArrVal :=
        if !checkValidation then true
        else
          optBool maxItems? (fun k => decide (xs.length ≤ k)) &&
          optBool minItems? (fun k => decide (xs.length ≥ k)) &&
          (if uniqueItems then Value.allUniqueFast xs else true)
      bif !okArrVal then (false, LocalTrack.empty) else
      let (okRef, tr1) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target (.arr xs) trackHere
      bif !okRef then (false, LocalTrack.empty) else
      let (okApp, tr2) :=
        if !checkApplicator then (true, tr1)
        else
          let (okLog, trL) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? (.arr xs) trackHere tr1
          bif !okLog then (false, LocalTrack.empty) else
          let (okPre, trPre) :=
            match prefixItems? with
            | none => (true, trL)
            | some ps =>
              let okP := evalTablePrefixItems nodes maxRank inPlaceFuel ps xs
              bif okP then
                let tr' := if trackHere && ps.length > 0 && xs.length > 0 then trL.markPrefix (ps.length - 1) else trL
                (true, tr')
              else (false, LocalTrack.empty)
          bif !okPre then (false, LocalTrack.empty) else
          let (okIt, trIt) :=
            match items? with
            | none => (true, trPre)
            | some (startIdx, itS) =>
              let okI := evalTableAllItems nodes maxRank inPlaceFuel itS (xs.drop startIdx)
              bif okI then
                let tr' := if trackHere && startIdx < xs.length then trPre.markAllItems else trPre
                (true, tr')
              else (false, LocalTrack.empty)
          bif !okIt then (false, LocalTrack.empty) else
          match contains? with
          | none => (true, trIt)
          | some (cS, minC, maxC?) =>
            evalTableContains nodes maxRank inPlaceFuel cS minC maxC? 0 0 xs trackHere trIt
      bif !okApp then (false, LocalTrack.empty) else
      let (okUneval, trFinal) :=
        if !checkUnevaluated then (true, tr2)
        else
          match unevaluatedItems? with
          | none => (true, tr2)
          | some uiS =>
            let okUi := evalTableUnevalItems nodes maxRank inPlaceFuel uiS tr2 0 xs
            bif okUi then (true, if needTrack then tr2.markAllItems else LocalTrack.empty)
            else (false, LocalTrack.empty)
      bif !okUneval then (false, LocalTrack.empty)
      else (true, if needTrack then trFinal else LocalTrack.empty)
    | .num n =>
      let okNumVal :=
        if !checkValidation then true
        else checkNumBounds multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum? n
      bif !okNumVal then (false, LocalTrack.empty) else
      let (okRef, _) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target (.num n) false
      bif !okRef then (false, LocalTrack.empty) else
      if !checkApplicator then (true, LocalTrack.empty)
      else
        let (okLog, _) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? (.num n) false LocalTrack.empty
        (okLog, LocalTrack.empty)
    | .str s =>
      let okStrVal :=
        if !checkValidation then true
        else checkStrChecks minLength? maxLength? pattern? s
      bif !okStrVal then (false, LocalTrack.empty) else
      let (okRef, _) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target (.str s) false
      bif !okRef then (false, LocalTrack.empty) else
      if !checkApplicator then (true, LocalTrack.empty)
      else
        let (okLog, _) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? (.str s) false LocalTrack.empty
        (okLog, LocalTrack.empty)
    | .null =>
      let (okRef, _) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target .null false
      bif !okRef then (false, LocalTrack.empty) else
      if !checkApplicator then (true, LocalTrack.empty)
      else
        let (okLog, _) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? .null false LocalTrack.empty
        (okLog, LocalTrack.empty)
    | .bool b =>
      let (okRef, _) :=
        match ref? with
        | none => (true, LocalTrack.empty)
        | some targetId =>
          match inPlaceFuel with
          | 0 => (false, LocalTrack.empty)
          | fuel' + 1 =>
            match nodes[targetId]? with
            | none => (false, LocalTrack.empty)
            | some target => evalTableNode nodes maxRank fuel' target (.bool b) false
      bif !okRef then (false, LocalTrack.empty) else
      if !checkApplicator then (true, LocalTrack.empty)
      else
        let (okLog, _) := evalTableLogical nodes maxRank inPlaceFuel allOf? anyOf? oneOf? not? ifThenElse? (.bool b) false LocalTrack.empty
        (okLog, LocalTrack.empty)
termination_by (v.size, inPlaceFuel, sizeOf tn)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; simp_wf; first | done | omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; first | done | omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; first | done | omega)
    | (apply lex3_of_le_lt
       · simp only [Value.size]; first | exact value_listSize_drop_add_le _ _ | omega
       · simp_wf; omega)

def evalTableLogical (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (allOf? anyOf? oneOf? : @& Option (List TableNode))
    (not? : @& Option TableNode)
    (ifThenElse? : @& Option (TableNode × Option TableNode × Option TableNode))
    (v : @& Value) (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  let (okAll, tr1) :=
    match allOf? with
    | none => (true, acc)
    | some subs => evalTableAllOf nodes maxRank inPlaceFuel subs v needTrack acc
  bif !okAll then (false, LocalTrack.empty) else
  let (okAny, tr2) :=
    match anyOf? with
    | none => (true, tr1)
    | some subs => evalTableAnyOf nodes maxRank inPlaceFuel subs v needTrack false tr1
  bif !okAny then (false, LocalTrack.empty) else
  let (okOne, tr3) :=
    match oneOf? with
    | none => (true, tr2)
    | some subs => evalTableOneOf nodes maxRank inPlaceFuel subs v needTrack false tr2
  bif !okOne then (false, LocalTrack.empty) else
  let okNot :=
    match not? with
    | none => true
    | some sub => !(evalTableNode nodes maxRank inPlaceFuel sub v false).1
  bif !okNot then (false, LocalTrack.empty) else
  match ifThenElse? with
  | none => (true, tr3)
  | some (ifS, then?, else?) =>
    let (okIf, trIf) := evalTableNode nodes maxRank inPlaceFuel ifS v needTrack
    bif okIf then
      let tr4 := if needTrack then tr3.merge trIf else tr3
      match then? with
      | none => (true, tr4)
      | some t =>
        let (okT, trT) := evalTableNode nodes maxRank inPlaceFuel t v needTrack
        bif okT then (true, if needTrack then tr4.merge trT else tr4)
        else (false, LocalTrack.empty)
    else
      match else? with
      | none => (true, tr3)
      | some e =>
        let (okE, trE) := evalTableNode nodes maxRank inPlaceFuel e v needTrack
        bif okE then (true, if needTrack then tr3.merge trE else tr3)
        else (false, LocalTrack.empty)
termination_by (v.size, inPlaceFuel, sizeOf allOf? + sizeOf anyOf? + sizeOf oneOf? + sizeOf not? + sizeOf ifThenElse?)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega)

def evalTableAllOf (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (ss : @& List TableNode) (v : @& Value) (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match ss with
  | [] => (true, acc)
  | s :: rest =>
    let (ok, tr) := evalTableNode nodes maxRank inPlaceFuel s v needTrack
    bif ok then
      let acc' := if needTrack then acc.merge tr else acc
      evalTableAllOf nodes maxRank inPlaceFuel rest v needTrack acc'
    else (false, LocalTrack.empty)
termination_by (v.size, inPlaceFuel, sizeOf ss)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega)

def evalTableAnyOf (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (ss : @& List TableNode) (v : @& Value) (needTrack : Bool) (found : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match ss with
  | [] => (found, acc)
  | s :: rest =>
    let (ok, tr) := evalTableNode nodes maxRank inPlaceFuel s v needTrack
    bif ok then
      bif !needTrack then (true, acc)
      else evalTableAnyOf nodes maxRank inPlaceFuel rest v true true (acc.merge tr)
    else evalTableAnyOf nodes maxRank inPlaceFuel rest v needTrack found acc
termination_by (v.size, inPlaceFuel, sizeOf ss)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega)

def evalTableOneOf (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (ss : @& List TableNode) (v : @& Value) (needTrack : Bool) (seen : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match ss with
  | [] => (seen, acc)
  | s :: rest =>
    let (ok, tr) := evalTableNode nodes maxRank inPlaceFuel s v needTrack
    bif ok then
      bif seen then (false, LocalTrack.empty)
      else
        let acc' := if needTrack then acc.merge tr else acc
        evalTableOneOf nodes maxRank inPlaceFuel rest v needTrack true acc'
    else evalTableOneOf nodes maxRank inPlaceFuel rest v needTrack seen acc
termination_by (v.size, inPlaceFuel, sizeOf ss)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega)

def evalTableDepSchemas (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (deps : @& List (String × TableNode)) (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value)) (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match deps with
  | [] => (true, acc)
  | (k, sub) :: rest =>
    bif hasFieldAdaptive fs m? k then
      let (ok, tr) := evalTableNode nodes maxRank inPlaceFuel sub (.obj fs) needTrack
      bif ok then
        let acc' := if needTrack then acc.merge tr else acc
        evalTableDepSchemas nodes maxRank inPlaceFuel rest fs m? needTrack acc'
      else (false, LocalTrack.empty)
    else evalTableDepSchemas nodes maxRank inPlaceFuel rest fs m? needTrack acc
termination_by ((Value.obj fs).size, inPlaceFuel, sizeOf deps)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega)

def evalTablePrefixItems (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (ps : @& List TableNode) (xs : @& List Value) : Bool :=
  match ps, xs with
  | [], _ => true
  | _, [] => true
  | s :: ss, x :: rest =>
    (evalTableNode nodes maxRank maxRank s x false).1 &&
    evalTablePrefixItems nodes maxRank inPlaceFuel ss rest
termination_by (Value.listSize xs + 1, inPlaceFuel, sizeOf ps)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    have := Value.size_pos x
    simp only [Value.listSize]
    omega

def evalTableAllItems (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (sub : @& TableNode) (xs : @& List Value) : Bool :=
  match xs with
  | [] => true
  | x :: rest =>
    (evalTableNode nodes maxRank maxRank sub x false).1 &&
    evalTableAllItems nodes maxRank inPlaceFuel sub rest
termination_by (Value.listSize xs + 1, inPlaceFuel, sizeOf sub)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    have := Value.size_pos x
    simp only [Value.listSize]
    omega

def evalTableContains (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (sub : @& TableNode) (minC : Nat) (maxC? : Option Nat) (idx : Nat) (cnt : Nat)
    (xs : @& List Value) (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match xs with
  | [] =>
    let ok := decide (cnt ≥ minC) &&
      match maxC? with | none => true | some maxC => decide (cnt ≤ maxC)
    (ok, if ok then acc else LocalTrack.empty)
  | x :: rest =>
    let matched := (evalTableNode nodes maxRank maxRank sub x false).1
    let cnt' := bif matched then cnt + 1 else cnt
    let acc' := if needTrack && matched then acc.markItem idx else acc
    match maxC? with
    | none =>
      bif !needTrack && decide (cnt' ≥ minC) then (true, acc')
      else evalTableContains nodes maxRank inPlaceFuel sub minC none (idx + 1) cnt' rest needTrack acc'
    | some maxC =>
      bif decide (cnt' > maxC) then (false, LocalTrack.empty)
      else evalTableContains nodes maxRank inPlaceFuel sub minC (some maxC) (idx + 1) cnt' rest needTrack acc'
termination_by (Value.listSize xs + 1, inPlaceFuel, sizeOf sub)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    have := Value.size_pos x
    simp only [Value.listSize]
    omega

def evalTableProps (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (props : @& List (String × TableNode)) (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value))
    (hm : ∀ k val, lookupFieldAdaptive fs m? k = some val → val.size < (Value.obj fs).size)
    (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match props with
  | [] => (true, acc)
  | (k, sub) :: rest =>
    match _hlk : lookupFieldAdaptive fs m? k with
    | none => evalTableProps nodes maxRank inPlaceFuel rest fs m? hm needTrack acc
    | some val =>
      let ok := (evalTableNode nodes maxRank maxRank sub val false).1
      bif ok then
        let acc' := if needTrack then acc.markProp k else acc
        evalTableProps nodes maxRank inPlaceFuel rest fs m? hm needTrack acc'
      else (false, LocalTrack.empty)
termination_by ((Value.obj fs).size, inPlaceFuel, sizeOf props)
decreasing_by
  · apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega
  · apply Prod.Lex.left; exact hm k val _hlk
  · apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega

def evalTablePatPropsForField (nodes : @& Array TableNode) (maxRank : Nat)
    (pps : @& List (Option Regex.Compiled × TableNode))
    (k : @& String) (val : @& Value) (matched : Bool) : PatPropRes :=
  match pps with
  | [] => if matched then .matched else .noMatch
  | (r?, sub) :: rest =>
    bif matchCompiledRegex r? k then
      bif (evalTableNode nodes maxRank maxRank sub val false).1 then
        evalTablePatPropsForField nodes maxRank rest k val true
      else .failed
    else evalTablePatPropsForField nodes maxRank rest k val matched
termination_by (val.size + 1, maxRank + 1, sizeOf pps)
decreasing_by
  · apply Prod.Lex.left; simp_wf
  · apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega
  · apply Prod.Lex.right; apply Prod.Lex.right; simp_wf; omega

def evalTableObjFields (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (pps : @& List (Option Regex.Compiled × TableNode))
    (add? : @& Option (Std.HashSet String × TableNode))
    (pn? : @& Option TableNode)
    (fs : @& List (String × Value)) (needTrack : Bool) (acc : LocalTrack) : Bool × LocalTrack :=
  match fs with
  | [] =>
    let acc' :=
      if needTrack && add?.isSome then acc.markAllProps else acc
    (true, acc')
  | (k, val) :: rest =>
    let okPn :=
      match pn? with
      | none => true
      | some pnS => (evalTableNode nodes maxRank maxRank pnS (.str k) false).1
    bif !okPn then (false, LocalTrack.empty) else
    let ppRes :=
      if pps.isEmpty then PatPropRes.noMatch
      else evalTablePatPropsForField nodes maxRank pps k val false
    match ppRes with
    | .failed => (false, LocalTrack.empty)
    | .noMatch =>
      let okAdd :=
        match add? with
        | none => true
        | some (propSet, addS) =>
          bif propSet.contains k then true
          else (evalTableNode nodes maxRank maxRank addS val false).1
      bif !okAdd then (false, LocalTrack.empty) else
      evalTableObjFields nodes maxRank inPlaceFuel pps add? pn? rest needTrack acc
    | .matched =>
      let acc' :=
        if needTrack && !add?.isSome then acc.markProp k else acc
      evalTableObjFields nodes maxRank inPlaceFuel pps add? pn? rest needTrack acc'
termination_by (Value.fieldsSize fs + 1, inPlaceFuel, sizeOf pps + sizeOf add? + sizeOf pn? + 1)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    try (have := Value.size_pos val; simp only [Value.size, Value.fieldsSize])
    try omega

def evalTableUnevalItems (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (uiS : @& TableNode) (track : @& LocalTrack) (idx : Nat) (xs : @& List Value) : Bool :=
  match xs with
  | [] => true
  | x :: rest =>
    (bif track.isItemEval idx then true
     else (evalTableNode nodes maxRank maxRank uiS x false).1) &&
    evalTableUnevalItems nodes maxRank inPlaceFuel uiS track (idx + 1) rest
termination_by (Value.listSize xs + 1, inPlaceFuel, sizeOf uiS)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    have := Value.size_pos x
    simp only [Value.listSize]
    omega

def evalTableUnevalProps (nodes : @& Array TableNode) (maxRank : Nat) (inPlaceFuel : Nat)
    (upS : @& TableNode) (track : @& LocalTrack) (fs : @& List (String × Value)) : Bool :=
  match fs with
  | [] => true
  | (k, val) :: rest =>
    (bif track.isPropEval k then true
     else (evalTableNode nodes maxRank maxRank upS val false).1) &&
    evalTableUnevalProps nodes maxRank inPlaceFuel upS track rest
termination_by (Value.fieldsSize fs + 1, inPlaceFuel, sizeOf upS)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    have := Value.size_pos val
    simp only [Value.fieldsSize]
    omega
end

/-- Top-level evaluation entry point for a compiled node-table program. -/
@[inline] def evalProgram (prog : @& CompiledProgram) (v : @& Value) : Bool :=
  match prog.nodes[0]? with
  | none => false
  | some rootNode => (evalTableNode prog.nodes prog.maxRank prog.maxRank rootNode v false).1

/-! ### 6. Compile-Time Rank Certificate & Program Compiler -/

mutual
/-- Decidable certificate verifying that:
- every in-place `$ref` target inside `tn` has index `< nNodes` and `ranks[target] < bound`, AND
- every value-descending subschema inside `tn` satisfies `checkNodeRank nNodes ranks maxRank maxRank child`. -/
def checkNodeRank (nNodes : Nat) (ranks : Array Nat) (maxRank : Nat) (bound : Nat) :
    TableNode → Bool
  | .pure _ | .bool _ => true
  | .obj ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ref?, allOf?, anyOf?, oneOf?, not?, ifThenElse?,
      prefixItems?, items?, contains?, dependentSchemas?,
      properties?, patternProperties, additionalProperties?, propertyNames?,
      unevaluatedItems?, unevaluatedProperties?, _, _, _⟩ =>
    let okRef :=
      match ref? with
      | none => true
      | some tid =>
        decide (tid < nNodes) &&
        match ranks[tid]? with
        | none => false
        | some r => decide (r < bound)
    let okInPlace :=
      okRef &&
      (match allOf? with | none => true | some ss => checkListRank nNodes ranks maxRank bound ss) &&
      (match anyOf? with | none => true | some ss => checkListRank nNodes ranks maxRank bound ss) &&
      (match oneOf? with | none => true | some ss => checkListRank nNodes ranks maxRank bound ss) &&
      (match not? with | none => true | some sub => checkNodeRank nNodes ranks maxRank bound sub) &&
      (match ifThenElse? with
        | none => true
        | some (i, t?, e?) =>
          checkNodeRank nNodes ranks maxRank bound i &&
          (match t? with | none => true | some t => checkNodeRank nNodes ranks maxRank bound t) &&
          (match e? with | none => true | some e => checkNodeRank nNodes ranks maxRank bound e)) &&
      (match dependentSchemas? with | none => true | some ds => checkAssocRank nNodes ranks maxRank bound ds)
    let okChild :=
      (match prefixItems? with | none => true | some ps => checkListRank nNodes ranks maxRank maxRank ps) &&
      (match items? with | none => true | some (_, itS) => checkNodeRank nNodes ranks maxRank maxRank itS) &&
      (match contains? with | none => true | some (cS, _, _) => checkNodeRank nNodes ranks maxRank maxRank cS) &&
      (match properties? with | none => true | some ps => checkAssocRank nNodes ranks maxRank maxRank ps) &&
      checkPatRank nNodes ranks maxRank maxRank patternProperties &&
      (match additionalProperties? with | none => true | some (_, addS) => checkNodeRank nNodes ranks maxRank maxRank addS) &&
      (match propertyNames? with | none => true | some pnS => checkNodeRank nNodes ranks maxRank maxRank pnS) &&
      (match unevaluatedItems? with | none => true | some uiS => checkNodeRank nNodes ranks maxRank maxRank uiS) &&
      (match unevaluatedProperties? with | none => true | some upS => checkNodeRank nNodes ranks maxRank maxRank upS)
    okInPlace && okChild
termination_by tn => sizeOf tn
decreasing_by all_goals (simp_wf; omega)

def checkListRank (nNodes : Nat) (ranks : Array Nat) (maxRank bound : Nat) : List TableNode → Bool
  | [] => true
  | s :: rest => checkNodeRank nNodes ranks maxRank bound s && checkListRank nNodes ranks maxRank bound rest
termination_by xs => sizeOf xs

def checkAssocRank (nNodes : Nat) (ranks : Array Nat) (maxRank bound : Nat) : List (String × TableNode) → Bool
  | [] => true
  | (_, s) :: rest => checkNodeRank nNodes ranks maxRank bound s && checkAssocRank nNodes ranks maxRank bound rest
termination_by xs => sizeOf xs

def checkPatRank (nNodes : Nat) (ranks : Array Nat) (maxRank bound : Nat) : List (Option Regex.Compiled × TableNode) → Bool
  | [] => true
  | (_, s) :: rest => checkNodeRank nNodes ranks maxRank bound s && checkPatRank nNodes ranks maxRank bound rest
termination_by xs => sizeOf xs
end

/-- Verify the rank certificate across all nodes in a `CompiledProgram`. -/
def checkProgramRanks (nodes : Array TableNode) (ranks : Array Nat) (maxRank : Nat) : Bool :=
  decide (0 < nodes.size) &&
  decide (ranks.size == nodes.size) &&
  (List.range nodes.size).all fun i =>
    match nodes[i]?, ranks[i]? with
    | some tn, some r => decide (r ≤ maxRank) && checkNodeRank nodes.size ranks maxRank r tn
    | _, _ => false

mutual
/-- Collect direct in-place `$ref` target IDs reachable from a `TableNode`. -/
def collectInPlaceRefs : TableNode → List Nat
  | .pure _ | .bool _ => []
  | .obj ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ref?, allOf?, anyOf?, oneOf?, not?, ifThenElse?,
      _, _, _, dependentSchemas?, _, _, _, _, _, _, _, _, _⟩ =>
    (match ref? with | none => [] | some tid => [tid]) ++
    (match allOf? with | none => [] | some ss => collectInPlaceRefsList ss) ++
    (match anyOf? with | none => [] | some ss => collectInPlaceRefsList ss) ++
    (match oneOf? with | none => [] | some ss => collectInPlaceRefsList ss) ++
    (match not? with | none => [] | some sub => collectInPlaceRefs sub) ++
    (match ifThenElse? with
      | none => []
      | some (i, t?, e?) =>
        collectInPlaceRefs i ++
        (match t? with | none => [] | some t => collectInPlaceRefs t) ++
        (match e? with | none => [] | some e => collectInPlaceRefs e)) ++
    (match dependentSchemas? with | none => [] | some ds => collectInPlaceRefsAssoc ds)
termination_by tn => sizeOf tn
decreasing_by all_goals (simp_wf; omega)

def collectInPlaceRefsList : List TableNode → List Nat
  | [] => []
  | s :: rest => collectInPlaceRefs s ++ collectInPlaceRefsList rest
termination_by xs => sizeOf xs

def collectInPlaceRefsAssoc : List (String × TableNode) → List Nat
  | [] => []
  | (_, s) :: rest => collectInPlaceRefs s ++ collectInPlaceRefsAssoc rest
termination_by xs => sizeOf xs
end

/-- Compute topological ranks for in-place edges via Bellman-Ford relaxation (untrusted heuristic;
verified by `checkProgramRanks`). Returns `none` if an in-place cycle exists. -/
def computeRanks (nodes : Array TableNode) : Option (Array Nat × Nat) :=
  let n := nodes.size
  if n == 0 then none
  else
    let edges : Array (List Nat) := nodes.map collectInPlaceRefs
    let rec relax (iters : Nat) (ranks : Array Nat) : Option (Array Nat) :=
      match iters with
      | 0 => some ranks
      | iters' + 1 =>
        let (changed, ranks') := Id.run do
          let mut changed := false
          let mut r := ranks
          for i in [:n] do
            let mut cur := r[i]!
            for j in edges[i]! do
              if j < n then
                let needed := r[j]! + 1
                if needed > cur then
                  cur := needed
                  changed := true
            if cur ≠ r[i]! then
              r := r.set! i cur
          return (changed, r)
        if !changed then some ranks'
        else if ranks'.any (fun x => x ≥ n) then none
        else relax iters' ranks'
    match relax (n + 1) (Array.replicate n 0) with
    | none => none
    | some ranks =>
      let maxR := (ranks.foldl max 0) + 1
      if checkProgramRanks nodes ranks maxR then some (ranks, maxR)
      else none

mutual
/-- Check whether a schema or any subschema contains `unevaluatedItems` or `unevaluatedProperties`. -/
def schemaHasUneval : Schema → Bool
  | .bool _ => false
  | .obj o => objHasUneval o
termination_by s => sizeOf s

def objHasUneval : SchemaObj → Bool
  | { allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    unevaluatedItems.isSome || unevaluatedProperties.isSome ||
    (match allOf with | none => false | some ss => listHasUneval ss) ||
    (match anyOf with | none => false | some ss => listHasUneval ss) ||
    (match oneOf with | none => false | some ss => listHasUneval ss) ||
    (match «not» with | none => false | some s => schemaHasUneval s) ||
    (match «if» with | none => false | some s => schemaHasUneval s) ||
    (match «then» with | none => false | some s => schemaHasUneval s) ||
    (match «else» with | none => false | some s => schemaHasUneval s) ||
    (match dependentSchemas with | none => false | some ps => assocHasUneval ps) ||
    (match prefixItems with | none => false | some ss => listHasUneval ss) ||
    (match items with | none => false | some s => schemaHasUneval s) ||
    (match contains with | none => false | some s => schemaHasUneval s) ||
    (match properties with | none => false | some ps => assocHasUneval ps) ||
    (match patternProperties with | none => false | some ps => assocHasUneval ps) ||
    (match additionalProperties with | none => false | some s => schemaHasUneval s) ||
    (match propertyNames with | none => false | some s => schemaHasUneval s) ||
    (match unevaluatedItems with | none => false | some s => schemaHasUneval s) ||
    (match unevaluatedProperties with | none => false | some s => schemaHasUneval s)
termination_by o => sizeOf o
decreasing_by all_goals (simp_wf; omega)

def listHasUneval : List Schema → Bool
  | [] => false
  | s :: rest => schemaHasUneval s || listHasUneval rest
termination_by xs => sizeOf xs

def assocHasUneval : List (String × Schema) → Bool
  | [] => false
  | (_, s) :: rest => schemaHasUneval s || assocHasUneval rest
termination_by xs => sizeOf xs
end

theorem obj_size_unevalItems_lt {o : SchemaObj} {sub : Schema}
    (heq : o.unevaluatedItems = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

theorem obj_size_unevalProps_lt {o : SchemaObj} {sub : Schema}
    (heq : o.unevaluatedProperties = some sub) : sub.size < (Schema.obj o).size := by
  cases o; simp only at heq; subst heq; simp [Schema.size, Schema.objSize, Schema.optSize]; omega

/-- Local ref lookup mapping `"#"` → `0` and `"#/$defs/<name>"` → `1 + idx` in `o.defs`. -/
def findDefIdx (defs : List (String × Schema)) (name : String) (idx : Nat := 0) : Option Nat :=
  match defs with
  | [] => none
  | (k, sub) :: rest =>
    if k == name then
      if (match sub with | .obj so => so.id.isNone | .bool _ => true) then some idx else none
    else findDefIdx rest name (idx + 1)

def localRefIdx (root : Schema) (refStr : String) : Option Nat :=
  if refStr == "#" then some 0
  else
    match Registry.parseSimpleDefRef refStr with
    | some defName =>
      match root with
      | .obj o => (findDefIdx o.defs defName 0).map (· + 1)
      | .bool _ => none
    | none => none

/-- Array of target schemas indexed by `localRefIdx root`: index `0` is `root`, indices `1..N`
are the `$defs` values of `root`. -/
def rootSchemaTable (root : Schema) : Array Schema :=
  match root with
  | .bool _ => #[root]
  | .obj o => #[root] ++ (o.defs.map Prod.snd).toArray

private theorem findDefIdx_spec (defs : List (String × Schema)) (name : String) (base idx : Nat)
    (h : findDefIdx defs name base = some idx) :
    ∃ k' sub,
      defs.find? (fun p => p.1 == name) = some (k', sub) ∧
      (match sub with | .obj so => so.id.isNone | .bool _ => true) = true ∧
      idx ≥ base ∧
      (defs.map Prod.snd)[idx - base]? = some sub := by
  induction defs generalizing base with
  | nil => simp [findDefIdx] at h
  | cons p rest ih =>
    rcases p with ⟨k, sub⟩
    simp only [findDefIdx] at h
    by_cases hk : (k == name) = true
    · simp only [hk, ↓reduceIte] at h
      cases hid : (match sub with | .obj so => so.id.isNone | .bool _ => true) with
      | false => simp [hid] at h
      | true =>
        simp only [hid, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨k, sub, ?_, hid, Nat.le_refl _, ?_⟩
        · simp [List.find?, hk]
        · simp
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (base + 1) h with ⟨k', sub', hfind, hid, hge, hget⟩
      refine ⟨k', sub', ?_, hid, by omega, ?_⟩
      · simp [List.find?, hk, hfind]
      · have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

/-- Soundness of `localRefIdx` against `Registry.localRefLookup` and `rootSchemaTable`! -/
theorem localRefIdx_spec (root : Schema) (refStr : String) (tid : Nat)
    (h : localRefIdx root refStr = some tid) :
    ∃ target,
      (rootSchemaTable root)[tid]? = some target ∧
      Registry.localRefLookup root refStr = some target := by
  unfold localRefIdx at h
  unfold Registry.localRefLookup
  by_cases hhash : (refStr == "#") = true
  · simp only [hhash, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    cases root <;> simp [rootSchemaTable]
  · simp only [hhash, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hp : Registry.parseSimpleDefRef refStr with
    | none => rw [hp] at h; cases h
    | some defName =>
      rw [hp] at h
      cases root with
      | bool _ => cases h
      | obj o =>
        dsimp only at h
        cases hf : findDefIdx o.defs defName 0 with
        | none => rw [hf] at h; cases h
        | some idx =>
          rw [hf] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rcases findDefIdx_spec o.defs defName 0 idx hf with ⟨k', sub, hfind, hid, _, hget⟩
          simp only [Nat.sub_zero] at hget
          refine ⟨sub, ?_, ?_⟩
          · simp only [rootSchemaTable, Array.getElem?_append, Array.size_singleton, Nat.add_sub_cancel]
            have hlt : ¬(idx + 1 < 1) := by omega
            simp only [hlt, ↓reduceIte]
            rw [List.getElem?_toArray]
            exact hget
          · simp only [hfind]
            cases sub with
            | bool _ => rfl
            | obj so => simpa using hid

/-- Check whether `o.unknown` contains any reserved applicator/unevaluated keyword name
(always `false` for schemas deserialized via `Schema.fromValue`). -/
def hasUnknownEvalKeyword (unk : List (String × Value)) : Bool :=
  unk.any fun (k, _) =>
    k == "properties" || k == "patternProperties" || k == "additionalProperties" ||
    k == "unevaluatedProperties" || k == "prefixItems" || k == "items" ||
    k == "contains" || k == "unevaluatedItems"

/-- Compile a `Schema` into a `TableNode`.
- `isRoot`: allows `$id` on the root node only.
- `allowPure`: when `true` and `!s.mayNeedAnnotations && noSubVocabSwitch s`, emits `.pure (compilePure vocabs s)`!
- Value-descending children always pass `allowPure := true` (unless they themselves have `unevaluated*`,
  in which case `mayNeedAnnotations` is `true` anyway). -/
def compileTableNode (vocabs : Vocabularies) (refIdx : String → Option Nat)
    (isRoot : Bool) (allowPure : Bool) (s : Schema) : Option TableNode :=
  if allowPure && !s.mayNeedAnnotations && (if isRoot then noSubVocabSwitch s else noVocabSwitch s) then
    some (.pure (compilePure vocabs s))
  else
    match s with
    | .bool b => some (.bool b)
    | .obj o =>
      if !isRoot && o.id.isSome then none
      else if o.dynamicRef.isSome then none
      else if !isRoot && o.schemaUri.isSome then none
      else if hasUnknownEvalKeyword o.unknown then none
      else
        let refIdOpt : Option (Option Nat) :=
          match o.ref with
          | none => some none
          | some r => (refIdx r).map some
        match refIdOpt with
        | none => none
        | some refId? =>
          let allowInPlacePure := allowPure && o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone
          match
            optMapOptH o.allOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_allOf_lt h hm; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.anyOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_anyOf_lt h hm; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.oneOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_oneOf_lt h hm; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.«not» (fun sub h => have := obj_size_not_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.«if» (fun sub h => have := obj_size_if_lt h; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.«then» (fun sub h => have := obj_size_then_lt h; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.«else» (fun sub h => have := obj_size_else_lt h; compileTableNode vocabs refIdx false allowInPlacePure sub),
            optMapOptH o.dependentSchemas (fun ps h => assocMapOptH ps fun p hm => have := obj_size_dep_lt h hm; compileTableNode vocabs refIdx false allowInPlacePure p.2),
            optMapOptH o.prefixItems (fun ss h => listMapOptH ss fun sub hm => have := obj_size_prefix_lt h hm; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.items (fun sub h => have := obj_size_items_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.contains (fun sub h => have := obj_size_contains_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.properties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_props_lt h hm; compileTableNode vocabs refIdx false true p.2),
            optMapOptH o.patternProperties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_patProps_lt h hm; compileTableNode vocabs refIdx false true p.2),
            optMapOptH o.additionalProperties (fun sub h => have := obj_size_addProps_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.propertyNames (fun sub h => have := obj_size_propNames_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.unevaluatedItems (fun sub h => have := obj_size_unevalItems_lt h; compileTableNode vocabs refIdx false true sub),
            optMapOptH o.unevaluatedProperties (fun sub h => have := obj_size_unevalProps_lt h; compileTableNode vocabs refIdx false true sub)
          with
          | some allOf', some anyOf', some oneOf', some not', some if', some then', some else',
            some dep', some pre', some items', some cont', some props', some patProps', some addProps',
            some pn', some ui', some up' =>
            let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
            let patCompiled := (patProps'.getD []).map fun p => (compileRegex p.1, p.2)
            let addCompiled := addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)
            let ifThenElse' := if'.map fun iS => (iS, then', else')
            let itemsCompiled := items'.map fun itS => (startIdx, itS)
            let contCompiled := cont'.map fun cS =>
              (cS,
                if vocabs.validation then o.minContains.getD 1 else 1,
                if vocabs.validation then o.maxContains else none)
            some (.obj {
              checkValidation := vocabs.validation
              checkApplicator := vocabs.applicator
              checkUnevaluated := vocabs.unevaluated
              hasTypeCheck := o.«type».isSome
              typeMask := match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts
              enum? := o.«enum».map compileEnum
              const? := o.«const»
              multipleOf? := o.multipleOf
              maximum? := o.maximum
              exclusiveMaximum? := o.exclusiveMaximum
              minimum? := o.minimum
              exclusiveMinimum? := o.exclusiveMinimum
              minLength? := o.minLength
              maxLength? := o.maxLength
              pattern? := o.pattern.map compileRegex
              maxItems? := o.maxItems
              minItems? := o.minItems
              uniqueItems := o.uniqueItems == some true
              maxProperties? := o.maxProperties
              minProperties? := o.minProperties
              required? := o.required
              dependentRequired? := o.dependentRequired
              ref? := refId?
              allOf? := allOf'
              anyOf? := anyOf'
              oneOf? := oneOf'
              not? := not'
              ifThenElse? := ifThenElse'
              prefixItems? := pre'
              items? := itemsCompiled
              contains? := contCompiled
              dependentSchemas? := dep'
              properties? := props'
              patternProperties := patCompiled
              additionalProperties? := addCompiled
              propertyNames? := pn'
              unevaluatedItems? := ui'
              unevaluatedProperties? := up'
              needsFieldLookup :=
                o.required.isSome || o.dependentRequired.isSome ||
                o.dependentSchemas.isSome || o.properties.isSome
              hasObjFieldScan := !patCompiled.isEmpty || addCompiled.isSome || pn'.isSome
              hasUneval := ui'.isSome || up'.isSome
            })
          | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none
termination_by s.size

/-- Compile all entries in a schema list into `TableNode`s. -/
def compileSchemaList (vocabs : Vocabularies) (refIdx : String → Option Nat)
    (allowPure : Bool) : List Schema → Option (List TableNode)
  | [] => some []
  | s :: rest => do
    let tn ← compileTableNode vocabs refIdx false allowPure s
    let rest' ← compileSchemaList vocabs refIdx allowPure rest
    some (tn :: rest')

/-- Compile a root schema into a verified `CompiledProgram` (supporting recursive/DAG local
`$ref`s and local `unevaluatedProperties` / `unevaluatedItems`). -/
def compileProgram (vocabs : Vocabularies) (root : Schema) : Option CompiledProgram :=
  if !vocabs.core then none
  else
    let schemas := rootSchemaTable root
    let hasUneval := schemas.any schemaHasUneval
    let allowEntryPure := !hasUneval
    let refIdx := localRefIdx root
    match root with
    | .bool b =>
      let nodes := #[TableNode.pure (.bool b)]
      let ranks := #[0]
      some { nodes, ranks, maxRank := 0, hasUneval := false }
    | .obj o =>
      match compileTableNode vocabs refIdx true allowEntryPure (.obj o),
            compileSchemaList vocabs refIdx allowEntryPure (o.defs.map Prod.snd) with
      | some rootNode, some defNodes =>
        let nodes := (#[rootNode] ++ defNodes.toArray)
        match computeRanks nodes with
        | none => none
        | some (ranks, maxRank) =>
          some { nodes, ranks, maxRank, hasUneval }
      | _, _ => none

/-! ### 7. Formal Soundness & Completeness of `CompiledProgram` -/

/-! #### 7.1 Direct Annotations, Decimal & Singleton Annotation Helpers -/

private theorem evaluates_of_not_eval_kw (a : Annotation) (loc : JsonPointer)
    (h1 : a.keyword ≠ "properties") (h2 : a.keyword ≠ "patternProperties")
    (h3 : a.keyword ≠ "additionalProperties") (h4 : a.keyword ≠ "unevaluatedProperties")
    (h5 : a.keyword ≠ "prefixItems") (h6 : a.keyword ≠ "items")
    (h7 : a.keyword ≠ "contains") (h8 : a.keyword ≠ "unevaluatedItems") :
    (∀ p, a.evaluatesPropAt loc p = false) ∧ (∀ i, a.evaluatesItemAt loc i = false) := by
  constructor
  · intro p
    unfold Annotation.evaluatesPropAt
    split
    · rfl
    · simp [h1, h2, h3, h4]
  · intro i
    unfold Annotation.evaluatesItemAt
    split
    · rfl
    · simp [h5, h6, h7, h8]

private theorem collectDirectAnnotations_irrel (ctx : EvalCtx) (o : SchemaObj) (v : Value)
    (hunk : hasUnknownEvalKeyword o.unknown = false) (loc : JsonPointer) :
    (∀ p, Annotation.isPropEvaluatedAt (collectDirectAnnotations ctx o v) loc p = false) ∧
    (∀ i, Annotation.isItemEvaluatedAt (collectDirectAnnotations ctx o v) loc i = false) := by
  have hmk : ∀ (kw : String) (val : Value),
      kw ≠ "properties" → kw ≠ "patternProperties" → kw ≠ "additionalProperties" →
      kw ≠ "unevaluatedProperties" → kw ≠ "prefixItems" → kw ≠ "items" →
      kw ≠ "contains" → kw ≠ "unevaluatedItems" →
      (∀ p, (Annotation.mk ctx.instanceLocation ctx.schemaLocation kw val).evaluatesPropAt loc p = false) ∧
      (∀ i, (Annotation.mk ctx.instanceLocation ctx.schemaLocation kw val).evaluatesItemAt loc i = false) :=
    fun kw val h1 h2 h3 h4 h5 h6 h7 h8 =>
      evaluates_of_not_eval_kw ⟨ctx.instanceLocation, ctx.schemaLocation, kw, val⟩ loc h1 h2 h3 h4 h5 h6 h7 h8
  have hall : ∀ a ∈ collectDirectAnnotations ctx o v,
      (∀ p, a.evaluatesPropAt loc p = false) ∧ (∀ i, a.evaluatesItemAt loc i = false) := by
    intro a ha
    unfold collectDirectAnnotations at ha
    dsimp only at ha
    simp only [List.mem_append] at ha
    rcases ha with ((hm | hf) | hc) | hu
    · split at hm
      · cases hm
      · simp only [List.mem_append] at hm
        rcases hm with ((((((h | h) | h) | h) | h) | h) | h)
        · cases ht : o.title <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.description <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.default <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.deprecated <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.readOnly <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.writeOnly <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · cases ht : o.examples <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · split at hf
      · cases hf
      · cases ht : o.format <;> simp [ht] at hf; subst hf
        exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · split at hc
      · cases hc
      · cases v with
        | str _ =>
          simp only [List.mem_append] at hc
          rcases hc with (h | h) | h
          · cases ht : o.contentEncoding <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · cases ht : o.contentMediaType <;> simp [ht] at h; subst h; exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · cases ht1 : o.contentMediaType <;> cases ht2 : o.contentSchema <;> simp [ht1, ht2] at h; subst h
            exact hmk _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        | null | bool _ | num _ | arr _ | obj _ => cases hc
    · rcases List.mem_map.mp hu with ⟨⟨k, val⟩, hmem, rfl⟩
      unfold hasUnknownEvalKeyword at hunk
      rw [List.any_eq_false] at hunk
      have hk := hunk (k, val) hmem
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hk
      exact hmk k val
        hk.1.1.1.1.1.1.1 hk.1.1.1.1.1.1.2 hk.1.1.1.1.1.2 hk.1.1.1.1.2
        hk.1.1.1.2 hk.1.1.2 hk.1.2 hk.2
  constructor
  · intro p
    simp only [Annotation.isPropEvaluatedAt, List.any_eq_false]
    intro a ha; simp [(hall a ha).1 p]
  · intro i
    simp only [Annotation.isItemEvaluatedAt, List.any_eq_false]
    intro a ha; simp [(hall a ha).2 i]

private theorem decimal_ofNat_beqFast (m n : Nat) :
    (Decimal.ofNat m).beqFast (Decimal.ofNat n) = (m == n) := by
  have h := Decimal.beqFast_iff_eqv (Decimal.ofNat m) (Decimal.ofNat n)
  cases hb : (Decimal.ofNat m).beqFast (Decimal.ofNat n) <;> cases he : (m == n)
  · rfl
  · exfalso
    have hmn : m = n := beq_iff_eq.mp he
    subst hmn
    have : (Decimal.ofNat m).eqv (Decimal.ofNat m) := Decimal.eqv_refl _
    have ht := h.mpr this
    rw [hb] at ht; cases ht
  · exfalso
    have heqv := h.mp hb
    simp [Decimal.ofNat, Decimal.eqv, Decimal.pow10] at heqv
    have hmn : m = n := Int.ofNat.inj heqv
    have : (m == n) = true := beq_iff_eq.mpr hmn
    rw [he] at this; cases this
  · rfl

private theorem jsonPointer_bne_self (loc : JsonPointer) : (loc != loc) = false := by
  cases loc with
  | mk ts =>
    change (!(ts == ts)) = false
    simp

private theorem isItemEvaluatedAt_prefixNum (loc : JsonPointer) (sloc : String) (m i : Nat) :
    Annotation.isItemEvaluatedAt [⟨loc, sloc, "prefixItems", .num (Decimal.ofNat m)⟩] loc i =
      decide (i ≤ m) := by
  simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt,
    Decimal.ofNat, Decimal.isIntegerB, Decimal.isIntegerFields, Decimal.pow10]

private theorem isItemEvaluatedAt_prefixBool (loc : JsonPointer) (sloc : String) (i : Nat) :
    Annotation.isItemEvaluatedAt [⟨loc, sloc, "prefixItems", .bool true⟩] loc i = true := by
  simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt]

private theorem isItemEvaluatedAt_itemsBool (loc : JsonPointer) (sloc : String) (i : Nat) :
    Annotation.isItemEvaluatedAt [⟨loc, sloc, "items", .bool true⟩] loc i = true := by
  simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt]

private theorem isItemEvaluatedAt_unevalItemsBool (loc : JsonPointer) (sloc : String) (i : Nat) :
    Annotation.isItemEvaluatedAt [⟨loc, sloc, "unevaluatedItems", .bool true⟩] loc i = true := by
  simp [Annotation.isItemEvaluatedAt, Annotation.evaluatesItemAt]

private theorem isItemEvaluatedAt_containsArr (loc : JsonPointer) (sloc : String)
    (idxs : List Nat) (i : Nat) :
    Annotation.isItemEvaluatedAt
      [⟨loc, sloc, "contains", .arr (idxs.map fun j => .num (Decimal.ofNat j))⟩] loc i =
      idxs.any (· == i) := by
  simp only [Annotation.isItemEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
    Annotation.evaluatesItemAt, jsonPointer_bne_self, Bool.false_eq_true, ↓reduceIte]
  induction idxs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.any_cons, decimal_ofNat_beqFast, ih]

private theorem isPropEvaluatedAt_kwArr (loc : JsonPointer) (sloc kw : String)
    (hkw : kw = "properties" ∨ kw = "patternProperties" ∨ kw = "additionalProperties" ∨ kw = "unevaluatedProperties")
    (ks : List String) (p : String) :
    Annotation.isPropEvaluatedAt [⟨loc, sloc, kw, .arr (ks.map .str)⟩] loc p =
      ks.any (· == p) := by
  simp only [Annotation.isPropEvaluatedAt, List.any_cons, List.any_nil, Bool.or_false,
    Annotation.evaluatesPropAt, jsonPointer_bne_self, Bool.false_eq_true, ↓reduceIte]
  have hmap : (ks.map Value.str).any (fun v => match v with | .str s => s == p | _ => false) =
      ks.any (· == p) := by
    induction ks with
    | nil => rfl
    | cons k rest ih => simp [ih]
  rcases hkw with rfl | rfl | rfl | rfl <;> exact hmap

private theorem isPropEvaluatedAt_of_child_eval {reg : Registry} {k : Nat}
    {ctx : EvalCtx} {s : Schema} {v : Value} {out : EvalOutcome}
    {loc : JsonPointer} {key : String}
    (hloc : ctx.instanceLocation = loc.push key)
    (hev : evalFuel reg k ctx s v = .ok out) (p : String) :
    Annotation.isPropEvaluatedAt out.annotations loc p = false := by
  apply isPropEvaluatedAt_of_strict_prefix (k := key)
  intro a ha
  have hp := evalFuel_annots_prefix reg k ctx s v out hev a ha
  rwa [hloc] at hp

private theorem isItemEvaluatedAt_of_child_eval {reg : Registry} {k : Nat}
    {ctx : EvalCtx} {s : Schema} {v : Value} {out : EvalOutcome}
    {loc : JsonPointer} {idx : Nat}
    (hloc : ctx.instanceLocation = loc.pushIndex idx)
    (hev : evalFuel reg k ctx s v = .ok out) (i : Nat) :
    Annotation.isItemEvaluatedAt out.annotations loc i = false := by
  apply isItemEvaluatedAt_of_strict_prefix (idx := idx)
  intro a ha
  have hp := evalFuel_annots_prefix reg k ctx s v out hev a ha
  rwa [hloc] at hp

/-! #### 7.2 Context, Compilation, Rank & Fuel-Collection Helpers -/

private theorem enterSubschema_instanceLocation (reg : Registry) (ctx : EvalCtx)
    (kws : List String) (sub : Schema) :
    (EvalCtx.enterSubschema reg ctx kws sub).instanceLocation = ctx.instanceLocation := by
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => rfl
  | obj so =>
    dsimp only
    split
    · split <;> rfl
    · rfl

private theorem enterSubschema_of_noId (reg : Registry) (ctx : EvalCtx)
    (kws : List String) (sub : Schema)
    (hnoid : (match sub with | .obj so => so.id.isNone | .bool _ => true) = true) :
    (EvalCtx.enterSubschema reg ctx kws sub).spec = ctx.spec ∧
    (EvalCtx.enterSubschema reg ctx kws sub).dynamicScope = ctx.dynamicScope := by
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => exact ⟨rfl, rfl⟩
  | obj so =>
    dsimp only at hnoid ⊢
    cases hid : so.id with
    | none => exact ⟨rfl, rfl⟩
    | some _ => simp [hid] at hnoid

private theorem enterSubschema_spec_of_noVocabSwitch (reg : Registry) (ctx : EvalCtx)
    (kws : List String) (sub : Schema) (hnvs : noVocabSwitch sub = true) :
    (EvalCtx.enterSubschema reg ctx kws sub).spec = ctx.spec := by
  unfold EvalCtx.enterSubschema
  cases sub with
  | bool _ => rfl
  | obj so =>
    rw [noVocabSwitch_obj_unfold] at hnvs
    dsimp only
    cases hid : so.id with
    | none => simp
    | some idStr =>
      simp only [hid, Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hnvs
      have hsu : so.schemaUri = none := by
        cases hs : so.schemaUri with
        | none => rfl
        | some _ => simp [hs] at hnvs
      dsimp only
      split
      · simp [hsu, Registry.resolveSpecification]
      · rfl

private theorem optMapOptH_some' {α β : Type} {x : Option α} {y : Option β}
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

private theorem listMapOptH_pairwise {α β : Type} {xs : List α} {ys : List β}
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

private theorem assocMapOptH_pairwise {α β : Type} {ps : List (String × α)} {qs : List (String × β)}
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

private theorem evalFuel_mono_ok {reg : Registry} {n m : Nat} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome} (h : evalFuel reg n ctx s v = .ok out) (hle : n ≤ m) :
    evalFuel reg m ctx s v = .ok out := by
  have hm := evalFuel_mono reg hle ctx s v
  rw [h] at hm; exact hm

private theorem pairwiseRel_length {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairwiseRel P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem pairwiseRel_mono {α β : Type} {P Q : α → β → Prop}
    (h : ∀ a b, P a b → Q a b) {xs : List α} {ys : List β}
    (hp : PairwiseRel P xs ys) : PairwiseRel Q xs ys := by
  induction hp with
  | nil => exact PairwiseRel.nil
  | cons hh _ ih => exact PairwiseRel.cons (h _ _ hh) ih

private inductive PairwiseRelIdx {α β : Type} (P : Nat → α → β → Prop) : Nat → List α → List β → Prop where
  | nil {idx} : PairwiseRelIdx P idx [] []
  | cons {idx a b xs ys} : P idx a b → PairwiseRelIdx P (idx + 1) xs ys → PairwiseRelIdx P idx (a :: xs) (b :: ys)

private theorem pairwiseRelIdx_mono {α β : Type} {P Q : Nat → α → β → Prop}
    (h : ∀ i a b, P i a b → Q i a b) {idx : Nat} {xs : List α} {ys : List β}
    (hp : PairwiseRelIdx P idx xs ys) : PairwiseRelIdx Q idx xs ys := by
  induction hp with
  | nil => exact PairwiseRelIdx.nil
  | cons hh _ ih => exact PairwiseRelIdx.cons (h _ _ _ hh) ih

private theorem listMapOptH_pairwiseIdx_fuel {reg : Registry} {xs : List Schema} {ys : List TableNode}
    {f : ∀ x ∈ xs, Option TableNode}
    {fctx : Nat → Schema → EvalCtx} {fv : Nat → Value}
    {P : Nat → Schema → TableNode → EvalOutcome → Prop}
    (h : listMapOptH xs f = some ys) (base : Nat)
    (hElem : ∀ (idx : Nat) (x : Schema) (hx : x ∈ xs) (y : TableNode),
      f x hx = some y → y ∈ ys →
      ∃ out, EvaluatesTo reg (fctx idx x) x (fv idx) out ∧ P idx x y out) :
    ∃ k, PairwiseRelIdx (fun idx x y =>
      ∃ out, evalFuel reg k (fctx idx x) x (fv idx) = .ok out ∧ P idx x y out) base xs ys := by
  induction xs generalizing ys base with
  | nil =>
    simp only [listMapOptH, Option.some.injEq] at h
    subst h
    exact ⟨0, PairwiseRelIdx.nil⟩
  | cons x rest ih =>
    unfold listMapOptH at h
    cases hfx : f x List.mem_cons_self with
    | none => rw [hfx] at h; cases h
    | some b =>
      rw [hfx] at h
      cases hrest : listMapOptH rest (fun z hz => f z (List.mem_cons_of_mem _ hz)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h
        injection h with hys
        subst hys
        rcases hElem base x List.mem_cons_self b hfx List.mem_cons_self with ⟨out1, ⟨k1, hk1⟩, hp1⟩
        rcases ih hrest (base + 1) (fun idx z hz w hw hwMem =>
            hElem idx z (List.mem_cons_of_mem _ hz) w hw (List.mem_cons_of_mem _ hwMem)) with ⟨k2, hpw2⟩
        refine ⟨max k1 k2, PairwiseRelIdx.cons
          ⟨out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩
          (pairwiseRelIdx_mono (fun i a b ⟨o, ho, hp⟩ =>
            ⟨o, evalFuel_mono_ok ho (Nat.le_max_right k1 k2), hp⟩) hpw2)⟩

private theorem listMapOptH_pairwiseIdx_opt_fuel {reg : Registry} {xs : List Schema} {ys : List TableNode}
    {f : ∀ x ∈ xs, Option TableNode} {fullXs : List Value}
    {fctx : Nat → Schema → EvalCtx} {P : Nat → Schema → TableNode → Value → EvalOutcome → Prop}
    (h : listMapOptH xs f = some ys) (base : Nat)
    (hElem : ∀ (idx : Nat) (x : Schema) (hx : x ∈ xs) (y : TableNode),
      f x hx = some y → y ∈ ys → ∀ item, fullXs[idx]? = some item →
      ∃ out, EvaluatesTo reg (fctx idx x) x item out ∧ P idx x y item out) :
    ∃ k, PairwiseRelIdx (fun idx x y =>
      ∀ item, fullXs[idx]? = some item →
      ∃ out, evalFuel reg k (fctx idx x) x item = .ok out ∧ P idx x y item out) base xs ys := by
  induction xs generalizing ys base with
  | nil =>
    simp only [listMapOptH, Option.some.injEq] at h
    subst h
    exact ⟨0, PairwiseRelIdx.nil⟩
  | cons x rest ih =>
    unfold listMapOptH at h
    cases hfx : f x List.mem_cons_self with
    | none => rw [hfx] at h; cases h
    | some b =>
      rw [hfx] at h
      cases hrest : listMapOptH rest (fun z hz => f z (List.mem_cons_of_mem _ hz)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h
        injection h with hys
        subst hys
        rcases ih hrest (base + 1) (fun idx z hz w hw hwMem item hitem =>
            hElem idx z (List.mem_cons_of_mem _ hz) w hw (List.mem_cons_of_mem _ hwMem) item hitem) with ⟨k2, hpw2⟩
        cases hget : fullXs[base]? with
        | none =>
          refine ⟨k2, PairwiseRelIdx.cons (fun item hi => by rw [hget] at hi; cases hi) hpw2⟩
        | some item0 =>
          rcases hElem base x List.mem_cons_self b hfx List.mem_cons_self item0 hget with ⟨out1, ⟨k1, hk1⟩, hp1⟩
          refine ⟨max k1 k2, PairwiseRelIdx.cons
            (fun item hi => by
              rw [hget] at hi; injection hi with heq; subst heq
              exact ⟨out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩)
            (pairwiseRelIdx_mono (fun i a b hfn item hi => by
              rcases hfn item hi with ⟨o, ho, hp⟩
              exact ⟨o, evalFuel_mono_ok ho (Nat.le_max_right k1 k2), hp⟩) hpw2)⟩

private theorem assocMapOptH_pairwise_fuel {reg : Registry}
    {ps : List (String × Schema)} {qs : List (String × TableNode)}
    {f : ∀ p ∈ ps, Option TableNode}
    {fctx : String × Schema → EvalCtx} {fv : String × Schema → Value}
    {P : String × Schema → String × TableNode → EvalOutcome → Prop}
    (h : assocMapOptH ps f = some qs)
    (hElem : ∀ (p : String × Schema) (hp : p ∈ ps) (b : TableNode),
      f p hp = some b → (p.1, b) ∈ qs →
      ∃ out, EvaluatesTo reg (fctx p) p.2 (fv p) out ∧ P p (p.1, b) out) :
    ∃ k, PairwiseRel (fun p q =>
      p.1 = q.1 ∧ ∃ out, evalFuel reg k (fctx p) p.2 (fv p) = .ok out ∧ P p q out) ps qs := by
  induction ps generalizing qs with
  | nil =>
    simp only [assocMapOptH, Option.some.injEq] at h
    subst h; exact ⟨0, PairwiseRel.nil⟩
  | cons p rest ih =>
    unfold assocMapOptH at h
    cases hfp : f p List.mem_cons_self with
    | none => rw [hfp] at h; cases h
    | some b =>
      rw [hfp] at h
      cases hrest : assocMapOptH rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h; injection h with hqs; subst hqs
        rcases hElem p List.mem_cons_self b hfp List.mem_cons_self with ⟨out1, ⟨k1, hk1⟩, hp1⟩
        rcases ih hrest (fun q hq w hw hwMem =>
            hElem q (List.mem_cons_of_mem _ hq) w hw (List.mem_cons_of_mem _ hwMem)) with ⟨k2, hpw2⟩
        refine ⟨max k1 k2, PairwiseRel.cons
          ⟨rfl, out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩
          (pairwiseRel_mono (fun a b' ⟨heq, o, ho, hp⟩ =>
            ⟨heq, o, evalFuel_mono_ok ho (Nat.le_max_right k1 k2), hp⟩) hpw2)⟩

private theorem assocMapOptH_pairwise_opt_fuel {reg : Registry}
    {ps : List (String × Schema)} {qs : List (String × TableNode)}
    {f : ∀ p ∈ ps, Option TableNode} {fs : List (String × Value)}
    {fctx : String × Schema → EvalCtx}
    {P : String × Schema → String × TableNode → Value → EvalOutcome → Prop}
    (h : assocMapOptH ps f = some qs)
    (hElem : ∀ (p : String × Schema) (hp : p ∈ ps) (b : TableNode),
      f p hp = some b → (p.1, b) ∈ qs → ∀ val, Value.lookupField fs p.1 = some val →
      ∃ out, EvaluatesTo reg (fctx p) p.2 val out ∧ P p (p.1, b) val out) :
    ∃ k, PairwiseRel (fun p q =>
      p.1 = q.1 ∧ ∀ val, Value.lookupField fs p.1 = some val →
      ∃ out, evalFuel reg k (fctx p) p.2 val = .ok out ∧ P p q val out) ps qs := by
  induction ps generalizing qs with
  | nil =>
    simp only [assocMapOptH, Option.some.injEq] at h
    subst h; exact ⟨0, PairwiseRel.nil⟩
  | cons p rest ih =>
    unfold assocMapOptH at h
    cases hfp : f p List.mem_cons_self with
    | none => rw [hfp] at h; cases h
    | some b =>
      rw [hfp] at h
      cases hrest : assocMapOptH rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h; injection h with hqs; subst hqs
        rcases ih hrest (fun q hq w hw hwMem val hval =>
            hElem q (List.mem_cons_of_mem _ hq) w hw (List.mem_cons_of_mem _ hwMem) val hval) with ⟨k2, hpw2⟩
        cases hlk : Value.lookupField fs p.1 with
        | none =>
          exact ⟨k2, PairwiseRel.cons ⟨rfl, fun val hv => by rw [hlk] at hv; cases hv⟩ hpw2⟩
        | some val0 =>
          rcases hElem p List.mem_cons_self b hfp List.mem_cons_self val0 hlk with ⟨out1, ⟨k1, hk1⟩, hp1⟩
          refine ⟨max k1 k2, PairwiseRel.cons
            ⟨rfl, fun val hv => by
              rw [hlk] at hv; injection hv with heq; subst heq
              exact ⟨out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩⟩
            (pairwiseRel_mono (fun a b' ⟨heq, hfn⟩ =>
              ⟨heq, fun val hv => by
                rcases hfn val hv with ⟨o, ho, hp⟩
                exact ⟨o, evalFuel_mono_ok ho (Nat.le_max_right k1 k2), hp⟩⟩) hpw2)⟩

private theorem assocMapOptH_pairwise_2d_fuel {reg : Registry}
    {ps : List (String × Schema)} {qs : List (String × TableNode)}
    {f : ∀ p ∈ ps, Option TableNode} {fs : List (String × Value)}
    {fctx : String × Schema → String × Value → EvalCtx}
    {P : String × Schema → String × TableNode → String × Value → EvalOutcome → Prop}
    (h : assocMapOptH ps f = some qs)
    (hElem : ∀ (p : String × Schema) (hp : p ∈ ps) (b : TableNode),
      f p hp = some b → (p.1, b) ∈ qs → ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
      ∃ out, EvaluatesTo reg (fctx p kv) p.2 kv.2 out ∧ P p (p.1, b) kv out) :
    ∃ k, PairwiseRel (fun p q =>
      p.1 = q.1 ∧ ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
      ∃ out, evalFuel reg k (fctx p kv) p.2 kv.2 = .ok out ∧ P p q kv out) ps qs := by
  induction ps generalizing qs with
  | nil =>
    simp only [assocMapOptH, Option.some.injEq] at h
    subst h; exact ⟨0, PairwiseRel.nil⟩
  | cons p rest ih =>
    unfold assocMapOptH at h
    cases hfp : f p List.mem_cons_self with
    | none => rw [hfp] at h; cases h
    | some b =>
      rw [hfp] at h
      cases hrest : assocMapOptH rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h; injection h with hqs; subst hqs
        have hInner : ∃ k1, ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
            ∃ out, evalFuel reg k1 (fctx p kv) p.2 kv.2 = .ok out ∧ P p (p.1, b) kv out := by
          have hfs : ∀ (ys : List (String × Value)),
              (∀ kv ∈ ys, Regex.test p.1 kv.1 = true →
                ∃ out, EvaluatesTo reg (fctx p kv) p.2 kv.2 out ∧ P p (p.1, b) kv out) →
              ∃ k1, ∀ kv ∈ ys, Regex.test p.1 kv.1 = true →
                ∃ out, evalFuel reg k1 (fctx p kv) p.2 kv.2 = .ok out ∧ P p (p.1, b) kv out := by
            intro ys
            induction ys with
            | nil => intro _; exact ⟨0, fun _ hm => by cases hm⟩
            | cons kv rs ihy =>
              intro hy
              rcases ihy (fun kv' hkv' => hy kv' (List.mem_cons_of_mem _ hkv')) with ⟨kr, hkr⟩
              cases hre : Regex.test p.1 kv.1 with
              | false =>
                refine ⟨kr, fun kv' hkv' hre' => ?_⟩
                rcases List.mem_cons.mp hkv' with rfl | hm
                · rw [hre] at hre'; cases hre'
                · exact hkr kv' hm hre'
              | true =>
                rcases hy kv List.mem_cons_self hre with ⟨o1, ⟨k1, hk1⟩, hp1⟩
                refine ⟨max k1 kr, fun kv' hkv' hre' => ?_⟩
                rcases List.mem_cons.mp hkv' with rfl | hm
                · exact ⟨o1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 kr), hp1⟩
                · rcases hkr kv' hm hre' with ⟨o2, ho2, hp2⟩
                  exact ⟨o2, evalFuel_mono_ok ho2 (Nat.le_max_right k1 kr), hp2⟩
          exact hfs fs (hElem p List.mem_cons_self b hfp List.mem_cons_self)
        rcases hInner with ⟨k1, hk1⟩
        rcases ih hrest (fun q hq w hw hwMem =>
            hElem q (List.mem_cons_of_mem _ hq) w hw (List.mem_cons_of_mem _ hwMem)) with ⟨k2, hpw2⟩
        refine ⟨max k1 k2, PairwiseRel.cons
          ⟨rfl, fun kv hkv hre => by
            rcases hk1 kv hkv hre with ⟨o1, ho1, hp1⟩
            exact ⟨o1, evalFuel_mono_ok ho1 (Nat.le_max_left k1 k2), hp1⟩⟩
          (pairwiseRel_mono (fun a b' ⟨heq, hfn⟩ =>
            ⟨heq, fun kv hkv hre => by
              rcases hfn kv hkv hre with ⟨o, ho, hp⟩
              exact ⟨o, evalFuel_mono_ok ho (Nat.le_max_right k1 k2), hp⟩⟩) hpw2)⟩

private theorem checkListRank_mem {nNodes maxRank bound : Nat} {ranks : Array Nat}
    {ss : List TableNode} (h : checkListRank nNodes ranks maxRank bound ss = true) :
    ∀ s ∈ ss, checkNodeRank nNodes ranks maxRank bound s = true := by
  induction ss with
  | nil => intro _ hm; cases hm
  | cons s rest ih =>
    simp only [checkListRank, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem checkAssocRank_mem {nNodes maxRank bound : Nat} {ranks : Array Nat}
    {ps : List (String × TableNode)} (h : checkAssocRank nNodes ranks maxRank bound ps = true) :
    ∀ p ∈ ps, checkNodeRank nNodes ranks maxRank bound p.2 = true := by
  induction ps with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    simp only [checkAssocRank, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem checkPatRank_mem {nNodes maxRank bound : Nat} {ranks : Array Nat}
    {ps : List (Option Regex.Compiled × TableNode)}
    (h : checkPatRank nNodes ranks maxRank bound ps = true) :
    ∀ p ∈ ps, checkNodeRank nNodes ranks maxRank bound p.2 = true := by
  induction ps with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
    rcases p with ⟨r, s⟩
    simp only [checkPatRank, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem listHasUneval_mem {ss : List Schema} {s : Schema}
    (hmem : s ∈ ss) (hu : schemaHasUneval s = true) : listHasUneval ss = true := by
  induction ss with
  | nil => cases hmem
  | cons x rest ih =>
    unfold listHasUneval
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp [hu]
    · simp [ih hm]

private theorem assocHasUneval_mem {ps : List (String × Schema)} {p : String × Schema}
    (hmem : p ∈ ps) (hu : schemaHasUneval p.2 = true) : assocHasUneval ps = true := by
  induction ps with
  | nil => cases hmem
  | cons x rest ih =>
    rcases x with ⟨k, s⟩
    unfold assocHasUneval
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp [hu]
    · simp [ih hm]

private theorem evaluatesTo_exists_fuel {α : Type} {reg : Registry}
    {fctx : α → EvalCtx} {fs : α → Schema} {fv : α → Value} {P : α → EvalOutcome → Prop}
    (xs : List α)
    (h : ∀ x ∈ xs, ∃ out, EvaluatesTo reg (fctx x) (fs x) (fv x) out ∧ P x out) :
    ∃ k, ∀ x ∈ xs, ∃ out, evalFuel reg k (fctx x) (fs x) (fv x) = .ok out ∧ P x out := by
  induction xs with
  | nil => exact ⟨0, fun _ hm => by cases hm⟩
  | cons x rest ih =>
    rcases h x List.mem_cons_self with ⟨out1, ⟨k1, hk1⟩, hp1⟩
    rcases ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) with ⟨k2, hk2⟩
    refine ⟨max k1 k2, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩
    · rcases hk2 y hm with ⟨out2, ho2, hp2⟩
      exact ⟨out2, evalFuel_mono_ok ho2 (Nat.le_max_right k1 k2), hp2⟩

private theorem evaluatesTo_exists_fuel_idx {α : Type} {reg : Registry}
    {fctx : Nat → α → EvalCtx} {fs : Nat → α → Schema} {fv : Nat → α → Value}
    {P : Nat → α → EvalOutcome → Prop}
    (xs : List α) (base : Nat)
    (h : ∀ (j : Nat) (x : α), xs[j]? = some x →
      ∃ out, EvaluatesTo reg (fctx (base + j) x) (fs (base + j) x) (fv (base + j) x) out ∧
        P (base + j) x out) :
    ∃ k, ∀ (j : Nat) (x : α), xs[j]? = some x →
      ∃ out, evalFuel reg k (fctx (base + j) x) (fs (base + j) x) (fv (base + j) x) = .ok out ∧
        P (base + j) x out := by
  induction xs generalizing base with
  | nil => exact ⟨0, fun j _ hj => by simp at hj⟩
  | cons x rest ih =>
    rcases h 0 x rfl with ⟨out1, ⟨k1, hk1⟩, hp1⟩
    have hrest : ∀ (j : Nat) (y : α), rest[j]? = some y →
        ∃ out, EvaluatesTo reg (fctx ((base + 1) + j) y) (fs ((base + 1) + j) y) (fv ((base + 1) + j) y) out ∧
          P ((base + 1) + j) y out := by
      intro j y hj
      have h1 := h (j + 1) y hj
      have heq : base + (j + 1) = (base + 1) + j := by omega
      rwa [heq] at h1
    rcases ih (base + 1) hrest with ⟨k2, hk2⟩
    refine ⟨max k1 k2, fun j y hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨out1, evalFuel_mono_ok hk1 (Nat.le_max_left k1 k2), hp1⟩
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      rcases hk2 j' y hj with ⟨out2, ho2, hp2⟩
      have heq : (base + 1) + j' = base + (j' + 1) := by omega
      rw [heq] at ho2 hp2
      exact ⟨out2, evalFuel_mono_ok ho2 (Nat.le_max_right k1 k2), hp2⟩

private theorem evaluatesTo_exists_fuel_2d {α β : Type} {reg : Registry}
    {fctx : α → β → EvalCtx} {fs : α → β → Schema} {fv : α → β → Value}
    {P : α → β → EvalOutcome → Prop}
    (xs : List α) (ys : List β)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, ∃ out, EvaluatesTo reg (fctx x y) (fs x y) (fv x y) out ∧ P x y out) :
    ∃ k, ∀ x ∈ xs, ∀ y ∈ ys, ∃ out, evalFuel reg k (fctx x y) (fs x y) (fv x y) = .ok out ∧ P x y out := by
  induction xs with
  | nil => exact ⟨0, fun _ hm => by cases hm⟩
  | cons x rest ih =>
    rcases evaluatesTo_exists_fuel (fctx := fctx x) (fs := fs x) (fv := fv x) (P := P x) ys
      (fun y hy => h x List.mem_cons_self y hy) with ⟨k1, hk1⟩
    rcases ih (fun x' hx' y hy => h x' (List.mem_cons_of_mem _ hx') y hy) with ⟨k2, hk2⟩
    refine ⟨max k1 k2, fun x' hx' y hy => ?_⟩
    rcases List.mem_cons.mp hx' with rfl | hm
    · rcases hk1 y hy with ⟨out1, ho1, hp1⟩
      exact ⟨out1, evalFuel_mono_ok ho1 (Nat.le_max_left k1 k2), hp1⟩
    · rcases hk2 x' hm y hy with ⟨out2, ho2, hp2⟩
      exact ⟨out2, evalFuel_mono_ok ho2 (Nat.le_max_right k1 k2), hp2⟩

private theorem compileProgram_entries {vocabs : Vocabularies} {root : Schema} {prog : CompiledProgram}
    (hprog : compileProgram vocabs root = some prog) :
    vocabs.core = true ∧
    checkProgramRanks prog.nodes prog.ranks prog.maxRank = true ∧
    prog.nodes.size = (rootSchemaTable root).size ∧
    ∀ i < prog.nodes.size, ∃ s tn r,
      (rootSchemaTable root)[i]? = some s ∧
      prog.nodes[i]? = some tn ∧
      prog.ranks[i]? = some r ∧
      r ≤ prog.maxRank ∧
      checkNodeRank prog.nodes.size prog.ranks prog.maxRank r tn = true ∧
      compileTableNode vocabs (localRefIdx root) (i == 0) (!prog.hasUneval) s = some tn ∧
      (schemaHasUneval s = true → prog.hasUneval = true) := by
  unfold compileProgram at hprog
  cases hcore : vocabs.core with
  | false => simp [hcore] at hprog
  | true =>
    simp only [hcore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprog
    have hcompList : ∀ (ss : List Schema) (tns : List TableNode) (ap : Bool),
        compileSchemaList vocabs (localRefIdx root) ap ss = some tns →
        tns.length = ss.length ∧
        ∀ j < ss.length, ∃ s tn, ss[j]? = some s ∧ tns[j]? = some tn ∧
          compileTableNode vocabs (localRefIdx root) false ap s = some tn := by
      intro ss
      induction ss with
      | nil =>
        intro tns ap hl
        simp only [compileSchemaList, Option.some.injEq] at hl
        subst hl; exact ⟨rfl, fun j hj => by simp at hj⟩
      | cons s rest ih =>
        intro tns ap hl
        simp only [compileSchemaList, Option.bind_eq_bind] at hl
        cases h1 : compileTableNode vocabs (localRefIdx root) false ap s with
        | none => rw [h1] at hl; cases hl
        | some tn =>
          rw [h1] at hl; simp only [Option.bind_some] at hl
          cases h2 : compileSchemaList vocabs (localRefIdx root) ap rest with
          | none => rw [h2] at hl; cases hl
          | some rest' =>
            rw [h2] at hl; simp only [Option.bind_some, Option.some.injEq] at hl
            subst hl
            rcases ih rest' ap h2 with ⟨hlen, hget⟩
            refine ⟨by simp [hlen], fun j hj => ?_⟩
            cases j with
            | zero => exact ⟨s, tn, rfl, rfl, h1⟩
            | succ j' => exact hget j' (by simp at hj; omega)
    have hRanksSpec : ∀ (nodes : Array TableNode) (ranks : Array Nat) (maxR : Nat),
        computeRanks nodes = some (ranks, maxR) →
        checkProgramRanks nodes ranks maxR = true := by
      intro nodes ranks maxR hcr
      unfold computeRanks at hcr
      dsimp only at hcr
      split at hcr
      · cases hcr
      · split at hcr
        · cases hcr
        · split at hcr
          · injection hcr with hpair; cases hpair; assumption
          · cases hcr
    have hCheckProg : ∀ (nodes : Array TableNode) (ranks : Array Nat) (maxR : Nat),
        checkProgramRanks nodes ranks maxR = true →
        ∀ i < nodes.size, ∃ tn r,
          nodes[i]? = some tn ∧ ranks[i]? = some r ∧ r ≤ maxR ∧
          checkNodeRank nodes.size ranks maxR r tn = true := by
      intro nodes ranks maxR hcp i hi
      unfold checkProgramRanks at hcp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcp
      have hi' := hcp.2 i hi
      cases hn : nodes[i]? with
      | none => rw [hn] at hi'; cases hi'
      | some tn =>
        rw [hn] at hi'
        cases hr : ranks[i]? with
        | none => rw [hr] at hi'; cases hi'
        | some r =>
          rw [hr] at hi'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
          exact ⟨tn, r, rfl, rfl, hi'.1, hi'.2⟩
    cases root with
    | bool b =>
      dsimp only at hprog
      injection hprog with hp
      subst hp
      have hcnr : checkNodeRank 1 #[0] 0 0 (TableNode.pure (.bool b)) = true := by
        rw [checkNodeRank.eq_def]
      have hcp : checkProgramRanks #[TableNode.pure (.bool b)] #[0] 0 = true := by
        unfold checkProgramRanks
        change (decide (0 < 1) && decide (1 == 1) &&
          ((decide (0 ≤ 0) && checkNodeRank 1 #[0] 0 0 (TableNode.pure (.bool b))) && true)) = true
        rw [hcnr]; rfl
      refine ⟨rfl, hcp, by simp [rootSchemaTable], fun i hi => ?_⟩
      simp only [Array.size_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨.bool b, .pure (.bool b), 0, by simp [rootSchemaTable], rfl, rfl, Nat.le_refl _,
        hcnr, ?_, fun hu => by simp [schemaHasUneval] at hu⟩
      rw [compileTableNode.eq_def]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
        Schema.mayNeedAnnotations, noSubVocabSwitch, compilePure, maybeSimplifyForCompile]
      cases vocabs.validation <;> cases vocabs.applicator
      · rw [compileNode.eq_def]
        rfl
      · rw [compileNode.eq_def]
        rfl
      · rw [compileNode.eq_def]
        rfl
      · dsimp only [simplifyForCompile, simplify]
        rw [bottomUp.eq_def]; dsimp only [simplifyLocal]
        rw [bottomUp.eq_def]; dsimp only [simplifyForCompileLocal]
        rw [compileNode.eq_def]
        rfl
    | obj o =>
      dsimp only at hprog
      cases hcRoot : compileTableNode vocabs (localRefIdx (.obj o)) true
          (!(rootSchemaTable (.obj o)).any schemaHasUneval) (.obj o) with
      | none => rw [hcRoot] at hprog; cases hprog
      | some rootNode =>
        rw [hcRoot] at hprog
        cases hcDefs : compileSchemaList vocabs (localRefIdx (.obj o))
            (!(rootSchemaTable (.obj o)).any schemaHasUneval) (o.defs.map Prod.snd) with
        | none => rw [hcDefs] at hprog; cases hprog
        | some defNodes =>
          rw [hcDefs] at hprog
          dsimp only at hprog
          cases hcr : computeRanks (#[rootNode] ++ defNodes.toArray) with
          | none => rw [hcr] at hprog; cases hprog
          | some pair =>
            rcases pair with ⟨ranks, maxR⟩
            rw [hcr] at hprog
            injection hprog with hp
            subst hp
            have hcp := hRanksSpec _ _ _ hcr
            rcases hcompList _ _ _ hcDefs with ⟨hlen, hdefGet⟩
            have hsz : (#[rootNode] ++ defNodes.toArray).size = (rootSchemaTable (.obj o)).size := by
              simp [rootSchemaTable, hlen]
            refine ⟨rfl, hcp, hsz, fun i hi => ?_⟩
            rcases hCheckProg _ _ _ hcp i hi with ⟨tn, r, hni, hri, hrle, hcnr⟩
            have huAny : ∀ s, (rootSchemaTable (.obj o))[i]? = some s →
                schemaHasUneval s = true → (rootSchemaTable (.obj o)).any schemaHasUneval = true := by
              intro s hs hsu
              rw [Array.any_eq_true]
              have hi' : i < (rootSchemaTable (.obj o)).size := hsz ▸ hi
              refine ⟨i, hi', ?_⟩
              have hget : (rootSchemaTable (.obj o))[i]? = some (rootSchemaTable (.obj o))[i] :=
                Array.getElem?_eq_getElem hi'
              rw [hs] at hget; injection hget with heq; rw [← heq]; exact hsu
            cases i with
            | zero =>
              have htn0 : tn = rootNode := by
                simp only [Array.getElem?_append, Array.size_singleton, Nat.zero_lt_one, ↓reduceIte] at hni
                injection hni with h1; exact h1.symm
              subst htn0
              have hs0 : (rootSchemaTable (.obj o))[0]? = some (.obj o) := by
                simp [rootSchemaTable]
              exact ⟨.obj o, tn, r, hs0, hni, hri, hrle, hcnr, hcRoot, huAny _ hs0⟩
            | succ j =>
              have hj : j < (o.defs.map Prod.snd).length := by
                simp only [Array.size_append, List.size_toArray, List.length_singleton, hlen] at hi
                omega
              rcases hdefGet j hj with ⟨s, tn', hsj, htnj, hcs⟩
              have hni' : (#[rootNode] ++ defNodes.toArray)[j + 1]? = some tn' := by
                simp only [Array.getElem?_append, Array.size_singleton, Nat.add_sub_cancel]
                have hnot : ¬(j + 1 < 1) := by omega
                simp only [hnot, ↓reduceIte, List.getElem?_toArray]
                exact htnj
              rw [hni] at hni'; injection hni' with hteq; subst hteq
              have hsj' : (rootSchemaTable (.obj o))[j + 1]? = some s := by
                simp only [rootSchemaTable, Array.getElem?_append, Array.size_singleton, Nat.add_sub_cancel]
                have hnot : ¬(j + 1 < 1) := by omega
                simp only [hnot, ↓reduceIte, List.getElem?_toArray]
                exact hsj
              exact ⟨s, tn, r, hsj', hni, hri, hrle, hcnr, hcs, huAny _ hsj'⟩

/-! #### 7.3 Step-by-Step Fold Correspondence Lemmas -/

private theorem evalTableAnyOf_found_true (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (ss : List TableNode) (v : Value) (needTrack : Bool) (acc : LocalTrack) :
    (evalTableAnyOf nodes maxRank inPlaceFuel ss v needTrack true acc).1 = true := by
  induction ss generalizing acc with
  | nil => rw [evalTableAnyOf.eq_def]
  | cons s rest ih =>
    rw [evalTableAnyOf.eq_def]
    dsimp only
    cases (evalTableNode nodes maxRank inPlaceFuel s v needTrack).1 with
    | false => exact ih acc
    | true =>
      cases needTrack with
      | false => rfl
      | true => exact ih (acc.merge _)

private theorem foldStep_allOf_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat} {v : Value} {needTrack : Bool}
    {idx : Nat} {subs : List Schema} {tns : List TableNode}
    (hpw : PairwiseRelIdx (fun i s tn =>
      ∃ out,
        evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] s) s v = .ok out ∧
        out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 ∧
        (needTrack = true → out.valid = true →
          (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).2.agrees v out.annotations ctx.instanceLocation))
      idx subs tns) :
    ∀ (ok0 : Bool) (baseAn an0 : List Annotation) (er0 : List ValidationError) (tr0 : LocalTrack),
      ∃ ok1 an1 er1,
        foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)) idx (ok0, an0, er0) subs = .ok (ok1, an1, er1) ∧
        ok1 = (ok0 && (evalTableAllOf nodes maxRank inPlaceFuel tns v needTrack tr0).1) ∧
        (needTrack = true → tr0.agrees v (baseAn ++ an0) ctx.instanceLocation → ok1 = true →
          (evalTableAllOf nodes maxRank inPlaceFuel tns v needTrack tr0).2.agrees v (baseAn ++ an1) ctx.instanceLocation) := by
  induction hpw with
  | nil =>
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableAllOf.eq_def]
    exact ⟨ok0, an0, er0, rfl, by simp, fun _ hag _ => hag⟩
  | @cons idx s tn restS restT hhead _ ih =>
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableAllOf.eq_def]
    dsimp only
    rcases hhead with ⟨out, hout, hval, htr⟩
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind]
    cases hv : out.valid with
    | false =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = false := hval.symm
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      rcases ih false baseAn an0 (er0 ++ out.errors) tr0 with ⟨ok1, an1, er1, hfold, hok1, _⟩
      exact ⟨ok1, an1, er1, hfold, by simp [hok1], fun _ _ h1 => by rw [hok1] at h1; simp at h1⟩
    | true =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = true := hval.symm
      simp only [hev, ↓reduceIte, Bool.cond_true]
      let tr' := if needTrack then tr0.merge (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).2 else tr0
      rcases ih ok0 baseAn (an0 ++ out.annotations) er0 tr' with ⟨ok1, an1, er1, hfold, hok1, hag1⟩
      refine ⟨ok1, an1, er1, hfold, hok1, fun hnt hag h1 => hag1 hnt ?_ h1⟩
      have hnt' := hnt
      subst hnt'
      rw [← List.append_assoc]
      exact LocalTrack.agrees_merge hag (htr rfl hv)

private theorem foldStep_anyOf_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat} {v : Value} {needTrack : Bool}
    {idx : Nat} {subs : List Schema} {tns : List TableNode}
    (hpw : PairwiseRelIdx (fun i s tn =>
      ∃ out,
        evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] s) s v = .ok out ∧
        out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 ∧
        (needTrack = true → out.valid = true →
          (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).2.agrees v out.annotations ctx.instanceLocation))
      idx subs tns) :
    ∀ (ok0 : Bool) (baseAn an0 : List Annotation) (er0 : List ValidationError) (tr0 : LocalTrack),
      ∃ ok1 an1 er1,
        foldStepIdx (fun (ok, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
            if res.valid then (true, an ++ res.annotations, er)
            else (ok, an, er ++ res.errors)) idx (ok0, an0, er0) subs = .ok (ok1, an1, er1) ∧
        ok1 = (evalTableAnyOf nodes maxRank inPlaceFuel tns v needTrack ok0 tr0).1 ∧
        (needTrack = true → tr0.agrees v (baseAn ++ an0) ctx.instanceLocation → ok1 = true →
          (evalTableAnyOf nodes maxRank inPlaceFuel tns v needTrack ok0 tr0).2.agrees v (baseAn ++ an1) ctx.instanceLocation) := by
  induction hpw with
  | nil =>
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableAnyOf.eq_def]
    exact ⟨ok0, an0, er0, rfl, rfl, fun _ hag _ => hag⟩
  | @cons idx s tn restS restT hhead _ ih =>
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableAnyOf.eq_def]
    dsimp only
    rcases hhead with ⟨out, hout, hval, htr⟩
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind]
    cases hv : out.valid with
    | false =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = false := hval.symm
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact ih ok0 baseAn an0 (er0 ++ out.errors) tr0
    | true =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = true := hval.symm
      simp only [hev, ↓reduceIte, Bool.cond_true]
      cases hnt : needTrack with
      | false =>
        simp only [Bool.not_false, Bool.cond_true]
        rcases ih true baseAn (an0 ++ out.annotations) er0 tr0 with
          ⟨ok1, an1, er1, hfold, hok1, _⟩
        rw [evalTableAnyOf_found_true] at hok1
        exact ⟨ok1, an1, er1, hfold, hok1, fun h => by cases h⟩
      | true =>
        simp only [Bool.not_true, Bool.cond_false]
        have htr' := htr hnt hv
        rw [hnt] at htr'
        rcases ih true baseAn (an0 ++ out.annotations) er0
            (tr0.merge (evalTableNode nodes maxRank inPlaceFuel tn v true).2) with
          ⟨ok1, an1, er1, hfold, hok1, hag1⟩
        rw [hnt] at hok1 hag1
        refine ⟨ok1, an1, er1, hfold, hok1, fun _ hag hok => hag1 rfl ?_ hok⟩
        rw [← List.append_assoc]
        exact LocalTrack.agrees_merge hag htr'

private theorem foldStep_oneOf_ge2_pw {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {v : Value} {idx : Nat} {subs : List Schema} {tns : List TableNode}
    {P : Nat → Schema → TableNode → Prop}
    (hpw : PairwiseRelIdx (fun i s tn =>
      ∃ out, evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] s) s v = .ok out ∧ P i s tn)
      idx subs tns) :
    ∀ (cnt0 : Nat) (an0 : List Annotation) (er0 : List ValidationError),
      cnt0 ≥ 2 →
      ∃ cnt1 an1 er1,
        foldStepIdx (fun (cnt, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
            if res.valid then (cnt + 1, an ++ res.annotations, er)
            else (cnt, an, er ++ res.errors)) idx (cnt0, an0, er0) subs = .ok (cnt1, an1, er1) ∧
        cnt1 ≥ 2 := by
  induction hpw with
  | nil => intro cnt0 an0 er0 hge; exact ⟨cnt0, an0, er0, rfl, hge⟩
  | @cons idx s tn restS restT hhead _ ih =>
    intro cnt0 an0 er0 hge
    rcases hhead with ⟨out, hout, _⟩
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind]
    cases out.valid with
    | false => exact ih cnt0 an0 (er0 ++ out.errors) hge
    | true => exact ih (cnt0 + 1) (an0 ++ out.annotations) er0 (by omega)

private theorem foldStep_oneOf_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat} {v : Value} {needTrack : Bool}
    {idx : Nat} {subs : List Schema} {tns : List TableNode}
    (hpw : PairwiseRelIdx (fun i s tn =>
      ∃ out,
        evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] s) s v = .ok out ∧
        out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 ∧
        (needTrack = true → out.valid = true →
          (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).2.agrees v out.annotations ctx.instanceLocation))
      idx subs tns) :
    ∀ (cnt0 : Nat) (baseAn an0 : List Annotation) (er0 : List ValidationError) (tr0 : LocalTrack),
      cnt0 ≤ 1 →
      ∃ cnt1 an1 er1,
        foldStepIdx (fun (cnt, an, er) i sub =>
          (evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
            if res.valid then (cnt + 1, an ++ res.annotations, er)
            else (cnt, an, er ++ res.errors)) idx (cnt0, an0, er0) subs = .ok (cnt1, an1, er1) ∧
        (cnt1 == 1) = (evalTableOneOf nodes maxRank inPlaceFuel tns v needTrack (decide (cnt0 = 1)) tr0).1 ∧
        (needTrack = true → tr0.agrees v (baseAn ++ an0) ctx.instanceLocation → cnt1 = 1 →
          (evalTableOneOf nodes maxRank inPlaceFuel tns v needTrack (decide (cnt0 = 1)) tr0).2.agrees v (baseAn ++ an1) ctx.instanceLocation) := by
  induction hpw with
  | nil =>
    intro cnt0 baseAn an0 er0 tr0 hle
    rw [evalTableOneOf.eq_def]
    refine ⟨cnt0, an0, er0, rfl, ?_, fun _ hag _ => hag⟩
    cases cnt0 with
    | zero => rfl
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; rfl
  | @cons idx s tn restS restT hhead hrest ih =>
    intro cnt0 baseAn an0 er0 tr0 hle
    rw [evalTableOneOf.eq_def]
    dsimp only
    rcases hhead with ⟨out, hout, hval, htr⟩
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind]
    cases hv : out.valid with
    | false =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = false := hval.symm
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact ih cnt0 baseAn an0 (er0 ++ out.errors) tr0 hle
    | true =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).1 = true := hval.symm
      simp only [hev, ↓reduceIte, Bool.cond_true]
      cases cnt0 with
      | zero =>
        simp only [Nat.zero_ne_one, decide_false, Bool.cond_false]
        let tr' := if needTrack then tr0.merge (evalTableNode nodes maxRank inPlaceFuel tn v needTrack).2 else tr0
        rcases ih 1 baseAn (an0 ++ out.annotations) er0 tr' (Nat.le_refl _) with
          ⟨cnt1, an1, er1, hfold, hok1, hag1⟩
        simp only [decide_true] at hok1 hag1
        refine ⟨cnt1, an1, er1, hfold, hok1, fun hnt hag hc => hag1 hnt ?_ hc⟩
        have hnt' := hnt
        subst hnt'
        rw [← List.append_assoc]
        exact LocalTrack.agrees_merge hag (htr rfl hv)
      | succ n =>
        have hn : n = 0 := by omega
        subst hn
        simp only [decide_true, Bool.cond_true]
        have hrest' := pairwiseRelIdx_mono (P := fun i s' tn' =>
          ∃ out, evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] s') s' v = .ok out ∧
            out.valid = (evalTableNode nodes maxRank inPlaceFuel tn' v needTrack).1 ∧
            (needTrack = true → out.valid = true →
              (evalTableNode nodes maxRank inPlaceFuel tn' v needTrack).2.agrees v out.annotations ctx.instanceLocation))
          (Q := fun i s' _ => ∃ out, evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString i] s') s' v = .ok out ∧ True)
          (fun _ _ _ ⟨o, ho, _⟩ => ⟨o, ho, trivial⟩) hrest
        rcases foldStep_oneOf_ge2_pw hrest' 2 (an0 ++ out.annotations) er0 (Nat.le_refl _) with
          ⟨cnt1, an1, er1, hfold, hge⟩
        refine ⟨cnt1, an1, er1, hfold, ?_, fun _ _ h1 => by omega⟩
        cases hbeq : (cnt1 == 1) with
        | false => rfl
        | true => have := beq_iff_eq.mp hbeq; omega

private theorem foldStep_depSchemas_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {fs : List (String × Value)} {useMap : Bool} {needTrack : Bool}
    {deps : List (String × Schema)} {depTns : List (String × TableNode)}
    (hpw : PairwiseRel (fun p q =>
      p.1 = q.1 ∧
      ∃ out,
        evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", p.1] p.2) p.2 (.obj fs) = .ok out ∧
        out.valid = (evalTableNode nodes maxRank inPlaceFuel q.2 (.obj fs) needTrack).1 ∧
        (needTrack = true → out.valid = true →
          (evalTableNode nodes maxRank inPlaceFuel q.2 (.obj fs) needTrack).2.agrees (.obj fs) out.annotations ctx.instanceLocation))
      deps depTns) :
    ∀ (ok0 : Bool) (baseAn an0 : List Annotation) (er0 : List ValidationError) (tr0 : LocalTrack),
      ∃ ok1 an1 er1,
        foldStep (fun (ok, an, er) (prop, sub) =>
          if (Value.lookupField fs prop).isSome then
            (evalFuel reg k (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub (.obj fs)).map fun res =>
              if res.valid then (ok, an ++ res.annotations, er)
              else (false, an, er ++ res.errors)
          else .ok (ok, an, er)) (ok0, an0, er0) deps = .ok (ok1, an1, er1) ∧
        ok1 = (ok0 && (evalTableDepSchemas nodes maxRank inPlaceFuel depTns fs
          (if useMap then some (Value.buildFirstFieldMap fs) else none) needTrack tr0).1) ∧
        (needTrack = true → tr0.agrees (.obj fs) (baseAn ++ an0) ctx.instanceLocation → ok1 = true →
          (evalTableDepSchemas nodes maxRank inPlaceFuel depTns fs
            (if useMap then some (Value.buildFirstFieldMap fs) else none) needTrack tr0).2.agrees
            (.obj fs) (baseAn ++ an1) ctx.instanceLocation) := by
  induction hpw with
  | nil =>
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableDepSchemas.eq_def]
    exact ⟨ok0, an0, er0, rfl, by simp, fun _ hag _ => hag⟩
  | @cons p q restS restT hhead _ ih =>
    rcases p with ⟨pk, sub⟩
    rcases q with ⟨qk, tn⟩
    rcases hhead with ⟨hkEq, out, hout, hval, htr⟩
    subst hkEq
    intro ok0 baseAn an0 er0 tr0
    rw [evalTableDepSchemas.eq_def]
    dsimp only
    rw [hasFieldAdaptive_eq useMap fs pk]
    simp only [foldStep]
    cases hlk : (Value.lookupField fs pk).isSome with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, StepResult.bind]
      exact ih ok0 baseAn an0 er0 tr0
    | true =>
      simp only [↓reduceIte, Bool.cond_true, hout, StepResult.map, StepResult.bind]
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank inPlaceFuel tn (.obj fs) needTrack).1 = false := hval.symm
        simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        rcases ih false baseAn an0 (er0 ++ out.errors) tr0 with ⟨ok1, an1, er1, hfold, hok1, _⟩
        exact ⟨ok1, an1, er1, hfold, by simp [hok1], fun _ _ h1 => by rw [hok1] at h1; simp at h1⟩
      | true =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank inPlaceFuel tn (.obj fs) needTrack).1 = true := hval.symm
        simp only [hev, ↓reduceIte, Bool.cond_true]
        let tr' := if needTrack then tr0.merge (evalTableNode nodes maxRank inPlaceFuel tn (.obj fs) needTrack).2 else tr0
        rcases ih ok0 baseAn (an0 ++ out.annotations) er0 tr' with ⟨ok1, an1, er1, hfold, hok1, hag1⟩
        refine ⟨ok1, an1, er1, hfold, hok1, fun hnt hag h1 => hag1 hnt ?_ h1⟩
        have hnt' := hnt
        subst hnt'
        rw [← List.append_assoc]
        exact LocalTrack.agrees_merge hag (htr rfl hv)

private theorem foldStep_prefixItems_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel idx : Nat}
    {ps : List Schema} {tns : List TableNode} {fullXs : List Value}
    (hpw : PairwiseRelIdx (fun i s tn =>
      ∀ (item : Value), fullXs[i]? = some item →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["prefixItems", toString i] s).withInstanceLoc
            (ctx.instanceLocation.pushIndex i)) s item = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank tn item false).1)
      idx ps tns) :
    ∀ (ok0 : Bool) (m0 : Option Nat) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ j, Annotation.isItemEvaluatedAt an0 ctx.instanceLocation j = false) →
      ∃ ok1 m1 an1 er1,
        foldStepIdx (fun (ok, mIdx, an, er) i sub =>
          match fullXs[i]? with
          | none => .ok (ok, mIdx, an, er)
          | some item =>
            let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc
              (ctx.instanceLocation.pushIndex i)
            (evalFuel reg k subCtx sub item).map fun res =>
              if res.valid then (ok, some i, an ++ res.annotations, er)
              else (false, some i, an, er ++ res.errors)) idx (ok0, m0, an0, er0) ps =
          .ok (ok1, m1, an1, er1) ∧
        ok1 = (ok0 && evalTablePrefixItems nodes maxRank inPlaceFuel tns (fullXs.drop idx)) ∧
        (∀ j, Annotation.isItemEvaluatedAt an1 ctx.instanceLocation j = false) ∧
        m1 = (if ps.length > 0 && idx < fullXs.length then
                some (min (idx + ps.length) fullXs.length - 1)
              else m0) := by
  induction hpw with
  | nil =>
    intro ok0 m0 an0 er0 hirr
    rw [evalTablePrefixItems.eq_def]
    exact ⟨ok0, m0, an0, er0, rfl, by simp, hirr, by simp⟩
  | @cons idx s tn restS restT hhead _ ih =>
    intro ok0 m0 an0 er0 hirr
    rw [evalTablePrefixItems.eq_def]
    simp only [foldStepIdx]
    cases hget : fullXs[idx]? with
    | none =>
      have hge : fullXs.length ≤ idx := by
        cases Nat.lt_or_ge idx fullXs.length with
        | inl hlt => rw [List.getElem?_eq_getElem hlt] at hget; cases hget
        | inr h => exact h
      have hdrop : fullXs.drop idx = [] := List.drop_eq_nil_of_le hge
      rw [hdrop]
      simp only [StepResult.bind]
      rcases ih ok0 m0 an0 er0 hirr with ⟨ok1, m1, an1, er1, hfold, hok1, hirr1, hm1⟩
      have hdrop1 : fullXs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop1] at hok1
      have hpreNil : evalTablePrefixItems nodes maxRank inPlaceFuel restT [] = true := by
        rw [evalTablePrefixItems.eq_def]; cases restT <;> rfl
      rw [hpreNil, Bool.and_true] at hok1
      have hnotlt1 : ¬(idx + 1 < fullXs.length) := by omega
      have hnotlt : ¬(idx < fullXs.length) := by omega
      simp only [decide_eq_false hnotlt1, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hm1
      refine ⟨ok1, m1, an1, er1, hfold, ?_, hirr1, ?_⟩
      · simpa using hok1
      · simp [hnotlt, hm1]
    | some item =>
      have hlt : idx < fullXs.length := by
        cases Nat.lt_or_ge idx fullXs.length with
        | inl h => exact h
        | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
      have hdrop : fullXs.drop idx = item :: fullXs.drop (idx + 1) := by
        have h1 := List.getElem?_eq_getElem hlt
        rw [hget] at h1; injection h1 with hitem; subst hitem
        exact List.drop_eq_getElem_cons hlt
      rw [hdrop]
      dsimp only
      rcases hhead item hget with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ j, Annotation.isItemEvaluatedAt out.annotations ctx.instanceLocation j = false :=
        isItemEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ j, Annotation.isItemEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation j = false :=
        fun j => by rw [Annotation.isItemEvaluatedAt_append, hirr j, hirrOut j]; rfl
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank tn item false).1 = false := hval.symm
        simp only [hev, Bool.false_and, Bool.and_false]
        rcases ih false (some idx) an0 (er0 ++ out.errors) hirr with
          ⟨ok1, m1, an1, er1, hfold, hok1, hirr1, hm1⟩
        refine ⟨ok1, m1, an1, er1, hfold, ?_, hirr1, ?_⟩
        · simp [hok1]
        · rw [hm1]
          by_cases hcond : restS.length > 0 ∧ idx + 1 < fullXs.length
          · simp only [decide_eq_true hcond.1, decide_eq_true hcond.2, Bool.and_self, ↓reduceIte,
              List.length_cons]
            have h1 : restS.length + 1 > 0 := by omega
            simp only [decide_eq_true h1, decide_eq_true hlt, Bool.and_self, ↓reduceIte]
            congr 1; omega
          · have hf : (decide (restS.length > 0) && decide (idx + 1 < fullXs.length)) = false := by
              by_cases h1 : restS.length > 0 <;> by_cases h2 : idx + 1 < fullXs.length
              · exact absurd ⟨h1, h2⟩ hcond
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have h1 : restS.length + 1 > 0 := by omega
            simp only [decide_eq_true h1, decide_eq_true hlt, Bool.and_self, ↓reduceIte]
            have hmin : min (idx + (restS.length + 1)) fullXs.length - 1 = idx := by
              have hor : restS.length = 0 ∨ fullXs.length ≤ idx + 1 := by
                by_cases hr : restS.length = 0
                · exact Or.inl hr
                · exact Or.inr (by omega)
              rcases hor with hr | hl <;> omega
            rw [hmin]
      | true =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank tn item false).1 = true := hval.symm
        simp only [hev, Bool.true_and]
        rcases ih ok0 (some idx) (an0 ++ out.annotations) er0 hirrApp with
          ⟨ok1, m1, an1, er1, hfold, hok1, hirr1, hm1⟩
        refine ⟨ok1, m1, an1, er1, hfold, hok1, hirr1, ?_⟩
        rw [hm1]
        by_cases hcond : restS.length > 0 ∧ idx + 1 < fullXs.length
        · simp only [decide_eq_true hcond.1, decide_eq_true hcond.2, Bool.and_self, ↓reduceIte,
            List.length_cons]
          have h1 : restS.length + 1 > 0 := by omega
          simp only [decide_eq_true h1, decide_eq_true hlt, Bool.and_self, ↓reduceIte]
          congr 1; omega
        · have hf : (decide (restS.length > 0) && decide (idx + 1 < fullXs.length)) = false := by
            by_cases h1 : restS.length > 0 <;> by_cases h2 : idx + 1 < fullXs.length
            · exact absurd ⟨h1, h2⟩ hcond
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have h1 : restS.length + 1 > 0 := by omega
          simp only [decide_eq_true h1, decide_eq_true hlt, Bool.and_self, ↓reduceIte]
          have hmin : min (idx + (restS.length + 1)) fullXs.length - 1 = idx := by
            have hor : restS.length = 0 ∨ fullXs.length ≤ idx + 1 := by
              by_cases hr : restS.length = 0
              · exact Or.inl hr
              · exact Or.inr (by omega)
            rcases hor with hr | hl <;> omega
          rw [hmin]

private theorem foldStep_items_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel startIdx : Nat}
    {itS : Schema} {itTn : TableNode} :
    ∀ (xs : List Value) (idx : Nat) (ok0 app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ (j : Nat) (x : Value), xs[j]? = some x →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["items"] itS).withInstanceLoc
            (ctx.instanceLocation.pushIndex (idx + j))) itS x = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank itTn x false).1) →
      (∀ j, Annotation.isItemEvaluatedAt an0 ctx.instanceLocation j = false) →
      ∃ ok1 app1 an1 er1,
        foldStepIdx (fun (ok, app, an, er) i item =>
          if i < startIdx then .ok (ok, app, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["items"] itS).withInstanceLoc
              (ctx.instanceLocation.pushIndex i)
            (evalFuel reg k subCtx itS item).map fun res =>
              if res.valid then (ok, true, an ++ res.annotations, er)
              else (false, true, an, er ++ res.errors)) idx (ok0, app0, an0, er0) xs =
          .ok (ok1, app1, an1, er1) ∧
        ok1 = (ok0 && evalTableAllItems nodes maxRank inPlaceFuel itTn (xs.drop (startIdx - idx))) ∧
        app1 = (app0 || (decide (startIdx < idx + xs.length) && !xs.isEmpty)) ∧
        (∀ j, Annotation.isItemEvaluatedAt an1 ctx.instanceLocation j = false) := by
  intro xs
  induction xs with
  | nil =>
    intro idx ok0 app0 an0 er0 _ hirr
    rw [List.drop_nil, evalTableAllItems.eq_def]
    refine ⟨ok0, app0, an0, er0, rfl, by simp, by simp, hirr⟩
  | cons x rest ih =>
    intro idx ok0 app0 an0 er0 hall hirr
    have hallRest : ∀ (j : Nat) (y : Value), rest[j]? = some y →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["items"] itS).withInstanceLoc
            (ctx.instanceLocation.pushIndex ((idx + 1) + j))) itS y = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank itTn y false).1 := by
      intro j y hj
      have h1 := hall (j + 1) y hj
      have heq : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [heq] at h1
    simp only [foldStepIdx]
    by_cases hlt : idx < startIdx
    · simp only [hlt, ↓reduceIte, StepResult.bind]
      have hdrop : (x :: rest).drop (startIdx - idx) = rest.drop (startIdx - (idx + 1)) := by
        cases hsub : startIdx - idx with
        | zero => omega
        | succ m =>
          have hm : m = startIdx - (idx + 1) := by omega
          subst hm; rfl
      rw [hdrop]
      rcases ih (idx + 1) ok0 app0 an0 er0 hallRest hirr with ⟨ok1, app1, an1, er1, hfold, hok1, happ1, hirr1⟩
      refine ⟨ok1, app1, an1, er1, hfold, hok1, ?_, hirr1⟩
      rw [happ1]
      cases rest with
      | nil =>
        have hnot : ¬(startIdx < idx + 1) := by omega
        simp [hnot]
      | cons y ys =>
        simp only [List.length_cons, List.isEmpty_cons, Bool.not_false, Bool.and_true]
        congr 1
        have hltEq : (startIdx < idx + 1 + (ys.length + 1)) ↔ (startIdx < idx + (ys.length + 1 + 1)) := by omega
        by_cases h : startIdx < idx + 1 + (ys.length + 1)
        · simp [h, hltEq.mp h]
        · simp [h, mt hltEq.mpr h]
    · simp only [hlt, ↓reduceIte]
      have hzero : startIdx - idx = 0 := by omega
      have hzero1 : startIdx - (idx + 1) = 0 := by omega
      rw [hzero, List.drop_zero, evalTableAllItems.eq_def]
      dsimp only
      rcases hall 0 x rfl with ⟨out, hout, hval⟩
      simp only [Nat.add_zero] at hout
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ j, Annotation.isItemEvaluatedAt out.annotations ctx.instanceLocation j = false :=
        isItemEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ j, Annotation.isItemEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation j = false :=
        fun j => by rw [Annotation.isItemEvaluatedAt_append, hirr j, hirrOut j]; rfl
      have hgt : startIdx < idx + (rest.length + 1) := by omega
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank itTn x false).1 = false := hval.symm
        simp only [hev, Bool.false_and, Bool.and_false]
        rcases ih (idx + 1) false true an0 (er0 ++ out.errors) hallRest hirr with
          ⟨ok1, app1, an1, er1, hfold, hok1, happ1, hirr1⟩
        refine ⟨ok1, app1, an1, er1, hfold, by simp [hok1], ?_, hirr1⟩
        simp [happ1, hgt]
      | true =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank itTn x false).1 = true := hval.symm
        simp only [hev, Bool.true_and]
        rcases ih (idx + 1) ok0 true (an0 ++ out.annotations) er0 hallRest hirrApp with
          ⟨ok1, app1, an1, er1, hfold, hok1, happ1, hirr1⟩
        rw [hzero1, List.drop_zero] at hok1
        refine ⟨ok1, app1, an1, er1, hfold, hok1, ?_, hirr1⟩
        simp [happ1, hgt]

private theorem foldStep_contains_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel minC : Nat} {maxC? : Option Nat}
    {cS : Schema} {cTn : TableNode} {needTrack : Bool} :
    ∀ (xs : List Value) (idx : Nat) (idxs0 : List Nat) (an0 : List Annotation) (baseTr tr0 : LocalTrack),
      (∀ (j : Nat) (x : Value), xs[j]? = some x →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["contains"] cS).withInstanceLoc
            (ctx.instanceLocation.pushIndex (idx + j))) cS x = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank cTn x false).1) →
      (∀ j, Annotation.isItemEvaluatedAt an0 ctx.instanceLocation j = false) →
      (needTrack = true → ∀ j, tr0.isItemEval j = (baseTr.isItemEval j || idxs0.any (· == j))) →
      ∃ idxs1 an1,
        foldStepIdx (fun (idxs, an) i item =>
          let subCtx := (ctx.enterSubschema reg ["contains"] cS).withInstanceLoc
            (ctx.instanceLocation.pushIndex i)
          (evalFuel reg k subCtx cS item).map fun res =>
            if res.valid then (idxs ++ [i], an ++ res.annotations)
            else (idxs, an)) idx (idxs0, an0) xs = .ok (idxs1, an1) ∧
        idxs0.length ≤ idxs1.length ∧
        (∀ j, Annotation.isItemEvaluatedAt an1 ctx.instanceLocation j = false) ∧
        (decide (idxs1.length ≥ minC) &&
          match maxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) =
          (evalTableContains nodes maxRank inPlaceFuel cTn minC maxC? idx idxs0.length xs needTrack tr0).1 ∧
        (needTrack = true →
          (decide (idxs1.length ≥ minC) &&
            match maxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) = true →
          ∀ j, (evalTableContains nodes maxRank inPlaceFuel cTn minC maxC? idx idxs0.length xs needTrack tr0).2.isItemEval j =
            (baseTr.isItemEval j || idxs1.any (· == j))) := by
  intro xs
  induction xs with
  | nil =>
    intro idx idxs0 an0 baseTr tr0 _ hirr htr0
    rw [evalTableContains.eq_def]
    dsimp only
    refine ⟨idxs0, an0, rfl, Nat.le_refl _, hirr, rfl, fun hnt hok j => ?_⟩
    simp only [hok, ↓reduceIte]
    exact htr0 hnt j
  | cons x rest ih =>
    intro idx idxs0 an0 baseTr tr0 hall hirr htr0
    have hallRest : ∀ (j : Nat) (y : Value), rest[j]? = some y →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["contains"] cS).withInstanceLoc
            (ctx.instanceLocation.pushIndex ((idx + 1) + j))) cS y = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank cTn y false).1 := by
      intro j y hj
      have h1 := hall (j + 1) y hj
      have heq : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [heq] at h1
    rw [evalTableContains.eq_def]
    dsimp only
    rcases hall 0 x rfl with ⟨out, hout, hval⟩
    simp only [Nat.add_zero] at hout
    simp only [foldStepIdx, hout, StepResult.map, StepResult.bind]
    have hirrOut : ∀ j, Annotation.isItemEvaluatedAt out.annotations ctx.instanceLocation j = false :=
      isItemEvaluatedAt_of_child_eval rfl hout
    have hirrApp : ∀ j, Annotation.isItemEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation j = false :=
      fun j => by rw [Annotation.isItemEvaluatedAt_append, hirr j, hirrOut j]; rfl
    cases hv : out.valid with
    | false =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank maxRank cTn x false).1 = false := hval.symm
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.and_false]
      cases maxC? with
      | none =>
        by_cases hsc : (!needTrack && decide (idxs0.length ≥ minC)) = true
        · simp only [hsc, Bool.cond_true]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsc
          rcases ih (idx + 1) idxs0 an0 baseTr tr0 hallRest hirr htr0 with ⟨idxs1, an1, hfold, hle, hirr1, _, _⟩
          refine ⟨idxs1, an1, hfold, hle, hirr1, ?_, fun h => by rw [hsc.1] at h; cases h⟩
          have : idxs1.length ≥ minC := by omega
          simp [this]
        · have hscf : (!needTrack && decide (idxs0.length ≥ minC)) = false :=
            Bool.eq_false_iff.mpr hsc
          simp only [hscf, Bool.cond_false]
          exact ih (idx + 1) idxs0 an0 baseTr tr0 hallRest hirr htr0
      | some maxC =>
        by_cases hgt : decide (idxs0.length > maxC) = true
        · simp only [hgt, Bool.cond_true]
          simp only [decide_eq_true_eq] at hgt
          rcases ih (idx + 1) idxs0 an0 baseTr tr0 hallRest hirr htr0 with ⟨idxs1, an1, hfold, hle, hirr1, _, _⟩
          have hnotle : ¬(idxs1.length ≤ maxC) := by omega
          refine ⟨idxs1, an1, hfold, hle, hirr1, ?_, fun _ hok => by simp [hnotle] at hok⟩
          simp [hnotle]
        · have hgtf : decide (idxs0.length > maxC) = false :=
            Bool.eq_false_iff.mpr hgt
          simp only [hgtf, Bool.cond_false]
          exact ih (idx + 1) idxs0 an0 baseTr tr0 hallRest hirr htr0
    | true =>
      rw [hv] at hval
      have hev : (evalTableNode nodes maxRank maxRank cTn x false).1 = true := hval.symm
      simp only [hev, ↓reduceIte, Bool.cond_true, Bool.and_true]
      let tr' := if needTrack then tr0.markItem idx else tr0
      have htr' : needTrack = true → ∀ j, tr'.isItemEval j = (baseTr.isItemEval j || (idxs0 ++ [idx]).any (· == j)) := by
        intro hnt j
        simp only [tr', hnt, ↓reduceIte, LocalTrack.isItemEval_markItem, htr0 hnt j, List.any_append,
          List.any_cons, List.any_nil, Bool.or_false]
        have hbeq : decide (idx = j) = (idx == j) := by by_cases h : idx = j <;> simp [h]
        rw [hbeq]
        ac_rfl
      have hlen1 : (idxs0 ++ [idx]).length = idxs0.length + 1 := by simp
      cases maxC? with
      | none =>
        by_cases hsc : (!needTrack && decide (idxs0.length + 1 ≥ minC)) = true
        · simp only [hsc, Bool.cond_true]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsc
          rcases ih (idx + 1) (idxs0 ++ [idx]) (an0 ++ out.annotations) baseTr tr' hallRest hirrApp htr' with
            ⟨idxs1, an1, hfold, hle, hirr1, _, _⟩
          refine ⟨idxs1, an1, hfold, by omega, hirr1, ?_, fun h => by rw [hsc.1] at h; cases h⟩
          have : idxs1.length ≥ minC := by omega
          simp [this]
        · have hscf : (!needTrack && decide (idxs0.length + 1 ≥ minC)) = false :=
            Bool.eq_false_iff.mpr hsc
          simp only [hscf, Bool.cond_false]
          rcases ih (idx + 1) (idxs0 ++ [idx]) (an0 ++ out.annotations) baseTr tr' hallRest hirrApp htr' with
            ⟨idxs1, an1, hfold, hle, hirr1, hok1, htr1⟩
          rw [hlen1] at hok1 htr1
          exact ⟨idxs1, an1, hfold, by omega, hirr1, hok1, htr1⟩
      | some maxC =>
        by_cases hgt : decide (idxs0.length + 1 > maxC) = true
        · simp only [hgt, Bool.cond_true]
          simp only [decide_eq_true_eq] at hgt
          rcases ih (idx + 1) (idxs0 ++ [idx]) (an0 ++ out.annotations) baseTr tr' hallRest hirrApp htr' with
            ⟨idxs1, an1, hfold, hle, hirr1, _, _⟩
          have hnotle : ¬(idxs1.length ≤ maxC) := by omega
          refine ⟨idxs1, an1, hfold, by omega, hirr1, ?_, fun _ hok => by simp [hnotle] at hok⟩
          simp [hnotle]
        · have hgtf : decide (idxs0.length + 1 > maxC) = false :=
            Bool.eq_false_iff.mpr hgt
          simp only [hgtf, Bool.cond_false]
          rcases ih (idx + 1) (idxs0 ++ [idx]) (an0 ++ out.annotations) baseTr tr' hallRest hirrApp htr' with
            ⟨idxs1, an1, hfold, hle, hirr1, hok1, htr1⟩
          rw [hlen1] at hok1 htr1
          exact ⟨idxs1, an1, hfold, by omega, hirr1, hok1, htr1⟩

private theorem foldStep_properties_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {fs : List (String × Value)} {useMap : Bool} {needTrack : Bool}
    {props : List (String × Schema)} {propsTn : List (String × TableNode)}
    (hm : ∀ key val, lookupFieldAdaptive fs (if useMap then some (Value.buildFirstFieldMap fs) else none) key = some val →
      val.size < (Value.obj fs).size)
    (hpw : PairwiseRel (fun p q =>
      p.1 = q.1 ∧
      ∀ val, Value.lookupField fs p.1 = some val →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc
            (ctx.instanceLocation.push p.1)) p.2 val = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank q.2 val false).1)
      props propsTn) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError)
      (baseTr tr0 : LocalTrack),
      (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
      (needTrack = true → ∀ p, tr0.isPropEval p = (baseTr.isPropEval p || ks0.any (· == p))) →
      ∃ ok1 ks1 an1 er1,
        foldStep (fun (ok, ks, an, er) (pk, sub) =>
          match Value.lookupField fs pk with
          | none => .ok (ok, ks, an, er)
          | some val =>
            let subCtx := (ctx.enterSubschema reg ["properties", pk] sub).withInstanceLoc
              (ctx.instanceLocation.push pk)
            (evalFuel reg k subCtx sub val).map fun res =>
              if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er)
              else (false, ks ++ [pk], an, er ++ res.errors)) (ok0, ks0, an0, er0) props =
          .ok (ok1, ks1, an1, er1) ∧
        ok1 = (ok0 && (evalTableProps nodes maxRank inPlaceFuel propsTn fs
          (if useMap then some (Value.buildFirstFieldMap fs) else none) hm needTrack tr0).1) ∧
        (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) ∧
        (∀ p, ks1.any (· == p) =
          (ks0.any (· == p) || props.any (fun (pk, _) => pk == p && (Value.lookupField fs pk).isSome))) ∧
        (needTrack = true → ok1 = true →
          ∀ p, (evalTableProps nodes maxRank inPlaceFuel propsTn fs
            (if useMap then some (Value.buildFirstFieldMap fs) else none) hm needTrack tr0).2.isPropEval p =
            (baseTr.isPropEval p || ks1.any (· == p))) := by
  induction hpw with
  | nil =>
    intro ok0 ks0 an0 er0 baseTr tr0 hirr htr0
    rw [evalTableProps.eq_def]
    refine ⟨ok0, ks0, an0, er0, rfl, by simp, hirr, by simp, fun hnt _ p => htr0 hnt p⟩
  | @cons p q restS restT hhead _ ih =>
    rcases p with ⟨pk, sub⟩
    rcases q with ⟨qk, tn⟩
    rcases hhead with ⟨hkEq, hvalFn⟩
    subst hkEq
    intro ok0 ks0 an0 er0 baseTr tr0 hirr htr0
    rw [evalTableProps.eq_def]
    dsimp only
    simp only [foldStep]
    have hlkEq := lookupFieldAdaptive_eq useMap fs pk
    cases hlkA : lookupFieldAdaptive fs (if useMap then some (Value.buildFirstFieldMap fs) else none) pk with
    | none =>
      have hlk : Value.lookupField fs pk = none := hlkEq.symm.trans hlkA
      simp only [hlk, StepResult.bind]
      rcases ih ok0 ks0 an0 er0 baseTr tr0 hirr htr0 with ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, hks1, htr1⟩
      refine ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, fun prop => ?_, htr1⟩
      rw [hks1 prop]; simp [hlk]
    | some val =>
      have hlk : Value.lookupField fs pk = some val := hlkEq.symm.trans hlkA
      simp only [hlk]
      rcases hvalFn val hlk with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ prop, Annotation.isPropEvaluatedAt out.annotations ctx.instanceLocation prop = false :=
        isPropEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ prop, Annotation.isPropEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation prop = false :=
        fun prop => by rw [Annotation.isPropEvaluatedAt_append, hirr prop, hirrOut prop]; rfl
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank tn val false).1 = false := hval.symm
        simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        rcases ih false (ks0 ++ [pk]) an0 (er0 ++ out.errors) baseTr (tr0.markProp pk) hirr
          (fun hnt prop => by
            simp only [LocalTrack.isPropEval_markProp, htr0 hnt prop, List.any_append, List.any_cons,
              List.any_nil, Bool.or_false]
            ac_rfl) with ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, hks1, _⟩
        refine ⟨ok1, ks1, an1, er1, hfold, by simp [hok1], hirr1, fun prop => ?_,
          fun _ h1 => by rw [hok1] at h1; simp at h1⟩
        rw [hks1 prop]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hlk,
          Option.isSome_some, Bool.and_true]; ac_rfl
      | true =>
        rw [hv] at hval
        have hev : (evalTableNode nodes maxRank maxRank tn val false).1 = true := hval.symm
        simp only [hev, ↓reduceIte, Bool.cond_true]
        let tr' := if needTrack then tr0.markProp pk else tr0
        have htr' : needTrack = true → ∀ prop, tr'.isPropEval prop = (baseTr.isPropEval prop || (ks0 ++ [pk]).any (· == prop)) := by
          intro hnt prop
          simp only [tr', hnt, ↓reduceIte, LocalTrack.isPropEval_markProp, htr0 hnt prop, List.any_append,
            List.any_cons, List.any_nil, Bool.or_false]
          ac_rfl
        rcases ih ok0 (ks0 ++ [pk]) (an0 ++ out.annotations) er0 baseTr tr' hirrApp htr' with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, hks1, htr1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, fun prop => ?_, htr1⟩
        rw [hks1 prop]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hlk,
          Option.isSome_some, Bool.and_true]; ac_rfl

private theorem foldStep_patProps_inner {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {pat : String} {sub : Schema} {g : String → Value → Bool} {fs : List (String × Value)}
    (hall : ∀ kv ∈ fs, Regex.test pat kv.1 = true →
      ∃ out,
        evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
          (ctx.instanceLocation.push kv.1)) sub kv.2 = .ok out ∧
        out.valid = g kv.1 kv.2) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
      ∃ ok1 ks1 an1 er1,
        foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
          if Regex.test pat pk then
            let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
              (ctx.instanceLocation.push pk)
            (evalFuel reg k subCtx sub val).map fun res =>
              let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
              if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
              else (false, ks2, an1, er1 ++ res.errors)
          else .ok (ok1, ks1, an1, er1)) (ok0, ks0, an0, er0) fs = .ok (ok1, ks1, an1, er1) ∧
        ok1 = (ok0 && fs.all fun kv => if Regex.test pat kv.1 then g kv.1 kv.2 else true) ∧
        (∀ p, ks1.any (· == p) = (ks0.any (· == p) || fs.any (fun kv => kv.1 == p && Regex.test pat kv.1))) ∧
        (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) := by
  induction fs with
  | nil =>
    intro ok0 ks0 an0 er0 hirr
    exact ⟨ok0, ks0, an0, er0, rfl, by simp, by simp, hirr⟩
  | cons kv rest ih =>
    rcases kv with ⟨pk, val⟩
    intro ok0 ks0 an0 er0 hirr
    have hrest := ih (fun kv' hkv' => hall kv' (List.mem_cons_of_mem _ hkv'))
    simp only [foldStep]
    cases hre : Regex.test pat pk with
    | false =>
      simp only [hre, Bool.false_eq_true, ↓reduceIte, StepResult.bind, List.all_cons, List.any_cons,
        Bool.and_false, Bool.true_and, Bool.false_or]
      exact hrest ok0 ks0 an0 er0 hirr
    | true =>
      simp only [↓reduceIte]
      rcases hall (pk, val) List.mem_cons_self hre with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ p, Annotation.isPropEvaluatedAt out.annotations ctx.instanceLocation p = false :=
        isPropEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ p, Annotation.isPropEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation p = false :=
        fun p => by rw [Annotation.isPropEvaluatedAt_append, hirr p, hirrOut p]; rfl
      have hks2 : ∀ p, (if ks0.contains pk then ks0 else ks0 ++ [pk]).any (· == p) =
          (ks0.any (· == p) || (pk == p)) := by
        intro p
        cases hc : ks0.contains pk with
        | false => simp [List.any_append]
        | true =>
          simp only [↓reduceIte]
          cases hpe : (pk == p) with
          | false => simp
          | true =>
            have hp : pk = p := beq_iff_eq.mp hpe
            subst hp
            have hmem : pk ∈ ks0 := List.elem_iff.mp hc
            have hany : ks0.any (· == pk) = true := List.any_eq_true.mpr ⟨pk, hmem, beq_self_eq_true pk⟩
            simp [hany]
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        rcases hrest false (if ks0.contains pk then ks0 else ks0 ++ [pk]) an0 (er0 ++ out.errors) hirr with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hks1, hirr1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, ?_, fun p => ?_, hirr1⟩
        · simp [hok1, ← hval, hre]
        · rw [hks1 p, hks2 p]; simp only [List.any_cons, hre, Bool.and_true]; ac_rfl
      | true =>
        rw [hv] at hval
        rcases hrest ok0 (if ks0.contains pk then ks0 else ks0 ++ [pk]) (an0 ++ out.annotations) er0 hirrApp with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hks1, hirr1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, ?_, fun p => ?_, hirr1⟩
        · simp [hok1, ← hval, hre]
        · rw [hks1 p, hks2 p]; simp only [List.any_cons, hre, Bool.and_true]; ac_rfl

private theorem foldStep_patProps_outer {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {fs : List (String × Value)} {pps : List (String × Schema)} {g : String → Schema → String → Value → Bool}
    (hall : ∀ pp ∈ pps, ∀ kv ∈ fs, Regex.test pp.1 kv.1 = true →
      ∃ out,
        evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", pp.1] pp.2).withInstanceLoc
          (ctx.instanceLocation.push kv.1)) pp.2 kv.2 = .ok out ∧
        out.valid = g pp.1 pp.2 kv.1 kv.2) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
      ∃ ok1 ks1 an1 er1,
        foldStep (fun state (pat, sub) =>
          foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
            if Regex.test pat pk then
              let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
                (ctx.instanceLocation.push pk)
              (evalFuel reg k subCtx sub val).map fun res =>
                let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
                else (false, ks2, an1, er1 ++ res.errors)
            else .ok (ok1, ks1, an1, er1)) state fs) (ok0, ks0, an0, er0) pps = .ok (ok1, ks1, an1, er1) ∧
        ok1 = (ok0 && pps.all fun pp => fs.all fun kv => if Regex.test pp.1 kv.1 then g pp.1 pp.2 kv.1 kv.2 else true) ∧
        (∀ p, ks1.any (· == p) =
          (ks0.any (· == p) || pps.any (fun pp => fs.any (fun kv => kv.1 == p && Regex.test pp.1 kv.1)))) ∧
        (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) := by
  induction pps with
  | nil =>
    intro ok0 ks0 an0 er0 hirr
    exact ⟨ok0, ks0, an0, er0, rfl, by simp, by simp, hirr⟩
  | cons pp rest ih =>
    rcases pp with ⟨pat, sub⟩
    intro ok0 ks0 an0 er0 hirr
    simp only [foldStep]
    rcases foldStep_patProps_inner (hall (pat, sub) List.mem_cons_self) ok0 ks0 an0 er0 hirr with
      ⟨okM, ksM, anM, erM, hinner, hokM, hksM, hirrM⟩
    rw [hinner]; simp only [StepResult.bind]
    rcases ih (fun pp' hpp' => hall pp' (List.mem_cons_of_mem _ hpp')) okM ksM anM erM hirrM with
      ⟨ok1, ks1, an1, er1, houter, hok1, hks1, hirr1⟩
    refine ⟨ok1, ks1, an1, er1, houter, ?_, fun p => ?_, hirr1⟩
    · rw [hok1, hokM, List.all_cons]; simp [Bool.and_assoc]
    · rw [hks1 p, hksM p, List.any_cons]; ac_rfl

private theorem foldStep_addProps_spec {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {isCov : String → Bool} {addS : Schema} {g : Value → Bool} {fs : List (String × Value)}
    (hall : ∀ kv ∈ fs, isCov kv.1 = false →
      ∃ out,
        evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
          (ctx.instanceLocation.push kv.1)) addS kv.2 = .ok out ∧
        out.valid = g kv.2) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
      ∃ ok1 ks1 an1 er1,
        foldStep (fun (ok, ks, an, er) (pk, val) =>
          if isCov pk then .ok (ok, ks, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
              (ctx.instanceLocation.push pk)
            (evalFuel reg k subCtx addS val).map fun res =>
              if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er)
              else (false, ks ++ [pk], an, er ++ res.errors)) (ok0, ks0, an0, er0) fs = .ok (ok1, ks1, an1, er1) ∧
        ok1 = (ok0 && fs.all fun kv => if isCov kv.1 then true else g kv.2) ∧
        (∀ p, ks1.any (· == p) = (ks0.any (· == p) || fs.any (fun kv => kv.1 == p && !isCov kv.1))) ∧
        (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) := by
  induction fs with
  | nil =>
    intro ok0 ks0 an0 er0 hirr
    exact ⟨ok0, ks0, an0, er0, rfl, by simp, by simp, hirr⟩
  | cons kv rest ih =>
    rcases kv with ⟨pk, val⟩
    intro ok0 ks0 an0 er0 hirr
    have hrest := ih (fun kv' hkv' => hall kv' (List.mem_cons_of_mem _ hkv'))
    simp only [foldStep]
    cases hcov : isCov pk with
    | true =>
      simp only [hcov, ↓reduceIte, StepResult.bind, List.all_cons, List.any_cons, Bool.not_true,
        Bool.and_false, Bool.true_and, Bool.false_or]
      exact hrest ok0 ks0 an0 er0 hirr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hall (pk, val) List.mem_cons_self hcov with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ p, Annotation.isPropEvaluatedAt out.annotations ctx.instanceLocation p = false :=
        isPropEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ p, Annotation.isPropEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation p = false :=
        fun p => by rw [Annotation.isPropEvaluatedAt_append, hirr p, hirrOut p]; rfl
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        rcases hrest false (ks0 ++ [pk]) an0 (er0 ++ out.errors) hirr with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hks1, hirr1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, ?_, fun p => ?_, hirr1⟩
        · simp [hok1, ← hval, hcov]
        · rw [hks1 p]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hcov,
            Bool.not_false, Bool.and_true]; ac_rfl
      | true =>
        rw [hv] at hval
        rcases hrest ok0 (ks0 ++ [pk]) (an0 ++ out.annotations) er0 hirrApp with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hks1, hirr1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, ?_, fun p => ?_, hirr1⟩
        · simp [hok1, ← hval, hcov]
        · rw [hks1 p]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hcov,
            Bool.not_false, Bool.and_true]; ac_rfl

private theorem foldStep_propNames_spec {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {pnS : Schema} {g : String → Bool} {fs : List (String × Value)}
    (hall : ∀ kv ∈ fs,
      ∃ out,
        evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str kv.1) = .ok out ∧
        out.valid = g kv.1) :
    ∀ (ok0 : Bool) (er0 : List ValidationError),
      ∃ ok1 er1,
        foldStep (fun (ok, er) (pk, _) =>
          (evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str pk)).map fun res =>
            if res.valid then (ok, er) else (false, er ++ res.errors)) (ok0, er0) fs = .ok (ok1, er1) ∧
        ok1 = (ok0 && fs.all fun kv => g kv.1) := by
  induction fs with
  | nil => intro ok0 er0; exact ⟨ok0, er0, rfl, by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨pk, val⟩
    intro ok0 er0
    simp only [foldStep]
    rcases hall (pk, val) List.mem_cons_self with ⟨out, hout, hval⟩
    simp only [hout, StepResult.map, StepResult.bind]
    have hrest := ih (fun kv' hkv' => hall kv' (List.mem_cons_of_mem _ hkv'))
    cases hv : out.valid with
    | false =>
      rw [hv] at hval
      rcases hrest false (er0 ++ out.errors) with ⟨ok1, er1, hfold, hok1⟩
      exact ⟨ok1, er1, hfold, by simp [hok1, ← hval]⟩
    | true =>
      rw [hv] at hval
      rcases hrest ok0 er0 with ⟨ok1, er1, hfold, hok1⟩
      exact ⟨ok1, er1, hfold, by simp [hok1, ← hval]⟩

private theorem evalTablePatPropsForField_spec (nodes : Array TableNode) (maxRank : Nat)
    (pps : List (String × TableNode)) (pk : String) (val : Value) (matched : Bool) :
    evalTablePatPropsForField nodes maxRank (pps.map fun p => (compileRegex p.1, p.2)) pk val matched =
      if pps.all (fun (pat, sub) => if Regex.test pat pk then (evalTableNode nodes maxRank maxRank sub val false).1 else true) then
        if matched || pps.any (fun (pat, _) => Regex.test pat pk) then .matched else .noMatch
      else .failed := by
  induction pps generalizing matched with
  | nil =>
    rw [List.map_nil, evalTablePatPropsForField.eq_def]
    cases matched <;> simp
  | cons p rest ih =>
    rcases p with ⟨pat, sub⟩
    rw [List.map_cons, evalTablePatPropsForField.eq_def]
    dsimp only
    rw [matchCompiledRegex_eq_test]
    cases hre : Regex.test pat pk with
    | false =>
      simp only [Bool.cond_false, List.all_cons, List.any_cons, hre, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_or]
      exact ih matched
    | true =>
      simp only [Bool.cond_true, List.all_cons, List.any_cons, hre, ↓reduceIte, Bool.true_or]
      cases hv : (evalTableNode nodes maxRank maxRank sub val false).1 with
      | false =>
        simp only [Bool.cond_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [Bool.cond_true, Bool.true_and]
        rw [ih true]
        simp only [Bool.true_or, Bool.or_true]

private theorem evalTablePatPropsForField_empty_skip (nodes : Array TableNode) (maxRank : Nat)
    (pps : List (Option Regex.Compiled × TableNode)) (pk : String) (val : Value) :
    (if pps.isEmpty then PatPropRes.noMatch else evalTablePatPropsForField nodes maxRank pps pk val false) =
      evalTablePatPropsForField nodes maxRank pps pk val false := by
  cases pps with
  | nil => rw [evalTablePatPropsForField.eq_def]; rfl
  | cons _ _ => rfl

private theorem evalTableObjFields_spec (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (pps : List (String × TableNode))
    (add? : Option (Std.HashSet String × TableNode))
    (pn? : Option TableNode)
    (fs : List (String × Value)) (needTrack : Bool) (tr0 : LocalTrack) :
    let patCompiled := pps.map fun p => (compileRegex p.1, p.2)
    let res := evalTableObjFields nodes maxRank inPlaceFuel patCompiled add? pn? fs needTrack tr0
    res.1 =
      (fs.all (fun kv => match pn? with | none => true | some pnS => (evalTableNode nodes maxRank maxRank pnS (.str kv.1) false).1) &&
       pps.all (fun (pat, sub) => fs.all fun kv => if Regex.test pat kv.1 then (evalTableNode nodes maxRank maxRank sub kv.2 false).1 else true) &&
       match add? with
       | none => true
       | some (propSet, addS) =>
         fs.all fun kv =>
           if propSet.contains kv.1 || pps.any (fun (pat, _) => Regex.test pat kv.1) then true
           else (evalTableNode nodes maxRank maxRank addS kv.2 false).1) ∧
    (needTrack = true → res.1 = true →
      match add? with
      | some _ => ∀ p, res.2.isPropEval p = true
      | none => ∀ p, res.2.isPropEval p =
          (tr0.isPropEval p || fs.any (fun kv => kv.1 == p && pps.any (fun (pat, _) => Regex.test pat kv.1)))) := by
  induction fs generalizing tr0 with
  | nil =>
    dsimp only
    rw [evalTableObjFields.eq_def]
    dsimp only
    have hpatNil : pps.all (fun _ => true) = true := by
      induction pps with | nil => rfl | cons _ _ ih => exact ih
    refine ⟨?_, fun hnt _ => ?_⟩
    · cases add? <;> simp [hpatNil]
    · cases add? with
      | none => intro p; simp
      | some _ => intro p; simp [hnt, LocalTrack.isPropEval_markAllProps]
  | cons kv rest ih =>
    rcases kv with ⟨pk, val⟩
    dsimp only
    rw [evalTableObjFields.eq_def]
    dsimp only
    rw [evalTablePatPropsForField_empty_skip, evalTablePatPropsForField_spec]
    simp only [Bool.false_or]
    have hswap : pps.all (fun (pat, sub) =>
        (if Regex.test pat pk then (evalTableNode nodes maxRank maxRank sub val false).1 else true) &&
        rest.all (fun kv' => if Regex.test pat kv'.1 then (evalTableNode nodes maxRank maxRank sub kv'.2 false).1 else true)) =
      (pps.all (fun (pat, sub) => if Regex.test pat pk then (evalTableNode nodes maxRank maxRank sub val false).1 else true) &&
       pps.all (fun (pat, sub) => rest.all fun kv' => if Regex.test pat kv'.1 then (evalTableNode nodes maxRank maxRank sub kv'.2 false).1 else true)) := by
      clear ih
      induction pps with
      | nil => rfl
      | cons p rs ihr =>
        rcases p with ⟨pat, sub⟩
        simp only [List.all_cons]
        rw [ihr]
        cases (if Regex.test pat pk then (evalTableNode nodes maxRank maxRank sub val false).1 else true) <;>
          cases (rest.all fun kv' => if Regex.test pat kv'.1 then (evalTableNode nodes maxRank maxRank sub kv'.2 false).1 else true) <;>
          simp
    cases hpn : (match pn? with | none => true | some pnS => (evalTableNode nodes maxRank maxRank pnS (.str pk) false).1) with
    | false =>
      simp only [Bool.not_false, Bool.cond_true, List.all_cons, hpn, Bool.false_and]
      exact ⟨trivial, fun _ h => by cases h⟩
    | true =>
      simp only [Bool.not_true, Bool.cond_false, List.all_cons, hpn, Bool.true_and]
      cases hpat : pps.all (fun (pat, sub) => if Regex.test pat pk then (evalTableNode nodes maxRank maxRank sub val false).1 else true) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hswap, hpat]
        simp
      | true =>
        simp only [↓reduceIte]
        rw [hswap, hpat, Bool.true_and]
        cases hmp : pps.any (fun (pat, _) => Regex.test pat pk) with
        | true =>
          simp only [↓reduceIte, Bool.or_true, Bool.true_and]
          cases add? with
          | none =>
            simp only [Option.isSome_none, Bool.not_false, Bool.and_true]
            let tr' := if needTrack then tr0.markProp pk else tr0
            rcases ih tr' with ⟨hokR, htrR⟩
            refine ⟨by simpa using hokR, fun hnt hok p => ?_⟩
            rw [htrR hnt hok p]
            simp only [tr', hnt, ↓reduceIte, LocalTrack.isPropEval_markProp, List.any_cons, hmp, Bool.and_true]
            ac_rfl
          | some pa =>
            rcases pa with ⟨propSet, addS⟩
            simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rcases ih tr0 with ⟨hokR, htrR⟩
            exact ⟨hokR, htrR⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          cases add? with
          | none =>
            simp only [Bool.not_true, Bool.cond_false]
            rcases ih tr0 with ⟨hokR, htrR⟩
            refine ⟨by simpa using hokR, fun hnt hok p => ?_⟩
            rw [htrR hnt hok p]
            simp [List.any_cons, hmp]
          | some pa =>
            rcases pa with ⟨propSet, addS⟩
            dsimp only
            cases hokA : (if propSet.contains pk then true
                          else (evalTableNode nodes maxRank maxRank addS val false).1) with
            | false =>
              have hcondF : (cond (propSet.contains pk) true
                  (evalTableNode nodes maxRank maxRank addS val false).1) = false := by
                cases h : propSet.contains pk <;> simp_all
              simp only [hcondF, Bool.not_false, Bool.cond_true, Bool.false_and, Bool.and_false]
              exact ⟨trivial, fun _ h => by cases h⟩
            | true =>
              have hcondT : (cond (propSet.contains pk) true
                  (evalTableNode nodes maxRank maxRank addS val false).1) = true := by
                cases h : propSet.contains pk <;> simp_all
              simp only [hcondT, Bool.not_true, Bool.cond_false, Bool.true_and]
              rcases ih tr0 with ⟨hokR, htrR⟩
              exact ⟨hokR, htrR⟩

private theorem foldStep_unevalItems_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {uiS : Schema} {uiTn : TableNode} {priorAnnots : List Annotation} {track : LocalTrack} :
    ∀ (xs : List Value) (idx : Nat) (ok0 app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ (j : Nat) (x : Value), xs[j]? = some x →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
            (ctx.instanceLocation.pushIndex (idx + j))) uiS x = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank uiTn x false).1) →
      (∀ j < xs.length, track.isItemEval (idx + j) = Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation (idx + j)) →
      (∀ j, Annotation.isItemEvaluatedAt an0 ctx.instanceLocation j = false) →
      ∃ ok1 app1 an1 er1,
        foldStepIdx (fun (ok, app, an, er) i item =>
          if Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation i then .ok (ok, app, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
              (ctx.instanceLocation.pushIndex i)
            (evalFuel reg k subCtx uiS item).map fun res =>
              if res.valid then (ok, true, an ++ res.annotations, er)
              else (false, true, an, er ++ res.errors)) idx (ok0, app0, an0, er0) xs =
          .ok (ok1, app1, an1, er1) ∧
        ok1 = (ok0 && evalTableUnevalItems nodes maxRank inPlaceFuel uiTn track idx xs) ∧
        (∀ j, Annotation.isItemEvaluatedAt an1 ctx.instanceLocation j = false) ∧
        (app1 = false → ∀ j < xs.length, Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation (idx + j) = true) := by
  intro xs
  induction xs with
  | nil =>
    intro idx ok0 app0 an0 er0 _ _ hirr
    rw [evalTableUnevalItems.eq_def]
    exact ⟨ok0, app0, an0, er0, rfl, by simp, hirr, fun _ j hj => by simp at hj⟩
  | cons x rest ih =>
    intro idx ok0 app0 an0 er0 hall hag hirr
    rw [evalTableUnevalItems.eq_def]
    dsimp only
    have hallRest : ∀ (j : Nat) (y : Value), rest[j]? = some y →
        ∃ out,
          evalFuel reg k ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
            (ctx.instanceLocation.pushIndex ((idx + 1) + j))) uiS y = .ok out ∧
          out.valid = (evalTableNode nodes maxRank maxRank uiTn y false).1 := by
      intro j y hj
      have h1 := hall (j + 1) y hj
      have heq : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [heq] at h1
    have hag0 : track.isItemEval idx = Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation idx := by
      simpa using hag 0 (by simp)
    have hagRest : ∀ j < rest.length,
        track.isItemEval ((idx + 1) + j) = Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation ((idx + 1) + j) := by
      intro j hj
      have h1 := hag (j + 1) (by simp; omega)
      have heq : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [heq] at h1
    simp only [foldStepIdx, hag0]
    cases hev : Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation idx with
    | true =>
      simp only [↓reduceIte, Bool.cond_true, Bool.true_and, StepResult.bind]
      rcases ih (idx + 1) ok0 app0 an0 er0 hallRest hagRest hirr with ⟨ok1, app1, an1, er1, hfold, hok1, hirr1, happ1⟩
      refine ⟨ok1, app1, an1, er1, hfold, hok1, hirr1, fun hf j hj => ?_⟩
      cases j with
      | zero => simpa using hev
      | succ j' =>
        have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
        rw [heq]; exact happ1 hf j' (by simp at hj; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      rcases hall 0 x rfl with ⟨out, hout, hval⟩
      simp only [Nat.add_zero] at hout
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ j, Annotation.isItemEvaluatedAt out.annotations ctx.instanceLocation j = false :=
        isItemEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ j, Annotation.isItemEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation j = false :=
        fun j => by rw [Annotation.isItemEvaluatedAt_append, hirr j, hirrOut j]; rfl
      have hAppStaysTrue : ∀ (i0 : Nat) (okA : Bool) (anA : List Annotation) (erA : List ValidationError)
          (ys : List Value) (okB appB : Bool) (anB : List Annotation) (erB : List ValidationError),
          foldStepIdx (fun (ok, app, an, er) i item =>
            if Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation i then .ok (ok, app, an, er)
            else
              let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
                (ctx.instanceLocation.pushIndex i)
              (evalFuel reg k subCtx uiS item).map fun res =>
                if res.valid then (ok, true, an ++ res.annotations, er)
                else (false, true, an, er ++ res.errors)) i0 (okA, true, anA, erA) ys =
            .ok (okB, appB, anB, erB) → appB = true := by
        intro i0 okA anA erA ys
        induction ys generalizing i0 okA anA erA with
        | nil => intro _ _ _ _ hf; injection hf with h; cases h; rfl
        | cons y r ihy =>
          intro okB appB anB erB hf
          unfold foldStepIdx at hf
          dsimp only at hf
          cases hev' : Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation i0 with
          | true =>
            simp only [hev', ↓reduceIte, StepResult.bind] at hf
            exact ihy _ _ _ _ _ _ _ _ hf
          | false =>
            simp only [hev', Bool.false_eq_true, ↓reduceIte] at hf
            cases hsub' : evalFuel reg k
                ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
                  (ctx.instanceLocation.pushIndex i0)) uiS y with
            | err _ => rw [hsub'] at hf; cases hf
            | outOfFuel => rw [hsub'] at hf; cases hf
            | ok res =>
              rw [hsub'] at hf; simp only [StepResult.map, StepResult.bind] at hf
              cases hv' : res.valid with
              | false => simp only [hv', Bool.false_eq_true, ↓reduceIte] at hf; exact ihy _ _ _ _ _ _ _ _ hf
              | true => simp only [hv', ↓reduceIte] at hf; exact ihy _ _ _ _ _ _ _ _ hf
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev' : (evalTableNode nodes maxRank maxRank uiTn x false).1 = false := hval.symm
        simp only [hev', Bool.false_and, Bool.and_false]
        rcases ih (idx + 1) false true an0 (er0 ++ out.errors) hallRest hagRest hirr with
          ⟨ok1, app1, an1, er1, hfold, hok1, hirr1, _⟩
        have ha1 := hAppStaysTrue _ _ _ _ _ _ _ _ _ hfold
        exact ⟨ok1, app1, an1, er1, hfold, by simp [hok1], hirr1, fun hf => by rw [ha1] at hf; cases hf⟩
      | true =>
        rw [hv] at hval
        have hev' : (evalTableNode nodes maxRank maxRank uiTn x false).1 = true := hval.symm
        simp only [hev', Bool.true_and]
        rcases ih (idx + 1) ok0 true (an0 ++ out.annotations) er0 hallRest hagRest hirrApp with
          ⟨ok1, app1, an1, er1, hfold, hok1, hirr1, _⟩
        have ha1 := hAppStaysTrue _ _ _ _ _ _ _ _ _ hfold
        exact ⟨ok1, app1, an1, er1, hfold, hok1, hirr1, fun hf => by rw [ha1] at hf; cases hf⟩

private theorem foldStep_unevalProps_table {reg : Registry} {k : Nat} {ctx : EvalCtx}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {upS : Schema} {upTn : TableNode} {priorAnnots : List Annotation} {track : LocalTrack}
    {fs : List (String × Value)}
    (hall : ∀ kv ∈ fs,
      ∃ out,
        evalFuel reg k ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc
          (ctx.instanceLocation.push kv.1)) upS kv.2 = .ok out ∧
        out.valid = (evalTableNode nodes maxRank maxRank upTn kv.2 false).1) :
    ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
      (∀ kv ∈ fs, track.isPropEval kv.1 = Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation kv.1) →
      (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
      ∃ ok1 ks1 an1 er1,
        foldStep (fun (ok, ks, an, er) (pk, val) =>
          if Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation pk then .ok (ok, ks, an, er)
          else
            let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc
              (ctx.instanceLocation.push pk)
            (evalFuel reg k subCtx upS val).map fun res =>
              if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er)
              else (false, ks ++ [pk], an, er ++ res.errors)) (ok0, ks0, an0, er0) fs =
          .ok (ok1, ks1, an1, er1) ∧
        ok1 = (ok0 && evalTableUnevalProps nodes maxRank inPlaceFuel upTn track fs) ∧
        (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) ∧
        (∀ p, ks1.any (· == p) =
          (ks0.any (· == p) || fs.any (fun kv => kv.1 == p && !Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation kv.1))) := by
  induction fs with
  | nil =>
    intro ok0 ks0 an0 er0 _ hirr
    rw [evalTableUnevalProps.eq_def]
    exact ⟨ok0, ks0, an0, er0, rfl, by simp, hirr, by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨pk, val⟩
    intro ok0 ks0 an0 er0 hag hirr
    rw [evalTableUnevalProps.eq_def]
    dsimp only
    have hrest := ih (fun kv' hkv' => hall kv' (List.mem_cons_of_mem _ hkv'))
    have hag0 := hag (pk, val) List.mem_cons_self
    have hagRest := fun kv' hkv' => hag kv' (List.mem_cons_of_mem _ hkv')
    simp only [foldStep, hag0]
    cases hev : Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation pk with
    | true =>
      simp only [hev, ↓reduceIte, Bool.cond_true, Bool.true_and, StepResult.bind, List.any_cons,
        Bool.not_true, Bool.and_false, Bool.false_or]
      exact hrest ok0 ks0 an0 er0 hagRest hirr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      rcases hall (pk, val) List.mem_cons_self with ⟨out, hout, hval⟩
      simp only [hout, StepResult.map, StepResult.bind]
      have hirrOut : ∀ p, Annotation.isPropEvaluatedAt out.annotations ctx.instanceLocation p = false :=
        isPropEvaluatedAt_of_child_eval rfl hout
      have hirrApp : ∀ p, Annotation.isPropEvaluatedAt (an0 ++ out.annotations) ctx.instanceLocation p = false :=
        fun p => by rw [Annotation.isPropEvaluatedAt_append, hirr p, hirrOut p]; rfl
      cases hv : out.valid with
      | false =>
        rw [hv] at hval
        have hev' : (evalTableNode nodes maxRank maxRank upTn val false).1 = false := hval.symm
        simp only [hev', Bool.false_and, Bool.and_false]
        rcases hrest false (ks0 ++ [pk]) an0 (er0 ++ out.errors) hagRest hirr with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, hks1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, by simp [hok1], hirr1, fun p => ?_⟩
        rw [hks1 p]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          hev, Bool.not_false, Bool.and_true]; ac_rfl
      | true =>
        rw [hv] at hval
        have hev' : (evalTableNode nodes maxRank maxRank upTn val false).1 = true := hval.symm
        simp only [hev', Bool.true_and]
        rcases hrest ok0 (ks0 ++ [pk]) (an0 ++ out.annotations) er0 hagRest hirrApp with
          ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, hks1⟩
        refine ⟨ok1, ks1, an1, er1, hfold, hok1, hirr1, fun p => ?_⟩
        rw [hks1 p]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          hev, Bool.not_false, Bool.and_true]; ac_rfl

/-! #### 7.4 Validation, Logical & Object-Fields Step Helpers + Master Soundness Theorem -/

private theorem lookupField_isSome_of_mem {fs : List (String × Value)} {kv : String × Value}
    (hmem : kv ∈ fs) : (Value.lookupField fs kv.1).isSome = true := by
  induction fs with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold Value.lookupField
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp
    · cases hbeq : (k' == kv.1) with
      | true => simp
      | false => exact ih hm

private theorem evalValidation_table_eq (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    let okUniv :=
      if !vocabs.validation then true
      else
        (if o.«type».isSome then checkTypeMask (match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts) v else true) &&
        optBool (o.«enum».map compileEnum) (fun ce => checkCompiledEnum ce v) &&
        optBool o.«const» (fun c => checkConstB c v)
    let okSpec :=
      match v with
      | .obj fs =>
        let useMap := (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4
        let fieldMap? := if useMap then some (Value.buildFirstFieldMap fs) else none
        (if !vocabs.validation then true
         else optBool o.maxProperties (fun k => decide (fs.length ≤ k)) && optBool o.minProperties (fun k => decide (fs.length ≥ k))) &&
        (if !vocabs.validation then true
         else optBool o.required (fun req => checkReqList fs fieldMap? req) &&
              optBool o.dependentRequired (fun deps => checkDepReqList fs fieldMap? deps))
      | .arr xs =>
        if !vocabs.validation then true
        else optBool o.maxItems (fun k => decide (xs.length ≤ k)) &&
             optBool o.minItems (fun k => decide (xs.length ≥ k)) &&
             (if o.uniqueItems == some true then Value.allUniqueFast xs else true)
      | .num n =>
        if !vocabs.validation then true
        else checkNumBounds o.multipleOf o.maximum o.exclusiveMaximum o.minimum o.exclusiveMinimum n
      | .str s =>
        if !vocabs.validation then true
        else checkStrChecks o.minLength o.maxLength (o.pattern.map compileRegex) s
      | .null | .bool _ => true
    (okUniv && okSpec) = evalValidationB vocabs o v := by
  dsimp only
  rw [← evalValidationFast_eq]
  unfold evalValidationFast
  cases hv : vocabs.validation with
  | false =>
    cases v <;> simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hType :
        (if o.«type».isSome then checkTypeMask (match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts) v else true) =
        optBool o.«type» (fun ts => checkTypeB ts v) := by
      cases o.«type» with
      | none => rfl
      | some ts => simp [optBool, checkTypeMask_compileTypeMask]
    have hEnum :
        optBool (o.«enum».map compileEnum) (fun ce => checkCompiledEnum ce v) =
        optBool o.«enum» (fun es => checkEnumB es v) := by
      cases o.«enum» with
      | none => rfl
      | some es => simp [optBool, checkCompiledEnum_compileEnum]
    rw [hType, hEnum]
    cases v with
    | null | bool _ => simp [Bool.and_assoc]
    | num n => simp [checkNumBounds, Bool.and_assoc]
    | str s =>
      dsimp only
      have hPat : optBool (o.pattern.map compileRegex) (fun r? => matchCompiledRegex r? s) =
          optBool o.pattern (fun p => Regex.test p s) := by
        cases o.pattern with
        | none => rfl
        | some p => simp [optBool, matchCompiledRegex_eq_test]
      simp only [checkStrChecks, checkStrLenBounds_eq, hPat]
      cases (optBool o.«type» (fun ts => checkTypeB ts (.str s)) &&
             optBool o.«enum» (fun es => checkEnumB es (.str s)) &&
             optBool o.«const» (fun c => checkConstB c (.str s))) <;>
        simp [Bool.and_assoc, Bool.and_left_comm]
    | arr xs =>
      dsimp only
      have hUniq : (if (o.uniqueItems == some true) = true then Value.allUniqueFast xs else true) =
          optBool o.uniqueItems (fun u => if u then Value.allUnique xs else true) := by
        cases o.uniqueItems with
        | none => rfl
        | some u => cases u <;> simp [optBool, Value.allUniqueFast_eq_allUnique]
      rw [hUniq]
      simp [Bool.and_assoc]
    | obj fs =>
      dsimp only
      let useMap := (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4
      have hReq : optBool o.required (fun req => checkReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) req) =
          optBool o.required (fun req => req.all fun k => (Value.lookupField fs k).isSome) := by
        cases o.required with
        | none => rfl
        | some req =>
          simp only [optBool, checkReqList_eq]
          congr 1; funext k; rw [lookupFieldAdaptive_eq]
      have hDep : optBool o.dependentRequired (fun deps => checkDepReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) deps) =
          optBool o.dependentRequired (fun deps => deps.all fun (k, reqs) =>
            if (Value.lookupField fs k).isSome then reqs.all fun r => (Value.lookupField fs r).isSome else true) := by
        cases o.dependentRequired with
        | none => rfl
        | some deps =>
          simp only [optBool, checkDepReqList_eq]
          congr 1; funext ⟨dk, reqs⟩
          rw [lookupFieldAdaptive_eq]
          split
          · congr 1; funext r; rw [lookupFieldAdaptive_eq]
          · rfl
      rw [hReq, hDep]
      simp [Bool.and_assoc]

private theorem evalLogical_steps_table {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {allOf' anyOf' oneOf' : Option (List TableNode)}
    {not' if' then' else' : Option TableNode}
    {v : Value} {trackHere : Bool}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hAll : (o.allOf = none ∧ allOf' = none) ∨
      ∃ ss tns, o.allOf = some ss ∧ allOf' = some tns ∧
        PairwiseRelIdx (fun idx s tn => ∃ out,
          evalFuel reg k (ctx.enterSubschema reg ["allOf", toString idx] s) s v = .ok out ∧
          out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).1 ∧
          (trackHere = true → out.valid = true →
            (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns)
    (hAny : (o.anyOf = none ∧ anyOf' = none) ∨
      ∃ ss tns, o.anyOf = some ss ∧ anyOf' = some tns ∧
        PairwiseRelIdx (fun idx s tn => ∃ out,
          evalFuel reg k (ctx.enterSubschema reg ["anyOf", toString idx] s) s v = .ok out ∧
          out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).1 ∧
          (trackHere = true → out.valid = true →
            (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns)
    (hOne : (o.oneOf = none ∧ oneOf' = none) ∨
      ∃ ss tns, o.oneOf = some ss ∧ oneOf' = some tns ∧
        PairwiseRelIdx (fun idx s tn => ∃ out,
          evalFuel reg k (ctx.enterSubschema reg ["oneOf", toString idx] s) s v = .ok out ∧
          out.valid = (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).1 ∧
          (trackHere = true → out.valid = true →
            (evalTableNode nodes maxRank inPlaceFuel tn v trackHere).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns)
    (hNot : (o.«not» = none ∧ not' = none) ∨
      ∃ ns nt, o.«not» = some ns ∧ not' = some nt ∧
        ∃ out, evalFuel reg k (ctx.enterSubschema reg ["not"] ns) ns v = .ok out ∧
          out.valid = (evalTableNode nodes maxRank inPlaceFuel nt v false).1)
    (hIf : (o.«if» = none ∧ if' = none) ∨
      ∃ iS iT, o.«if» = some iS ∧ if' = some iT ∧
        (∃ out, evalFuel reg k (ctx.enterSubschema reg ["if"] iS) iS v = .ok out ∧
          out.valid = (evalTableNode nodes maxRank inPlaceFuel iT v trackHere).1 ∧
          (trackHere = true → out.valid = true →
            (evalTableNode nodes maxRank inPlaceFuel iT v trackHere).2.agrees v out.annotations ctx.instanceLocation)) ∧
        ((o.«then» = none ∧ then' = none) ∨
          ∃ tS tT, o.«then» = some tS ∧ then' = some tT ∧
            ∃ out, evalFuel reg k (ctx.enterSubschema reg ["then"] tS) tS v = .ok out ∧
              out.valid = (evalTableNode nodes maxRank inPlaceFuel tT v trackHere).1 ∧
              (trackHere = true → out.valid = true →
                (evalTableNode nodes maxRank inPlaceFuel tT v trackHere).2.agrees v out.annotations ctx.instanceLocation)) ∧
        ((o.«else» = none ∧ else' = none) ∨
          ∃ eS eT, o.«else» = some eS ∧ else' = some eT ∧
            ∃ out, evalFuel reg k (ctx.enterSubschema reg ["else"] eS) eS v = .ok out ∧
              out.valid = (evalTableNode nodes maxRank inPlaceFuel eT v trackHere).1 ∧
              (trackHere = true → out.valid = true →
                (evalTableNode nodes maxRank inPlaceFuel eT v trackHere).2.agrees v out.annotations ctx.instanceLocation)))
    (a2 : ObjAcc) (tr1 : LocalTrack)
    (hag1 : trackHere = true → a2.valid = true → tr1.agrees v a2.annots ctx.instanceLocation) :
    let ifThenElse' := if'.map fun iS => (iS, then', else')
    let res := evalTableLogical nodes maxRank inPlaceFuel allOf' anyOf' oneOf' not' ifThenElse' v trackHere tr1
    ∃ a3 a4 a5 a6 a7,
      evalAllOfStep reg (evalFuel reg k) ctx o v a2 = .ok a3 ∧
      evalAnyOfStep reg (evalFuel reg k) ctx o v a3 = .ok a4 ∧
      evalOneOfStep reg (evalFuel reg k) ctx o v a4 = .ok a5 ∧
      evalNotStep reg (evalFuel reg k) ctx o v a5 = .ok a6 ∧
      evalIfThenElseStep reg (evalFuel reg k) ctx o v a6 = .ok a7 ∧
      a7.valid = (a2.valid && res.1) ∧
      (trackHere = true → a7.valid = true → res.2.agrees v a7.annots ctx.instanceLocation) := by
  dsimp only
  rw [evalTableLogical.eq_def]
  dsimp only
  -- Step 3: allOf
  have hS3 : ∃ a3, evalAllOfStep reg (evalFuel reg k) ctx o v a2 = .ok a3 ∧
      let r1 := match allOf' with | none => (true, tr1) | some subs => evalTableAllOf nodes maxRank inPlaceFuel subs v trackHere tr1
      a3.valid = (a2.valid && r1.1) ∧
      (trackHere = true → a3.valid = true → r1.2.agrees v a3.annots ctx.instanceLocation) := by
    unfold evalAllOfStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hAll with ⟨hnone, hnone'⟩ | ⟨ss, tns, hss, htns, hpw⟩
    · rw [hnone, hnone']; exact ⟨a2, rfl, by simp, fun hnt hv => hag1 hnt hv⟩
    · rw [hss, htns]; dsimp only
      rcases foldStep_allOf_table hpw true a2.annots [] [] tr1 with ⟨ok1, an1, er1, hfold, hok1, hag'⟩
      simp only [Bool.true_and] at hok1
      rw [hfold]; simp only [StepResult.map]
      cases ok1 with
      | false =>
        refine ⟨_, rfl, by simp [ObjAcc.addError, ← hok1], fun _ hv => ?_⟩
        simp [ObjAcc.addError] at hv
      | true =>
        refine ⟨_, rfl, by simp [ObjAcc.addAnnots, ← hok1], fun hnt hv => ?_⟩
        simp only [ObjAcc.addAnnots] at hv ⊢
        exact hag' hnt (by simpa using hag1 hnt hv) rfl
  rcases hS3 with ⟨a3, ha3, hv3, hag3⟩
  let r1 := match allOf' with | none => (true, tr1) | some subs => evalTableAllOf nodes maxRank inPlaceFuel subs v trackHere tr1
  -- Step 4: anyOf
  have hS4 : ∃ a4, evalAnyOfStep reg (evalFuel reg k) ctx o v a3 = .ok a4 ∧
      let r2 := match anyOf' with | none => (true, r1.2) | some subs => evalTableAnyOf nodes maxRank inPlaceFuel subs v trackHere false r1.2
      a4.valid = (a3.valid && r2.1) ∧
      (trackHere = true → a4.valid = true → r2.2.agrees v a4.annots ctx.instanceLocation) := by
    unfold evalAnyOfStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hAny with ⟨hnone, hnone'⟩ | ⟨ss, tns, hss, htns, hpw⟩
    · rw [hnone, hnone']; exact ⟨a3, rfl, by simp, fun hnt hv => hag3 hnt hv⟩
    · rw [hss, htns]; dsimp only
      rcases foldStep_anyOf_table hpw false a3.annots [] [] r1.2 with ⟨ok1, an1, er1, hfold, hok1, hag'⟩
      rw [hfold]; simp only [StepResult.map]
      cases ok1 with
      | false =>
        refine ⟨_, rfl, by simp [ObjAcc.addError, ← hok1], fun _ hv => ?_⟩
        simp [ObjAcc.addError] at hv
      | true =>
        refine ⟨_, rfl, by simp [ObjAcc.addAnnots, ← hok1], fun hnt hv => ?_⟩
        simp only [ObjAcc.addAnnots] at hv ⊢
        exact hag' hnt (by simpa using hag3 hnt hv) rfl
  rcases hS4 with ⟨a4, ha4, hv4, hag4⟩
  let r2 := match anyOf' with | none => (true, r1.2) | some subs => evalTableAnyOf nodes maxRank inPlaceFuel subs v trackHere false r1.2
  -- Step 5: oneOf
  have hS5 : ∃ a5, evalOneOfStep reg (evalFuel reg k) ctx o v a4 = .ok a5 ∧
      let r3 := match oneOf' with | none => (true, r2.2) | some subs => evalTableOneOf nodes maxRank inPlaceFuel subs v trackHere false r2.2
      a5.valid = (a4.valid && r3.1) ∧
      (trackHere = true → a5.valid = true → r3.2.agrees v a5.annots ctx.instanceLocation) := by
    unfold evalOneOfStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hOne with ⟨hnone, hnone'⟩ | ⟨ss, tns, hss, htns, hpw⟩
    · rw [hnone, hnone']; exact ⟨a4, rfl, by simp, fun hnt hv => hag4 hnt hv⟩
    · rw [hss, htns]; dsimp only
      rcases foldStep_oneOf_table hpw 0 a4.annots [] [] r2.2 (Nat.zero_le 1) with ⟨cnt1, an1, er1, hfold, hok1, hag'⟩
      simp only [Nat.zero_ne_one, decide_false] at hok1 hag'
      rw [hfold]; simp only [StepResult.map]
      cases hc : (cnt1 == 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hc] at hok1
        exact ⟨_, rfl, by simp [ObjAcc.addError, ← hok1], fun _ hv => by simp [ObjAcc.addError] at hv⟩
      | true =>
        have hcnt1 : cnt1 = 1 := beq_iff_eq.mp hc
        simp only [↓reduceIte]
        rw [hc] at hok1
        refine ⟨_, rfl, by simp [ObjAcc.addAnnots, ← hok1], fun hnt hv => ?_⟩
        simp only [ObjAcc.addAnnots] at hv ⊢
        exact hag' hnt (by simpa using hag4 hnt hv) hcnt1
  rcases hS5 with ⟨a5, ha5, hv5, hag5⟩
  let r3 := match oneOf' with | none => (true, r2.2) | some subs => evalTableOneOf nodes maxRank inPlaceFuel subs v trackHere false r2.2
  -- Step 6: not
  let okNot := match not' with | none => true | some sub => !(evalTableNode nodes maxRank inPlaceFuel sub v false).1
  have hS6 : ∃ a6, evalNotStep reg (evalFuel reg k) ctx o v a5 = .ok a6 ∧
      a6.valid = (a5.valid && okNot) ∧
      (trackHere = true → a6.valid = true → r3.2.agrees v a6.annots ctx.instanceLocation) := by
    unfold evalNotStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hNot with ⟨hnone, hnone'⟩ | ⟨ns, nt, hns, hnt', out, hout, hval⟩
    · rw [hnone]; simp only [okNot, hnone']; exact ⟨a5, rfl, by simp, fun hnt hv => hag5 hnt hv⟩
    · rw [hns]; simp only [okNot, hnt']
      rw [hout]; simp only [StepResult.map]
      cases hv : out.valid with
      | true =>
        rw [hv] at hval
        exact ⟨_, rfl, by simp [ObjAcc.addError, ← hval], fun _ h => by simp [ObjAcc.addError] at h⟩
      | false =>
        rw [hv] at hval
        exact ⟨_, rfl, by simp [← hval], fun hnt h => hag5 hnt h⟩
  rcases hS6 with ⟨a6, ha6, hv6, hag6⟩
  -- Step 7: if/then/else
  let r4 :=
    match if'.map fun iS => (iS, then', else') with
    | none => (true, r3.2)
    | some (ifS, then?, else?) =>
      let (okIf, trIf) := evalTableNode nodes maxRank inPlaceFuel ifS v trackHere
      bif okIf then
        let tr4 := if trackHere then r3.2.merge trIf else r3.2
        match then? with
        | none => (true, tr4)
        | some t =>
          let (okT, trT) := evalTableNode nodes maxRank inPlaceFuel t v trackHere
          bif okT then (true, if trackHere then tr4.merge trT else tr4) else (false, LocalTrack.empty)
      else
        match else? with
        | none => (true, r3.2)
        | some e =>
          let (okE, trE) := evalTableNode nodes maxRank inPlaceFuel e v trackHere
          bif okE then (true, if trackHere then r3.2.merge trE else r3.2) else (false, LocalTrack.empty)
  have hS7 : ∃ a7, evalIfThenElseStep reg (evalFuel reg k) ctx o v a6 = .ok a7 ∧
      a7.valid = (a6.valid && r4.1) ∧
      (trackHere = true → a7.valid = true → r4.2.agrees v a7.annots ctx.instanceLocation) := by
    unfold evalIfThenElseStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hIf with ⟨hnone, hnone'⟩ | ⟨iS, iT, hiS, hiT, ⟨outIf, houtIf, hvalIf, htrIf⟩, hThen, hElse⟩
    · rw [hnone]; simp only [r4, hnone', Option.map_none]; exact ⟨a6, rfl, by simp, fun hnt hv => hag6 hnt hv⟩
    · rw [hiS]; simp only [r4, hiT, Option.map_some]
      rw [houtIf]; simp only [StepResult.bind]
      cases hvIf : outIf.valid with
      | true =>
        rw [hvIf] at hvalIf
        have hevIf : (evalTableNode nodes maxRank inPlaceFuel iT v trackHere).1 = true := hvalIf.symm
        simp only [hevIf, ↓reduceIte, Bool.cond_true]
        let a6' := a6.addAnnots outIf.annotations
        let tr4 := if trackHere then r3.2.merge (evalTableNode nodes maxRank inPlaceFuel iT v trackHere).2 else r3.2
        have hag6' : trackHere = true → a6.valid = true → tr4.agrees v a6'.annots ctx.instanceLocation := by
          intro hnt hv6'
          have hnt' := hnt; subst hnt'
          exact LocalTrack.agrees_merge (hag6 rfl hv6') (htrIf rfl hvIf)
        rcases hThen with ⟨hnone, hnone'⟩ | ⟨tS, tT, htS, htT, outT, houtT, hvalT, htrT⟩
        · rw [hnone, hnone']; dsimp only
          exact ⟨a6', rfl, by simp [a6', ObjAcc.addAnnots], fun hnt hv => hag6' hnt hv⟩
        · rw [htS, htT]; dsimp only
          rw [houtT]; simp only [StepResult.map]
          cases hvT : outT.valid with
          | false =>
            rw [hvT] at hvalT
            have hevT : (evalTableNode nodes maxRank inPlaceFuel tT v trackHere).1 = false := hvalT.symm
            exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, hvT, hevT], fun _ h => by simp [ObjAcc.mergeOutcome, hvT] at h⟩
          | true =>
            rw [hvT] at hvalT
            have hevT : (evalTableNode nodes maxRank inPlaceFuel tT v trackHere).1 = true := hvalT.symm
            refine ⟨_, rfl, by simp [ObjAcc.mergeOutcome, ObjAcc.addAnnots, hvT, hevT], fun hnt h => ?_⟩
            simp only [ObjAcc.mergeOutcome, hvT, ↓reduceIte] at h ⊢
            simp only [hevT, Bool.cond_true]
            have hnt' := hnt; subst hnt'
            exact LocalTrack.agrees_merge (hag6' rfl h) (htrT rfl hvT)
      | false =>
        rw [hvIf] at hvalIf
        have hevIf : (evalTableNode nodes maxRank inPlaceFuel iT v trackHere).1 = false := hvalIf.symm
        simp only [hevIf, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        rcases hElse with ⟨hnone, hnone'⟩ | ⟨eS, eT, heS, heT, outE, houtE, hvalE, htrE⟩
        · rw [hnone, hnone']; dsimp only
          exact ⟨a6, rfl, by simp, fun hnt hv => hag6 hnt hv⟩
        · rw [heS, heT]; dsimp only
          rw [houtE]; simp only [StepResult.map]
          cases hvE : outE.valid with
          | false =>
            rw [hvE] at hvalE
            have hevE : (evalTableNode nodes maxRank inPlaceFuel eT v trackHere).1 = false := hvalE.symm
            exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, hvE, hevE], fun _ h => by simp [ObjAcc.mergeOutcome, hvE] at h⟩
          | true =>
            rw [hvE] at hvalE
            have hevE : (evalTableNode nodes maxRank inPlaceFuel eT v trackHere).1 = true := hvalE.symm
            refine ⟨_, rfl, by simp [ObjAcc.mergeOutcome, hvE, hevE], fun hnt h => ?_⟩
            simp only [ObjAcc.mergeOutcome, hvE, ↓reduceIte] at h ⊢
            simp only [hevE, Bool.cond_true]
            have hnt' := hnt; subst hnt'
            exact LocalTrack.agrees_merge (hag6 rfl h) (htrE rfl hvE)
  rcases hS7 with ⟨a7, ha7, hv7, hag7⟩
  refine ⟨a3, a4, a5, a6, a7, ha3, ha4, ha5, ha6, ha7, ?_, ?_⟩
  · change a7.valid = (a2.valid && (bif !r1.1 then (false, LocalTrack.empty) else bif !r2.1 then (false, LocalTrack.empty) else bif !r3.1 then (false, LocalTrack.empty) else bif !okNot then (false, LocalTrack.empty) else r4).1)
    rw [hv7, hv6, hv5, hv4, hv3]
    cases a2.valid <;> cases r1.1 <;> cases r2.1 <;> cases r3.1 <;> cases okNot <;> simp
  · intro hnt hv7'
    change (bif !r1.1 then (false, LocalTrack.empty) else bif !r2.1 then (false, LocalTrack.empty) else bif !r3.1 then (false, LocalTrack.empty) else bif !okNot then (false, LocalTrack.empty) else r4).2.agrees v a7.annots ctx.instanceLocation
    have h4 : okNot = true := by rw [hv7, hv6] at hv7'; simp only [Bool.and_eq_true] at hv7'; exact hv7'.1.2
    have h3 : r3.1 = true := by rw [hv7, hv6, hv5] at hv7'; simp only [Bool.and_eq_true] at hv7'; exact hv7'.1.1.2
    have h2 : r2.1 = true := by rw [hv7, hv6, hv5, hv4] at hv7'; simp only [Bool.and_eq_true] at hv7'; exact hv7'.1.1.1.2
    have h1 : r1.1 = true := by rw [hv7, hv6, hv5, hv4, hv3] at hv7'; simp only [Bool.and_eq_true] at hv7'; exact hv7'.1.1.1.1.2
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.cond_false]
    exact hag7 hnt hv7'

private theorem evalObjFields_steps_table {reg : Registry} {k : Nat} {ctx : EvalCtx} {o : SchemaObj}
    {nodes : Array TableNode} {maxRank inPlaceFuel : Nat}
    {fs : List (String × Value)} {trackHere : Bool}
    {patProps' : Option (List (String × TableNode))}
    {addProps' : Option TableNode}
    {pn' : Option TableNode}
    (happ : ctx.spec.vocabularies.applicator = true)
    (hPat : (o.patternProperties = none ∧ patProps' = none) ∨
      ∃ pps ppsT, o.patternProperties = some pps ∧ patProps' = some ppsT ∧
        PairwiseRel (fun p q => p.1 = q.1 ∧
          ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
            ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc
              (ctx.instanceLocation.push kv.1)) p.2 kv.2 = .ok out ∧
              out.valid = (evalTableNode nodes maxRank maxRank q.2 kv.2 false).1) pps ppsT)
    (hAdd : (o.additionalProperties = none ∧ addProps' = none) ∨
      ∃ addS addT, o.additionalProperties = some addS ∧ addProps' = some addT ∧
        ∀ kv ∈ fs,
          ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
            (ctx.instanceLocation.push kv.1)) addS kv.2 = .ok out ∧
            out.valid = (evalTableNode nodes maxRank maxRank addT kv.2 false).1)
    (hPn : (o.propertyNames = none ∧ pn' = none) ∨
      ∃ pnS pnT, o.propertyNames = some pnS ∧ pn' = some pnT ∧
        ∀ kv ∈ fs,
          ∃ out, evalFuel reg k (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str kv.1) = .ok out ∧
            out.valid = (evalTableNode nodes maxRank maxRank pnT (.str kv.1) false).1)
    (a12 : ObjAcc) (trP : LocalTrack)
    (hagP : trackHere = true → a12.valid = true → trP.agrees (.obj fs) a12.annots ctx.instanceLocation)
    (hPropCov : a12.valid = true → ∀ kv ∈ fs,
      (o.properties.getD []).any (fun (pk, _) => pk == kv.1) = true →
      Annotation.isPropEvaluatedAt a12.annots ctx.instanceLocation kv.1 = true) :
    let patCompiled := (patProps'.getD []).map fun p => (compileRegex p.1, p.2)
    let addCompiled := addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)
    let hasScan := !patCompiled.isEmpty || addCompiled.isSome || pn'.isSome
    let res := if hasScan then evalTableObjFields nodes maxRank inPlaceFuel patCompiled addCompiled pn' fs trackHere trP else (true, trP)
    ∃ a13 a14 a15,
      evalPatternPropertiesStep reg (evalFuel reg k) ctx o (.obj fs) a12 = .ok a13 ∧
      evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o (.obj fs) a13 = .ok a14 ∧
      evalPropertyNamesStep reg (evalFuel reg k) ctx o (.obj fs) a14 = .ok a15 ∧
      a15.valid = (a12.valid && res.1) ∧
      (trackHere = true → a15.valid = true → res.2.agrees (.obj fs) a15.annots ctx.instanceLocation) := by
  dsimp only
  let patListT := patProps'.getD []
  let patCompiled := patListT.map fun p => (compileRegex p.1, p.2)
  let addCompiled := addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)
  -- Helper: regex match equivalence between o.patternProperties and patListT
  have hPatAnyEq : ∀ key : String,
      (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat key) =
      patListT.any (fun (pat, _) => Regex.test pat key) := by
    intro key
    rcases hPat with ⟨h1, h2⟩ | ⟨pps, ppsT, h1, h2, hpw⟩
    · simp [patListT, h1, h2]
    · simp only [patListT, h1, h2, Option.getD_some]
      clear h1 h2
      induction hpw with
      | nil => rfl
      | @cons p q _ _ hh _ ih =>
        rcases p with ⟨p1, _⟩; rcases q with ⟨q1, _⟩
        have h1 : p1 = q1 := hh.1
        subst h1
        simp only [List.any_cons]
        rw [ih]
  -- Step 13: patternProperties
  have hS13 : ∃ a13, evalPatternPropertiesStep reg (evalFuel reg k) ctx o (.obj fs) a12 = .ok a13 ∧
      a13.valid = (a12.valid &&
        patListT.all fun (pat, sub) => fs.all fun kv =>
          if Regex.test pat kv.1 then (evalTableNode nodes maxRank maxRank sub kv.2 false).1 else true) ∧
      (a13.valid = true → ∀ kv ∈ fs,
        Annotation.isPropEvaluatedAt a13.annots ctx.instanceLocation kv.1 =
          (Annotation.isPropEvaluatedAt a12.annots ctx.instanceLocation kv.1 ||
           patListT.any (fun (pat, _) => Regex.test pat kv.1))) := by
    unfold evalPatternPropertiesStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hPat with ⟨hnone, hnone'⟩ | ⟨pps, ppsT, hpps, hppsT, hpw⟩
    · rw [hnone]; simp [patListT, hnone']
    · rw [hpps]; dsimp only
      -- Match pairwise pps and ppsT into a single function `g`
      have hPatStep : ∀ {ps : List (String × Schema)} {qs : List (String × TableNode)},
          PairwiseRel (fun p q => p.1 = q.1 ∧
            ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
              ∃ out, evalFuel reg k ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc
                (ctx.instanceLocation.push kv.1)) p.2 kv.2 = .ok out ∧
                out.valid = (evalTableNode nodes maxRank maxRank q.2 kv.2 false).1) ps qs →
          ∀ (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
            (∀ p, Annotation.isPropEvaluatedAt an0 ctx.instanceLocation p = false) →
            ∃ ok1 ks1 an1 er1,
              foldStep (fun state (pat, sub) =>
                foldStep (fun (ok1, ks1, an1, er1) (pk, val) =>
                  if Regex.test pat pk then
                    let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
                      (ctx.instanceLocation.push pk)
                    (evalFuel reg k subCtx sub val).map fun res =>
                      let ks2 := if ks1.contains pk then ks1 else ks1 ++ [pk]
                      if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
                      else (false, ks2, an1, er1 ++ res.errors)
                  else .ok (ok1, ks1, an1, er1)) state fs) (ok0, ks0, an0, er0) ps = .ok (ok1, ks1, an1, er1) ∧
              ok1 = (ok0 && qs.all fun (pat, sub) => fs.all fun kv =>
                if Regex.test pat kv.1 then (evalTableNode nodes maxRank maxRank sub kv.2 false).1 else true) ∧
              (∀ p, ks1.any (· == p) =
                (ks0.any (· == p) || qs.any (fun (pat, _) => fs.any (fun kv => kv.1 == p && Regex.test pat kv.1)))) ∧
              (∀ p, Annotation.isPropEvaluatedAt an1 ctx.instanceLocation p = false) := by
        intro ps qs hp
        induction hp with
        | nil => intro ok0 ks0 an0 er0 hirr; exact ⟨ok0, ks0, an0, er0, rfl, by simp, by simp, hirr⟩
        | @cons p q rS rT hh _ ihr =>
          rcases p with ⟨pat, sub⟩
          rcases q with ⟨patT, subT⟩
          rcases hh with ⟨hpeq, hsub⟩
          subst hpeq
          intro ok0 ks0 an0 er0 hirr
          simp only [foldStep]
          rcases foldStep_patProps_inner (g := fun _ val => (evalTableNode nodes maxRank maxRank subT val false).1) hsub ok0 ks0 an0 er0 hirr with
            ⟨okM, ksM, anM, erM, hinner, hokM, hksM, hirrM⟩
          rw [hinner]; simp only [StepResult.bind]
          rcases ihr okM ksM anM erM hirrM with ⟨ok1, ks1, an1, er1, houter, hok1, hks1, hirr1⟩
          refine ⟨ok1, ks1, an1, er1, houter, ?_, fun prop => ?_, hirr1⟩
          · rw [hok1, hokM, List.all_cons]; simp [Bool.and_assoc]
          · rw [hks1 prop, hksM prop, List.any_cons]; ac_rfl
      rcases hPatStep hpw true [] [] [] (fun _ => rfl) with ⟨okP, ksP, anP, erP, hfold, hokP, hksP, hirrP⟩
      simp only [Bool.true_and, List.any_nil, Bool.false_or] at hokP hksP
      rw [hfold]; simp only [StepResult.map]
      simp only [patListT, hppsT, Option.getD_some]
      cases okP with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_, fun h => by cases h⟩
        rw [← hokP]; simp
      | true =>
        simp only [↓reduceIte]
        refine ⟨_, rfl, ?_, fun _ kv hkv => ?_⟩
        · rw [← hokP]; simp [ObjAcc.addAnnots]
        · simp only [ObjAcc.addAnnots, Annotation.isPropEvaluatedAt_append, hirrP, Bool.or_false,
            isPropEvaluatedAt_kwArr _ _ "patternProperties" (Or.inr (Or.inl rfl)), hksP]
          congr 1
          have heqAny : ppsT.any (fun (pat, _) => fs.any fun kv' => kv'.1 == kv.1 && Regex.test pat kv'.1) =
              ppsT.any (fun (pat, _) => Regex.test pat kv.1) := by
            clear hpw hppsT hfold hokP hksP hirrP
            induction ppsT with
            | nil => rfl
            | cons q rs ihr =>
              rcases q with ⟨pat, _⟩
              simp only [List.any_cons]
              rw [ihr]
              congr 1
              cases hre : Regex.test pat kv.1 with
              | true =>
                exact List.any_eq_true.mpr ⟨kv, hkv, by simp [hre]⟩
              | false =>
                exact List.any_eq_false.mpr fun kv' _ => by
                  cases hbeq : (kv'.1 == kv.1) with
                  | false => simp
                  | true =>
                    have hk := beq_iff_eq.mp hbeq
                    simp [hk, hre]
          exact heqAny
  rcases hS13 with ⟨a13, ha13, hv13, hcov13⟩
  -- Step 14: additionalProperties
  have hS14 : ∃ a14, evalAdditionalPropertiesStep reg (evalFuel reg k) ctx o (.obj fs) a13 = .ok a14 ∧
      a14.valid = (a13.valid &&
        match addCompiled with
        | none => true
        | some (propSet, addS) =>
          fs.all fun kv =>
            if propSet.contains kv.1 || patListT.any (fun (pat, _) => Regex.test pat kv.1) then true
            else (evalTableNode nodes maxRank maxRank addS kv.2 false).1) ∧
      (a14.valid = true →
        match addCompiled with
        | some _ => ∀ kv ∈ fs, Annotation.isPropEvaluatedAt a14.annots ctx.instanceLocation kv.1 = true
        | none => ∀ kv ∈ fs, Annotation.isPropEvaluatedAt a14.annots ctx.instanceLocation kv.1 =
            Annotation.isPropEvaluatedAt a13.annots ctx.instanceLocation kv.1) := by
    unfold evalAdditionalPropertiesStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hAdd with ⟨hnone, hnone'⟩ | ⟨addS, addT, haddS, haddT, haddFn⟩
    · rw [hnone]; simp [addCompiled, hnone']
    · rw [haddS]; dsimp only
      let isCov0 (key : String) : Bool :=
        (o.properties.getD []).any (fun (pk, _) => pk == key) ||
        (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat key)
      have hCovEq : ∀ key : String, isCov0 key =
          ((buildKeySet ((o.properties.getD []).map Prod.fst)).contains key ||
           patListT.any (fun (pat, _) => Regex.test pat key)) := by
        intro key
        simp only [isCov0, buildKeySet_map_fst_eq, hPatAnyEq]
      rcases foldStep_addProps_spec (isCov := isCov0) (g := fun val => (evalTableNode nodes maxRank maxRank addT val false).1)
          (fun kv hkv _ => haddFn kv hkv) true [] [] [] (fun _ => rfl) with
        ⟨okA, ksA, anA, erA, hfold, hokA, hksA, hirrA⟩
      simp only [Bool.true_and, List.any_nil, Bool.false_or] at hokA hksA
      rw [hfold]; simp only [StepResult.map]
      simp only [addCompiled, haddT, Option.map_some]
      have hAllEq :
          (fs.all fun kv =>
            if ((buildKeySet ((o.properties.getD []).map Prod.fst)).contains kv.1 ||
                patListT.any fun (pat, _) => Regex.test pat kv.1) = true then true
            else (evalTableNode nodes maxRank maxRank addT kv.2 false).1) =
          (fs.all fun kv =>
            if isCov0 kv.1 = true then true
            else (evalTableNode nodes maxRank maxRank addT kv.2 false).1) := by
        congr 1; funext kv; rw [← hCovEq kv.1]
      cases okA with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_, fun h => by cases h⟩
        rw [hAllEq, ← hokA]; simp
      | true =>
        simp only [↓reduceIte]
        refine ⟨_, rfl, ?_, fun hv14 kv hkv => ?_⟩
        · rw [hAllEq, ← hokA]; simp [ObjAcc.addAnnots]
        · simp only [ObjAcc.addAnnots] at hv14 ⊢
          simp only [Annotation.isPropEvaluatedAt_append, hirrA, Bool.or_false,
            isPropEvaluatedAt_kwArr _ _ "additionalProperties" (Or.inr (Or.inr (Or.inl rfl))), hksA]
          have ha12v : a12.valid = true := by rw [hv13] at hv14; exact (Bool.and_eq_true _ _ |>.mp hv14).1
          rw [hcov13 hv14 kv hkv]
          cases hc : isCov0 kv.1 with
          | false =>
            have hany : (fs.any fun kv' => kv'.1 == kv.1 && !isCov0 kv'.1) = true :=
              List.any_eq_true.mpr ⟨kv, hkv, by simp [hc]⟩
            simp [hany]
          | true =>
            simp only [isCov0, Bool.or_eq_true] at hc
            rcases hc with hp | hpat
            · rw [hPropCov ha12v kv hkv hp]; simp
            · rw [hPatAnyEq] at hpat; simp [hpat]
  rcases hS14 with ⟨a14, ha14, hv14, hcov14⟩
  -- Step 15: propertyNames
  have hS15 : ∃ a15, evalPropertyNamesStep reg (evalFuel reg k) ctx o (.obj fs) a14 = .ok a15 ∧
      a15.valid = (a14.valid &&
        fs.all fun kv => match (generalizing := false) pn' with | none => true | some pnS => (evalTableNode nodes maxRank maxRank pnS (.str kv.1) false).1) ∧
      (a15.valid = true → a15.annots = a14.annots) := by
    unfold evalPropertyNamesStep
    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hPn with ⟨hnone, hnone'⟩ | ⟨pnS, pnT, hpnS, hpnT, hpnFn⟩
    · rw [hnone, hnone']
      have hallT : ∀ (ys : List (String × Value)), ys.all (fun _ => true) = true := fun ys => by
        induction ys with | nil => rfl | cons _ _ ih => exact ih
      exact ⟨a14, rfl, by simp [hallT fs], fun _ => rfl⟩
    · rw [hpnS, hpnT]; dsimp only
      rcases foldStep_propNames_spec (g := fun pk => (evalTableNode nodes maxRank maxRank pnT (.str pk) false).1)
          hpnFn true [] with ⟨okPn, erPn, hfold, hokPn⟩
      simp only [Bool.true_and] at hokPn
      rw [hfold]; simp only [StepResult.map]
      cases okPn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, by rw [← hokPn]; simp, fun h => by cases h⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl, by rw [← hokPn]; simp, fun _ => rfl⟩
  rcases hS15 with ⟨a15, ha15, hv15, hann15⟩
  -- Combine steps 13, 14, 15 and match `if hasScan then evalTableObjFields ... else (true, trP)`!
  refine ⟨a13, a14, a15, ha13, ha14, ha15, ?_, ?_⟩
  · change a15.valid = (a12.valid && (if (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = true then evalTableObjFields nodes maxRank inPlaceFuel patCompiled addCompiled pn' fs trackHere trP else (true, trP)).1)
    by_cases hsc : (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = true
    · simp only [hsc, ↓reduceIte]
      have hspec := (evalTableObjFields_spec nodes maxRank inPlaceFuel patListT addCompiled pn' fs trackHere trP).1
      dsimp only at hspec
      change a15.valid = (a12.valid && (evalTableObjFields nodes maxRank inPlaceFuel (patListT.map fun p => (compileRegex p.1, p.2)) addCompiled pn' fs trackHere trP).1)
      rw [hv15, hv14, hv13, hspec]
      cases a12.valid <;>
        cases (fs.all fun kv => match (generalizing := false) pn' with | none => true | some pnS => (evalTableNode nodes maxRank maxRank pnS (.str kv.1) false).1) <;>
        cases (patListT.all fun (pat, sub) => fs.all fun kv => if Regex.test pat kv.1 then (evalTableNode nodes maxRank maxRank sub kv.2 false).1 else true) <;>
        cases (match addCompiled with | none => true | some (propSet, addS) => fs.all fun kv => if propSet.contains kv.1 || patListT.any (fun (pat, _) => Regex.test pat kv.1) then true else (evalTableNode nodes maxRank maxRank addS kv.2 false).1) <;>
        rfl
    · have hscf : (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = false := Bool.eq_false_iff.mpr hsc
      simp only [hscf, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hscf
      have hpatNil : patListT = [] := by
        cases hpl : patListT with
        | nil => rfl
        | cons _ _ => simp [patCompiled, hpl] at hscf
      have haddNone : addCompiled = none := by
        cases ha : addCompiled with
        | none => rfl
        | some _ => simp [ha] at hscf
      have hpnNone : pn' = none := by
        cases hp : pn' with
        | none => rfl
        | some _ => simp [hp] at hscf
      rw [hv15, hv14, hv13, hpatNil, haddNone, hpnNone]
      have hallT : (fs.all fun _ => true) = true := List.all_eq_true.mpr (fun _ _ => rfl)
      simp [hallT]
  · intro hnt hv15'
    change (if (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = true then evalTableObjFields nodes maxRank inPlaceFuel patCompiled addCompiled pn' fs trackHere trP else (true, trP)).2.agrees (.obj fs) a15.annots ctx.instanceLocation
    have hv14' : a14.valid = true := by rw [hv15] at hv15'; exact (Bool.and_eq_true _ _ |>.mp hv15').1
    have hv13' : a13.valid = true := by rw [hv14] at hv14'; exact (Bool.and_eq_true _ _ |>.mp hv14').1
    have hv12' : a12.valid = true := by rw [hv13] at hv13'; exact (Bool.and_eq_true _ _ |>.mp hv13').1
    by_cases hsc : (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = true
    · simp only [hsc, ↓reduceIte]
      have hspec := evalTableObjFields_spec nodes maxRank inPlaceFuel patListT addCompiled pn' fs trackHere trP
      dsimp only at hspec
      rcases hspec with ⟨hresV, hresTr⟩
      have hresOk : (evalTableObjFields nodes maxRank inPlaceFuel (patListT.map fun p => (compileRegex p.1, p.2)) addCompiled pn' fs trackHere trP).1 = true := by
        rw [hresV]
        rw [hv15, hv14, hv13] at hv15'
        simp only [Bool.and_eq_true] at hv15' ⊢
        exact ⟨⟨hv15'.2, hv15'.1.1.2⟩, hv15'.1.2⟩
      have htr := hresTr hnt hresOk
      have hcov := hcov14 hv14'
      intro kv hkv
      rw [hann15 hv15']
      cases hadd : addCompiled with
      | some _ =>
        rw [hadd] at htr hcov
        rw [htr kv.1, hcov kv hkv]
      | none =>
        rw [hadd] at htr hcov
        rw [htr kv.1, hcov kv hkv, hcov13 hv13' kv hkv, hagP hnt hv12' kv hkv]
        congr 1
        cases hmp : patListT.any (fun (pat, _) => Regex.test pat kv.1) with
        | true =>
          rw [List.any_eq_true]; exact ⟨kv, hkv, by simp [hmp]⟩
        | false =>
          rw [List.any_eq_false]; intro kv' _
          cases hbeq : (kv'.1 == kv.1) with
          | false => simp
          | true => have hk := beq_iff_eq.mp hbeq; simp [hk, hmp]
    · have hscf : (!patCompiled.isEmpty || addCompiled.isSome || pn'.isSome) = false := Bool.eq_false_iff.mpr hsc
      simp only [hscf, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hscf
      have hpatNil : patListT = [] := by
        cases hpl : patListT with
        | nil => rfl
        | cons _ _ => simp [patCompiled, hpl] at hscf
      have haddNone : addCompiled = none := by
        cases ha : addCompiled with
        | none => rfl
        | some _ => simp [ha] at hscf
      intro kv hkv
      rw [hann15 hv15']
      have hcov := hcov14 hv14'
      rw [haddNone] at hcov
      rw [hcov kv hkv, hcov13 hv13' kv hkv, hpatNil]
      simp [hagP hnt hv12' kv hkv]

private theorem compileTableNode_child_ctx {reg : Registry} {vocabs : Vocabularies}
    {refIdx : String → Option Nat} {ap : Bool} {sub : Schema} {subTn : TableNode}
    (hc : compileTableNode vocabs refIdx false ap sub = some subTn)
    (ctx : EvalCtx) (kws : List String) :
    (ctx.enterSubschema reg kws sub).spec = ctx.spec ∧
    ((∀ cs, subTn ≠ .pure cs) → (ctx.enterSubschema reg kws sub).dynamicScope = ctx.dynamicScope) := by
  rw [compileTableNode.eq_def] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  by_cases hpure : (ap && !sub.mayNeedAnnotations && noVocabSwitch sub) = true
  · simp only [hpure, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    simp only [Bool.and_eq_true] at hpure
    exact ⟨enterSubschema_spec_of_noVocabSwitch reg ctx kws sub hpure.2,
      fun hne => absurd rfl (hne _)⟩
  · simp only [hpure] at hc
    cases sub with
    | bool b =>
      have h := enterSubschema_of_noId reg ctx kws (.bool b) rfl
      exact ⟨h.1, fun _ => h.2⟩
    | obj so =>
      dsimp only at hc
      by_cases hid : so.id.isSome = true
      · simp [hid] at hc
      · have hnone : so.id.isNone = true := by
          cases hs : so.id with
          | none => rfl
          | some _ => simp [hs] at hid
        have h := enterSubschema_of_noId reg ctx kws (.obj so) hnone
        exact ⟨h.1, fun _ => h.2⟩

private theorem schemaHasUneval_obj_unfold (o : SchemaObj) :
    schemaHasUneval (.obj o) = objHasUneval o := by
  rw [schemaHasUneval.eq_def]

private theorem objHasUneval_eq (o : SchemaObj) :
    objHasUneval o =
      (o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome ||
       (match o.allOf with | none => false | some ss => listHasUneval ss) ||
       (match o.anyOf with | none => false | some ss => listHasUneval ss) ||
       (match o.oneOf with | none => false | some ss => listHasUneval ss) ||
       (match o.«not» with | none => false | some s => schemaHasUneval s) ||
       (match o.«if» with | none => false | some s => schemaHasUneval s) ||
       (match o.«then» with | none => false | some s => schemaHasUneval s) ||
       (match o.«else» with | none => false | some s => schemaHasUneval s) ||
       (match o.dependentSchemas with | none => false | some ps => assocHasUneval ps) ||
       (match o.prefixItems with | none => false | some ss => listHasUneval ss) ||
       (match o.items with | none => false | some s => schemaHasUneval s) ||
       (match o.contains with | none => false | some s => schemaHasUneval s) ||
       (match o.properties with | none => false | some ps => assocHasUneval ps) ||
       (match o.patternProperties with | none => false | some ps => assocHasUneval ps) ||
       (match o.additionalProperties with | none => false | some s => schemaHasUneval s) ||
       (match o.propertyNames with | none => false | some s => schemaHasUneval s) ||
       (match o.unevaluatedItems with | none => false | some s => schemaHasUneval s) ||
       (match o.unevaluatedProperties with | none => false | some s => schemaHasUneval s)) := by
  cases o; rw [objHasUneval.eq_def]

private theorem evalStep_nonArr_eq (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx) (o : SchemaObj)
    (v : Value) (acc : ObjAcc) (hne : ∀ xs, v ≠ .arr xs) :
    evalPrefixItemsStep reg recur ctx o v acc = .ok acc ∧
    evalItemsStep reg recur ctx o v acc = .ok acc ∧
    evalContainsStep reg recur ctx o v acc = .ok acc ∧
    evalUnevaluatedItemsStep reg recur ctx o v acc = .ok acc := by
  cases v with
  | arr xs => exact absurd rfl (hne xs)
  | null | bool _ | num _ | str _ | obj _ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold evalPrefixItemsStep; cases ctx.spec.vocabularies.applicator <;> cases o.prefixItems <;> rfl
    · unfold evalItemsStep; cases ctx.spec.vocabularies.applicator <;> cases o.items <;> rfl
    · unfold evalContainsStep; cases ctx.spec.vocabularies.applicator <;> cases o.contains <;> rfl
    · unfold evalUnevaluatedItemsStep; cases ctx.spec.vocabularies.unevaluated <;> cases o.unevaluatedItems <;> rfl

private theorem evalStep_nonObj_eq (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx) (o : SchemaObj)
    (v : Value) (acc : ObjAcc) (hne : ∀ fs, v ≠ .obj fs) :
    evalDependentSchemasStep reg recur ctx o v acc = .ok acc ∧
    evalPropertiesStep reg recur ctx o v acc = .ok acc ∧
    evalPatternPropertiesStep reg recur ctx o v acc = .ok acc ∧
    evalAdditionalPropertiesStep reg recur ctx o v acc = .ok acc ∧
    evalPropertyNamesStep reg recur ctx o v acc = .ok acc ∧
    evalUnevaluatedPropertiesStep reg recur ctx o v acc = .ok acc := by
  cases v with
  | obj fs => exact absurd rfl (hne fs)
  | null | bool _ | num _ | str _ | arr _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold evalDependentSchemasStep; cases ctx.spec.vocabularies.applicator <;> cases o.dependentSchemas <;> rfl
    · unfold evalPropertiesStep; cases ctx.spec.vocabularies.applicator <;> cases o.properties <;> rfl
    · unfold evalPatternPropertiesStep; cases ctx.spec.vocabularies.applicator <;> cases o.patternProperties <;> rfl
    · unfold evalAdditionalPropertiesStep; cases ctx.spec.vocabularies.applicator <;> cases o.additionalProperties <;> rfl
    · unfold evalPropertyNamesStep; cases ctx.spec.vocabularies.applicator <;> cases o.propertyNames <;> rfl
    · unfold evalUnevaluatedPropertiesStep; cases ctx.spec.vocabularies.unevaluated <;> cases o.unevaluatedProperties <;> rfl

private theorem bif2_app_fst (a b app : Bool) (r : Bool × LocalTrack) :
    (bif !a then (false, LocalTrack.empty)
     else bif !b then (false, LocalTrack.empty)
     else if !app then (true, LocalTrack.empty) else (r.1, LocalTrack.empty)).1 =
    (a && b && (if !app then (true, LocalTrack.empty) else r).1) := by
  cases a <;> cases b <;> cases app <;> rfl

private theorem bif3_app_fst (a b c app : Bool) (r : Bool × LocalTrack) :
    (bif !a then (false, LocalTrack.empty)
     else bif !b then (false, LocalTrack.empty)
     else bif !c then (false, LocalTrack.empty)
     else if !app then (true, LocalTrack.empty) else (r.1, LocalTrack.empty)).1 =
    ((a && b) && c && (if !app then (true, LocalTrack.empty) else r).1) := by
  cases a <;> cases b <;> cases c <;> cases app <;> rfl

private theorem bif4_arr_fst (a b c d e : Bool) (t : LocalTrack) (needTrack : Bool) :
    (bif !a then (false, LocalTrack.empty)
     else bif !b then (false, LocalTrack.empty)
     else bif !c then (false, LocalTrack.empty)
     else bif !d then (false, LocalTrack.empty)
     else bif !e then (false, LocalTrack.empty)
     else (true, if needTrack then t else LocalTrack.empty)).1 =
    ((a && b) && c && d && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem bif5_obj_fst (a b c d e f : Bool) (t : LocalTrack) (needTrack : Bool) :
    (bif !a then (false, LocalTrack.empty)
     else bif !b then (false, LocalTrack.empty)
     else bif !c then (false, LocalTrack.empty)
     else bif !d then (false, LocalTrack.empty)
     else bif !e then (false, LocalTrack.empty)
     else bif !f then (false, LocalTrack.empty)
     else (true, if needTrack then t else LocalTrack.empty)).1 =
    ((a && (b && c)) && d && e && f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Helper def matching the `$ref` step inside `evalTableNode` without capturing local hypotheses. -/
def evalTableRef (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (ref? : Option Nat) (v : Value) (needTrack : Bool) : Bool × LocalTrack :=
  match ref? with
  | none => (true, LocalTrack.empty)
  | some targetId =>
    match inPlaceFuel with
    | 0 => (false, LocalTrack.empty)
    | fuel' + 1 =>
      match nodes[targetId]? with
      | none => (false, LocalTrack.empty)
      | some target => evalTableNode nodes maxRank fuel' target v needTrack

private theorem bif_snd_empty (c : Bool) (r : Bool × LocalTrack) (h : r.2 = LocalTrack.empty) :
    (bif c then (false, LocalTrack.empty) else r).2 = LocalTrack.empty := by
  cases c <;> simp [h]

private theorem evalTableNode_snd_false (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (tn : TableNode) (v : Value) :
    (evalTableNode nodes maxRank inPlaceFuel tn v false).2 = LocalTrack.empty := by
  rw [evalTableNode.eq_def]
  cases tn with
  | pure _ => rfl
  | bool _ => rfl
  | obj nd =>
    dsimp only
    apply bif_snd_empty
    cases v with
    | null | bool _ =>
      apply bif_snd_empty
      cases nd.checkApplicator <;> rfl
    | num _ | str _ =>
      apply bif_snd_empty; apply bif_snd_empty
      cases nd.checkApplicator <;> rfl
    | arr _ =>
      apply bif_snd_empty; apply bif_snd_empty; apply bif_snd_empty; apply bif_snd_empty
      rfl
    | obj _ =>
      apply bif_snd_empty; apply bif_snd_empty; apply bif_snd_empty; apply bif_snd_empty; apply bif_snd_empty
      rfl

private theorem evalTableRef_snd_false (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (ref? : Option Nat) (v : Value) :
    (evalTableRef nodes maxRank inPlaceFuel ref? v false).2 = LocalTrack.empty := by
  unfold evalTableRef
  cases ref? with
  | none => rfl
  | some tid =>
    dsimp only
    cases inPlaceFuel with
    | zero => rfl
    | succ fuel' =>
      dsimp only
      cases nodes[tid]? with
      | none => rfl
      | some tgt => exact evalTableNode_snd_false nodes maxRank fuel' tgt v

def evalTableArrUneval (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (checkUnevaluated : Bool) (ui? : Option TableNode) (xs : List Value) (needTrack : Bool)
    (tr2 : LocalTrack) : Bool × LocalTrack :=
  if !checkUnevaluated then (true, tr2)
  else match ui? with
    | none => (true, tr2)
    | some uiS =>
      let okUi := evalTableUnevalItems nodes maxRank inPlaceFuel uiS tr2 0 xs
      bif okUi then (true, if needTrack then tr2.markAllItems else LocalTrack.empty)
      else (false, LocalTrack.empty)

def evalTableObjUneval (nodes : Array TableNode) (maxRank inPlaceFuel : Nat)
    (checkUnevaluated : Bool) (up? : Option TableNode) (fs : List (String × Value)) (needTrack : Bool)
    (tr2 : LocalTrack) : Bool × LocalTrack :=
  if !checkUnevaluated then (true, tr2)
  else match up? with
    | none => (true, tr2)
    | some upS =>
      let okUp := evalTableUnevalProps nodes maxRank inPlaceFuel upS tr2 fs
      bif okUp then (true, if needTrack then tr2.markAllProps else LocalTrack.empty)
      else (false, LocalTrack.empty)

/--
Core strong-induction soundness & completeness theorem for `evalTableNode`:
For any node compiled from a registered root schema whose rank certificate passes,
`evalTableNode` agrees 100% with full declarative `Spec.EvaluatesTo` on both validity and
(when `needTrack = true`) local evaluated-property / evaluated-item annotations!
-/
private theorem evalTableNode_spec
    {reg : Registry} {root : Schema} {prog : CompiledProgram}
    {baseUri : String} {res : Resource} {spec : Specification}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = spec)
    (hprog : compileProgram spec.vocabularies root = some prog) :
    ∀ (vSize rank sSize : Nat)
      (ctx : EvalCtx) (s : Schema) (tn : TableNode) (v : Value)
      (isRoot allowPure needTrack : Bool) (inPlaceFuel : Nat),
      v.size ≤ vSize →
      s.size ≤ sSize →
      inPlaceFuel ≥ rank →
      ctx.spec = spec →
      ((∀ cs, tn ≠ .pure cs) → ctx.dynamicScope.currentBaseUri = baseUri) →
      (needTrack = true → allowPure = false ∧ prog.hasUneval = true) →
      (schemaHasUneval s = true → prog.hasUneval = true) →
      compileTableNode spec.vocabularies (localRefIdx root) isRoot allowPure s = some tn →
      checkNodeRank prog.nodes.size prog.ranks prog.maxRank rank tn = true →
      ∃ out, EvaluatesTo reg ctx s v out ∧
        out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel tn v needTrack).1 ∧
        (needTrack = true → out.valid = true →
          (evalTableNode prog.nodes prog.maxRank inPlaceFuel tn v needTrack).2.agrees v out.annotations ctx.instanceLocation) := by
  rcases compileProgram_entries hprog with ⟨hcore, _, hsz, hEntry⟩
  intro vSize
  induction vSize using Nat.strongRecOn with
  | ind vSize ihV =>
    intro rank
    induction rank using Nat.strongRecOn with
    | ind rank ihR =>
      intro sSize
      induction sSize using Nat.strongRecOn with
      | ind sSize ihS =>
        intro ctx s tn v isRoot allowPure needTrack inPlaceFuel
          hvSize hsSize hFuel hCtxSpec hCtxBase hTrackInv hUnevalInv hComp hRank
        rw [compileTableNode.eq_def] at hComp
        by_cases hPureCond : (allowPure && !s.mayNeedAnnotations && (if isRoot then noSubVocabSwitch s else noVocabSwitch s)) = true
        · -- Pure branch: `tn = .pure (compilePure spec.vocabularies s)`
          simp only [hPureCond, ↓reduceIte, Option.some.injEq] at hComp
          subst hComp
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPureCond
          have hntF : needTrack = false := by
            cases hnt : needTrack with
            | false => rfl
            | true =>
              have := (hTrackInv hnt).1
              rw [hPureCond.1.1] at this; cases this
          have hns : noSubVocabSwitch s = true := by
            cases isRoot with
            | true => simpa using hPureCond.2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hPureCond
              exact noVocabSwitch_imp_noSub s hPureCond.2
          rcases evalFuel_valid_eq_evalFastNoAnnot reg ctx s v hPureCond.1.2 hns (Nat.le_refl _) with
            ⟨out, hout, hval⟩
          rw [evalTableNode.eq_def]
          dsimp only
          rw [evalCompiled_compilePure_eq, ← hCtxSpec]
          exact ⟨out, ⟨s.size, hout⟩, hval, fun hnt => by rw [hntF] at hnt; cases hnt⟩
        · -- Non-pure branch
          simp only [hPureCond] at hComp
          cases s with
          | bool b =>
            injection hComp with htnEq
            subst htnEq
            rw [evalTableNode.eq_def]
            dsimp only
            cases b with
            | true =>
              exact ⟨EvalOutcome.pass, ⟨1, rfl⟩, rfl, fun _ _ => LocalTrack.agrees_empty v ctx.instanceLocation⟩
            | false =>
              exact ⟨EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "$schema", "false schema rejects all instances", []⟩],
                ⟨1, rfl⟩, rfl, fun _ hv => by cases hv⟩
          | obj o =>
            dsimp only at hComp
            by_cases hIdC : (!isRoot && o.id.isSome) = true
            · simp [hIdC] at hComp
            by_cases hDynRef : o.dynamicRef.isSome = true
            · simp [hIdC, hDynRef] at hComp
            by_cases hSuC : (!isRoot && o.schemaUri.isSome) = true
            · simp [hIdC, hDynRef, hSuC] at hComp
            by_cases hUnk : hasUnknownEvalKeyword o.unknown = true
            · simp [hIdC, hDynRef, hSuC, hUnk] at hComp
            simp only [hIdC, hDynRef, hSuC, hUnk] at hComp
            have hDynNone : o.dynamicRef = none := by
              cases hd : o.dynamicRef with | none => rfl | some _ => simp [hd] at hDynRef
            have hUnkFalse : hasUnknownEvalKeyword o.unknown = false := Bool.eq_false_iff.mpr hUnk
            -- Extract `refId?`
            cases hRefOpt : (match o.ref with | none => some none | some r => (localRefIdx root r).map some) with
            | none => rw [hRefOpt] at hComp; cases hComp
            | some refId? =>
              rw [hRefOpt] at hComp
              dsimp only at hComp
              let allowInPlacePure := allowPure && o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone
              -- Unpack all 17 compiled subschema options
              cases heqAll : optMapOptH o.allOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_allOf_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll] at hComp; cases hComp
              | some allOf' =>
              cases heqAny : optMapOptH o.anyOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_anyOf_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll, heqAny] at hComp; cases hComp
              | some anyOf' =>
              cases heqOne : optMapOptH o.oneOf (fun ss h => listMapOptH ss fun sub hm => have := obj_size_oneOf_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll, heqAny, heqOne] at hComp; cases hComp
              | some oneOf' =>
              cases heqNot : optMapOptH o.«not» (fun sub h => have := obj_size_not_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot] at hComp; cases hComp
              | some not' =>
              cases heqIf : optMapOptH o.«if» (fun sub h => have := obj_size_if_lt h; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf] at hComp; cases hComp
              | some if' =>
              cases heqThen : optMapOptH o.«then» (fun sub h => have := obj_size_then_lt h; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen] at hComp; cases hComp
              | some then' =>
              cases heqElse : optMapOptH o.«else» (fun sub h => have := obj_size_else_lt h; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse] at hComp; cases hComp
              | some else' =>
              cases heqDep : optMapOptH o.dependentSchemas (fun ps h => assocMapOptH ps fun p hm => have := obj_size_dep_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false allowInPlacePure p.2) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep] at hComp; cases hComp
              | some dep' =>
              cases heqPre : optMapOptH o.prefixItems (fun ss h => listMapOptH ss fun sub hm => have := obj_size_prefix_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre] at hComp; cases hComp
              | some pre' =>
              cases heqIt : optMapOptH o.items (fun sub h => have := obj_size_items_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt] at hComp; cases hComp
              | some items' =>
              cases heqCont : optMapOptH o.contains (fun sub h => have := obj_size_contains_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont] at hComp; cases hComp
              | some cont' =>
              cases heqProp : optMapOptH o.properties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_props_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false true p.2) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp] at hComp; cases hComp
              | some props' =>
              cases heqPat : optMapOptH o.patternProperties (fun ps h => assocMapOptH ps fun p hm => have := obj_size_patProps_lt h hm; compileTableNode spec.vocabularies (localRefIdx root) false true p.2) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat] at hComp; cases hComp
              | some patProps' =>
              cases heqAdd : optMapOptH o.additionalProperties (fun sub h => have := obj_size_addProps_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat, heqAdd] at hComp; cases hComp
              | some addProps' =>
              cases heqPn : optMapOptH o.propertyNames (fun sub h => have := obj_size_propNames_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat, heqAdd, heqPn] at hComp; cases hComp
              | some pn' =>
              cases heqUi : optMapOptH o.unevaluatedItems (fun sub h => have := obj_size_unevalItems_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat, heqAdd, heqPn, heqUi] at hComp; cases hComp
              | some ui' =>
              cases heqUp : optMapOptH o.unevaluatedProperties (fun sub h => have := obj_size_unevalProps_lt h; compileTableNode spec.vocabularies (localRefIdx root) false true sub) with
              | none => rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat, heqAdd, heqPn, heqUi, heqUp] at hComp; cases hComp
              | some up' =>
              rw [heqAll, heqAny, heqOne, heqNot, heqIf, heqThen, heqElse, heqDep, heqPre, heqIt, heqCont, heqProp, heqPat, heqAdd, heqPn, heqUi, heqUp] at hComp
              injection hComp with htnEq
              subst htnEq
              have hBaseUri : ctx.dynamicScope.currentBaseUri = baseUri := hCtxBase (fun _ h => by cases h)
              -- Unpack `checkNodeRank`
              rw [checkNodeRank.eq_def] at hRank
              dsimp only at hRank
              simp only [Bool.and_eq_true] at hRank
              rcases hRank with ⟨⟨⟨⟨⟨⟨⟨hRkRef, hRkAll⟩, hRkAny⟩, hRkOne⟩, hRkNot⟩, hRkIte⟩, hRkDep⟩,
                ⟨⟨⟨⟨⟨⟨⟨⟨hRkPre, hRkIt⟩, hRkCont⟩, hRkProp⟩, hRkPat⟩, hRkAdd⟩, hRkPn⟩, hRkUi⟩, hRkUp⟩⟩
              -- Determine `trackHere` for `v`
              let hasUnevalNode := ui'.isSome || up'.isSome
              let trackHere := needTrack || (spec.vocabularies.unevaluated && hasUnevalNode)
              have hTrackHereInv : trackHere = true → allowInPlacePure = false ∧ prog.hasUneval = true := by
                intro hth
                simp only [trackHere, Bool.or_eq_true, Bool.and_eq_true] at hth
                rcases hth with hnt | ⟨_, hu⟩
                · rcases hTrackInv hnt with ⟨hap, hpu⟩
                  exact ⟨by simp [allowInPlacePure, hap], hpu⟩
                · have hEither : o.unevaluatedItems.isSome = true ∨ o.unevaluatedProperties.isSome = true := by
                    simp only [hasUnevalNode, Bool.or_eq_true] at hu
                    rcases hu with hui | hup
                    · rcases optMapOptH_some' heqUi with ⟨_, hnone⟩ | ⟨_, hsome, _, _, _⟩
                      · rw [hnone] at hui; cases hui
                      · exact Or.inl (by simp [hsome])
                    · rcases optMapOptH_some' heqUp with ⟨_, hnone⟩ | ⟨_, hsome, _, _, _⟩
                      · rw [hnone] at hup; cases hup
                      · exact Or.inr (by simp [hsome])
                  have hUnevalObj : schemaHasUneval (.obj o) = true := by
                    rw [schemaHasUneval_obj_unfold, objHasUneval_eq]
                    rcases hEither with h1 | h2
                    · simp [h1]
                    · simp [h2]
                  have hpu := hUnevalInv hUnevalObj
                  rcases hEither with h1 | h2
                  · have hnone : o.unevaluatedItems.isNone = false := by
                      cases hui' : o.unevaluatedItems with
                      | none => simp [hui'] at h1
                      | some _ => rfl
                    exact ⟨by simp [allowInPlacePure, hnone], hpu⟩
                  · have hnone : o.unevaluatedProperties.isNone = false := by
                      cases hup' : o.unevaluatedProperties with
                      | none => simp [hup'] at h2
                      | some _ => rfl
                    exact ⟨by simp [allowInPlacePure, hnone], hpu⟩
              -- For primitive values, `evalTableNode` passes `false` for `trackHere`; unify with `effTrack`!
              let effTrack : Bool := match v with | .obj _ | .arr _ => trackHere | _ => false
              have hEffInv : effTrack = true → allowInPlacePure = false ∧ prog.hasUneval = true := by
                intro he
                dsimp only [effTrack] at he
                cases v with
                | obj _ | arr _ => exact hTrackHereInv he
                | null | bool _ | num _ | str _ => cases he
              -- Helper for in-place structural children (`ihS`)
              have hInPlaceSub : ∀ (kws : List String) (sub : Schema) (subTn : TableNode) (ap : Bool) (nt : Bool),
                  sub.size < (Schema.obj o).size →
                  (nt = true → ap = false ∧ prog.hasUneval = true) →
                  (schemaHasUneval sub = true → prog.hasUneval = true) →
                  compileTableNode spec.vocabularies (localRefIdx root) false ap sub = some subTn →
                  checkNodeRank prog.nodes.size prog.ranks prog.maxRank rank subTn = true →
                  ∃ out, EvaluatesTo reg (ctx.enterSubschema reg kws sub) sub v out ∧
                    out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v nt).1 ∧
                    (nt = true → out.valid = true →
                      (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v nt).2.agrees v out.annotations ctx.instanceLocation) := by
                intro kws sub subTn ap nt hlt hntInv hsu hc hrk
                rcases compileTableNode_child_ctx (reg := reg) hc ctx kws with ⟨hsp, hds⟩
                rcases ihS sub.size (by omega) (ctx.enterSubschema reg kws sub) sub subTn v false ap nt inPlaceFuel
                    hvSize (Nat.le_refl _) hFuel (hsp.trans hCtxSpec)
                    (fun hne => by rw [hds hne]; exact hBaseUri) hntInv hsu hc hrk with
                  ⟨out, hev, hval, hag⟩
                rw [enterSubschema_instanceLocation] at hag
                exact ⟨out, hev, hval, hag⟩
              -- Helper for value-descending children (`ihV`)
              have hDescSub : ∀ (kws : List String) (loc' : JsonPointer) (sub : Schema) (subTn : TableNode) (v' : Value),
                  v'.size < v.size →
                  (schemaHasUneval sub = true → prog.hasUneval = true) →
                  compileTableNode spec.vocabularies (localRefIdx root) false true sub = some subTn →
                  checkNodeRank prog.nodes.size prog.ranks prog.maxRank prog.maxRank subTn = true →
                  ∃ out, EvaluatesTo reg ((ctx.enterSubschema reg kws sub).withInstanceLoc loc') sub v' out ∧
                    out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank subTn v' false).1 := by
                intro kws loc' sub subTn v' hvlt hsu hc hrk
                rcases compileTableNode_child_ctx (reg := reg) hc ctx kws with ⟨hsp, hds⟩
                rcases ihV v'.size (by omega) prog.maxRank sub.size
                    ((ctx.enterSubschema reg kws sub).withInstanceLoc loc') sub subTn v' false true false prog.maxRank
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                    (hsp.trans hCtxSpec) (fun hne => by simp only [EvalCtx.withInstanceLoc]; rw [hds hne]; exact hBaseUri)
                    (fun h => by cases h) hsu hc hrk with ⟨out, hev, hval, _⟩
                exact ⟨out, hev, hval⟩
              -- Collect `EvaluatesTo` witnesses for EVERY step!
              -- 1. `$ref` witness (via `ihR`)
              have hRefEv : ∃ kRef,
                  (o.ref = none ∧ refId? = none) ∨
                  ∃ refStr tid targetRes targetTn fuel',
                    o.ref = some refStr ∧ refId? = some tid ∧
                    inPlaceFuel = fuel' + 1 ∧
                    prog.nodes[tid]? = some targetTn ∧
                    reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = some targetRes ∧
                    ∃ out, evalFuel reg kRef (ctx.fromResolved targetRes) targetRes.schema v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank fuel' targetTn v effTrack).1 ∧
                      (effTrack = true → out.valid = true →
                        (evalTableNode prog.nodes prog.maxRank fuel' targetTn v effTrack).2.agrees v out.annotations ctx.instanceLocation) := by
                cases hRef : o.ref with
                | none =>
                  rw [hRef] at hRefOpt; injection hRefOpt with hr; exact ⟨0, Or.inl ⟨rfl, hr.symm⟩⟩
                | some refStr =>
                  rw [hRef] at hRefOpt
                  dsimp only at hRefOpt
                  cases hIdx : localRefIdx root refStr with
                  | none => rw [hIdx] at hRefOpt; cases hRefOpt
                  | some tid =>
                    rw [hIdx] at hRefOpt; simp only [Option.map_some, Option.some.injEq] at hRefOpt
                    subst hRefOpt
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRkRef
                    rcases hRkRef with ⟨htidLt, hRkTgt⟩
                    rcases localRefIdx_spec root refStr tid hIdx with ⟨tgtS, hTgtTbl, hLocLk⟩
                    rcases hEntry tid htidLt with ⟨s', tgtTn, rTgt, hs'Tbl, hTgtNode, hRkGet, _, hCnrTgt, hCompTgt, hSuTgt⟩
                    rw [hTgtTbl] at hs'Tbl; injection hs'Tbl with hsEq; subst hsEq
                    rw [hRkGet] at hRkTgt; simp only [decide_eq_true_eq] at hRkTgt
                    rcases Registry.resolveRef_of_localRefLookup hget hbase hschema hspec hBaseUri hLocLk with
                      ⟨tRes, hResRef, htSchema, htSpec, htBase⟩
                    have hFuelPos : 0 < inPlaceFuel := by omega
                    rcases Nat.exists_eq_succ_of_ne_zero (by omega : inPlaceFuel ≠ 0) with ⟨fuel', hFuelEq⟩
                    have hEntryTrackInv : effTrack = true → (!prog.hasUneval) = false ∧ prog.hasUneval = true := by
                      intro he; have hpu := (hEffInv he).2; exact ⟨by simp [hpu], hpu⟩
                    rcases ihR rTgt hRkTgt tgtS.size (ctx.fromResolved tRes) tgtS tgtTn v (tid == 0) (!prog.hasUneval) effTrack fuel'
                        hvSize (Nat.le_refl _) (by omega) htSpec (fun _ => htBase) hEntryTrackInv hSuTgt hCompTgt hCnrTgt with
                      ⟨out, ⟨kRef, hkRef⟩, hval, hag⟩
                    refine ⟨kRef, Or.inr ⟨refStr, tid, tRes, tgtTn, fuel', rfl, rfl, hFuelEq, hTgtNode, ?_, out, ?_, hval, hag⟩⟩
                    · rw [hCtxSpec]; exact hResRef
                    · rwa [htSchema]
              -- 2. Logical witnesses (`allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else`)
              have hAllEv : ∃ kAll, (o.allOf = none ∧ allOf' = none) ∨
                  ∃ ss tns, o.allOf = some ss ∧ allOf' = some tns ∧
                    PairwiseRelIdx (fun idx sub subTn => ∃ out,
                      evalFuel reg kAll (ctx.enterSubschema reg ["allOf", toString idx] sub) sub v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                      (effTrack = true → out.valid = true →
                        (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                rcases optMapOptH_some' heqAll with ⟨h1, h2⟩ | ⟨ss, hss, tns, htns, hmap⟩
                · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                · rw [htns] at hRkAll
                  rcases listMapOptH_pairwiseIdx_fuel (reg := reg)
                      (fctx := fun idx sub => ctx.enterSubschema reg ["allOf", toString idx] sub)
                      (fv := fun _ => v)
                      (P := fun _ _ subTn out =>
                        out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                        (effTrack = true → out.valid = true →
                          (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation))
                      hmap 0 (fun idx sub hsub subTn hc hmemT =>
                        hInPlaceSub ["allOf", toString idx] sub subTn allowInPlacePure effTrack
                          (obj_size_allOf_lt hss hsub) hEffInv
                          (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hss, listHasUneval_mem hsub hu]))
                          hc (checkListRank_mem hRkAll subTn hmemT)) with ⟨kAll, hpw⟩
                  exact ⟨kAll, Or.inr ⟨ss, tns, hss, htns, hpw⟩⟩
              have hAnyEv : ∃ kAny, (o.anyOf = none ∧ anyOf' = none) ∨
                  ∃ ss tns, o.anyOf = some ss ∧ anyOf' = some tns ∧
                    PairwiseRelIdx (fun idx sub subTn => ∃ out,
                      evalFuel reg kAny (ctx.enterSubschema reg ["anyOf", toString idx] sub) sub v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                      (effTrack = true → out.valid = true →
                        (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                rcases optMapOptH_some' heqAny with ⟨h1, h2⟩ | ⟨ss, hss, tns, htns, hmap⟩
                · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                · rw [htns] at hRkAny
                  rcases listMapOptH_pairwiseIdx_fuel (reg := reg)
                      (fctx := fun idx sub => ctx.enterSubschema reg ["anyOf", toString idx] sub)
                      (fv := fun _ => v)
                      (P := fun _ _ subTn out =>
                        out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                        (effTrack = true → out.valid = true →
                          (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation))
                      hmap 0 (fun idx sub hsub subTn hc hmemT =>
                        hInPlaceSub ["anyOf", toString idx] sub subTn allowInPlacePure effTrack
                          (obj_size_anyOf_lt hss hsub) hEffInv
                          (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hss, listHasUneval_mem hsub hu]))
                          hc (checkListRank_mem hRkAny subTn hmemT)) with ⟨kAny, hpw⟩
                  exact ⟨kAny, Or.inr ⟨ss, tns, hss, htns, hpw⟩⟩
              have hOneEv : ∃ kOne, (o.oneOf = none ∧ oneOf' = none) ∨
                  ∃ ss tns, o.oneOf = some ss ∧ oneOf' = some tns ∧
                    PairwiseRelIdx (fun idx sub subTn => ∃ out,
                      evalFuel reg kOne (ctx.enterSubschema reg ["oneOf", toString idx] sub) sub v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                      (effTrack = true → out.valid = true →
                        (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                rcases optMapOptH_some' heqOne with ⟨h1, h2⟩ | ⟨ss, hss, tns, htns, hmap⟩
                · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                · rw [htns] at hRkOne
                  rcases listMapOptH_pairwiseIdx_fuel (reg := reg)
                      (fctx := fun idx sub => ctx.enterSubschema reg ["oneOf", toString idx] sub)
                      (fv := fun _ => v)
                      (P := fun _ _ subTn out =>
                        out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                        (effTrack = true → out.valid = true →
                          (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation))
                      hmap 0 (fun idx sub hsub subTn hc hmemT =>
                        hInPlaceSub ["oneOf", toString idx] sub subTn allowInPlacePure effTrack
                          (obj_size_oneOf_lt hss hsub) hEffInv
                          (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hss, listHasUneval_mem hsub hu]))
                          hc (checkListRank_mem hRkOne subTn hmemT)) with ⟨kOne, hpw⟩
                  exact ⟨kOne, Or.inr ⟨ss, tns, hss, htns, hpw⟩⟩
              have hNotEv : ∃ kNot, (o.«not» = none ∧ not' = none) ∨
                  ∃ ns nt, o.«not» = some ns ∧ not' = some nt ∧
                    ∃ out, evalFuel reg kNot (ctx.enterSubschema reg ["not"] ns) ns v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel nt v false).1 := by
                rcases optMapOptH_some' heqNot with ⟨h1, h2⟩ | ⟨ns, hns, nt, hnt', hc⟩
                · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                · rw [hnt'] at hRkNot
                  rcases hInPlaceSub ["not"] ns nt true false (obj_size_not_lt hns) (fun h => by cases h)
                      (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hns, hu]))
                      hc hRkNot with ⟨out, ⟨kNot, hkNot⟩, hval, _⟩
                  exact ⟨kNot, Or.inr ⟨ns, nt, hns, hnt', out, hkNot, hval⟩⟩
              have hIteEv : ∃ kIte,
                  (o.«if» = none ∧ if' = none) ∨
                  ∃ iS iT, o.«if» = some iS ∧ if' = some iT ∧
                    (∃ out, evalFuel reg kIte (ctx.enterSubschema reg ["if"] iS) iS v = .ok out ∧
                      out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel iT v effTrack).1 ∧
                      (effTrack = true → out.valid = true →
                        (evalTableNode prog.nodes prog.maxRank inPlaceFuel iT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) ∧
                    ((o.«then» = none ∧ then' = none) ∨
                      ∃ tS tT, o.«then» = some tS ∧ then' = some tT ∧
                        ∃ out, evalFuel reg kIte (ctx.enterSubschema reg ["then"] tS) tS v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) ∧
                    ((o.«else» = none ∧ else' = none) ∨
                      ∃ eS eT, o.«else» = some eS ∧ else' = some eT ∧
                        ∃ out, evalFuel reg kIte (ctx.enterSubschema reg ["else"] eS) eS v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) := by
                rcases optMapOptH_some' heqIf with ⟨hifN, hifN'⟩ | ⟨iS, hiS, iT, hiT, hcIf⟩
                · exact ⟨0, Or.inl ⟨hifN, hifN'⟩⟩
                · rw [hiT] at hRkIte
                  simp only [Option.map_some, Bool.and_eq_true] at hRkIte
                  rcases hRkIte with ⟨⟨hRkIf, hRkTh⟩, hRkEl⟩
                  rcases hInPlaceSub ["if"] iS iT allowInPlacePure effTrack (obj_size_if_lt hiS) hEffInv
                      (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hiS, hu]))
                      hcIf hRkIf with ⟨outI, ⟨kIf, hkIf⟩, hvalI, hagI⟩
                  have hTh : ∃ kThen, (o.«then» = none ∧ then' = none) ∨
                      ∃ tS tT, o.«then» = some tS ∧ then' = some tT ∧
                        ∃ out, evalFuel reg kThen (ctx.enterSubschema reg ["then"] tS) tS v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).2.agrees v out.annotations ctx.instanceLocation) := by
                    rcases optMapOptH_some' heqThen with ⟨h1, h2⟩ | ⟨tS, htS, tT, htT, hcT⟩
                    · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                    · rw [htT] at hRkTh
                      rcases hInPlaceSub ["then"] tS tT allowInPlacePure effTrack (obj_size_then_lt htS) hEffInv
                          (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [htS, hu]))
                          hcT hRkTh with ⟨outT, ⟨kT, hkT⟩, hvalT, hagT⟩
                      exact ⟨kT, Or.inr ⟨tS, tT, htS, htT, outT, hkT, hvalT, hagT⟩⟩
                  have hEl : ∃ kElse, (o.«else» = none ∧ else' = none) ∨
                      ∃ eS eT, o.«else» = some eS ∧ else' = some eT ∧
                        ∃ out, evalFuel reg kElse (ctx.enterSubschema reg ["else"] eS) eS v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).2.agrees v out.annotations ctx.instanceLocation) := by
                    rcases optMapOptH_some' heqElse with ⟨h1, h2⟩ | ⟨eS, heS, eT, heT, hcE⟩
                    · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                    · rw [heT] at hRkEl
                      rcases hInPlaceSub ["else"] eS eT allowInPlacePure effTrack (obj_size_else_lt heS) hEffInv
                          (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [heS, hu]))
                          hcE hRkEl with ⟨outE, ⟨kE, hkE⟩, hvalE, hagE⟩
                      exact ⟨kE, Or.inr ⟨eS, eT, heS, heT, outE, hkE, hvalE, hagE⟩⟩
                  rcases hTh with ⟨kTh, hTh⟩
                  rcases hEl with ⟨kEl, hEl⟩
                  let kI := max kIf (max kTh kEl)
                  refine ⟨kI, Or.inr ⟨iS, iT, hiS, hiT,
                    ⟨outI, evalFuel_mono_ok hkIf (Nat.le_max_left _ _), hvalI, hagI⟩, ?_, ?_⟩⟩
                  · rcases hTh with h | ⟨tS, tT, htS, htT, outT, hkT, hvalT, hagT⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨tS, tT, htS, htT, outT, evalFuel_mono_ok hkT (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)), hvalT, hagT⟩
                  · rcases hEl with h | ⟨eS, eT, heS, heT, outE, hkE, hvalE, hagE⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨eS, eT, heS, heT, outE, evalFuel_mono_ok hkE (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hvalE, hagE⟩
              -- Common fuel for steps 1-7
              rcases hRefEv with ⟨kRef, hRefEv⟩
              rcases hAllEv with ⟨kAll, hAllEv⟩
              rcases hAnyEv with ⟨kAny, hAnyEv⟩
              rcases hOneEv with ⟨kOne, hOneEv⟩
              rcases hNotEv with ⟨kNot, hNotEv⟩
              rcases hIteEv with ⟨kIte, hIteEv⟩
              let kBase := max kRef (max kAll (max kAny (max kOne (max kNot kIte))))
              -- Helper: run steps 1-7 at ANY fuel `K ≥ kBase`
              have hRun1to7 : ∀ (K : Nat), kBase ≤ K →
                  let a0 : ObjAcc := {
                    valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
                    errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
                  }
                  let rRef := evalTableRef prog.nodes prog.maxRank inPlaceFuel refId? v effTrack
                  let rLog := if !spec.vocabularies.applicator then (true, rRef.2)
                    else evalTableLogical prog.nodes prog.maxRank inPlaceFuel allOf' anyOf' oneOf' not'
                      (if'.map fun iS => (iS, then', else')) v effTrack rRef.2
                  ∃ a1 a2 a3 a4 a5 a6 a7,
                    evalRefStep reg (evalFuel reg K) ctx o v a0 = .ok a1 ∧
                    evalDynamicRefStep reg (evalFuel reg K) ctx o v a1 = .ok a2 ∧
                    evalAllOfStep reg (evalFuel reg K) ctx o v a2 = .ok a3 ∧
                    evalAnyOfStep reg (evalFuel reg K) ctx o v a3 = .ok a4 ∧
                    evalOneOfStep reg (evalFuel reg K) ctx o v a4 = .ok a5 ∧
                    evalNotStep reg (evalFuel reg K) ctx o v a5 = .ok a6 ∧
                    evalIfThenElseStep reg (evalFuel reg K) ctx o v a6 = .ok a7 ∧
                    a7.valid = (a0.valid && rRef.1 && rLog.1) ∧
                    (effTrack = true → a7.valid = true → rLog.2.agrees v a7.annots ctx.instanceLocation) := by
                intro K hK
                dsimp only
                let a0 : ObjAcc := {
                  valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
                  errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
                }
                let rRef := evalTableRef prog.nodes prog.maxRank inPlaceFuel refId? v effTrack
                have hS1 : ∃ a1, evalRefStep reg (evalFuel reg K) ctx o v a0 = .ok a1 ∧
                    a1.valid = (a0.valid && rRef.1) ∧
                    (effTrack = true → a1.valid = true → rRef.2.agrees v a1.annots ctx.instanceLocation) := by
                  unfold evalRefStep
                  have hcCore : ctx.spec.vocabularies.core = true := by rw [hCtxSpec]; exact hcore
                  simp only [hcCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rcases hRefEv with ⟨h1, h2⟩ | ⟨refStr, tid, tRes, tgtTn, fuel', h1, h2, hFuelEq, hNode, hRes, out, hout, hval, hag⟩
                  · rw [h1]; simp only [rRef, evalTableRef, h2]; exact ⟨a0, rfl, by simp, fun _ _ => LocalTrack.agrees_empty v ctx.instanceLocation⟩
                  · rw [h1]; dsimp only
                    rw [hRes]; dsimp only
                    have houtK := evalFuel_mono_ok hout (by omega : kRef ≤ K)
                    rw [houtK]; simp only [StepResult.map]
                    have hrRefEq : rRef = evalTableNode prog.nodes prog.maxRank fuel' tgtTn v effTrack := by
                      simp only [rRef, evalTableRef, h2, hFuelEq, hNode]
                    rw [hrRefEq]
                    by_cases hv : out.valid = true
                    · rw [hv] at hval
                      refine ⟨_, rfl, by simp [ObjAcc.mergeOutcome, hv, ← hval], fun he h => ?_⟩
                      simp only [ObjAcc.mergeOutcome, hv, ↓reduceIte, a0, List.nil_append]
                      exact hag he hv
                    · have hvF : out.valid = false := Bool.eq_false_iff.mpr hv
                      rw [hvF] at hval
                      exact ⟨_, rfl, by simp [ObjAcc.mergeOutcome, hvF, ← hval], fun _ h => by simp [ObjAcc.mergeOutcome, hvF] at h⟩
                rcases hS1 with ⟨a1, ha1, hv1, hag1⟩
                have ha2 : evalDynamicRefStep reg (evalFuel reg K) ctx o v a1 = .ok a1 := by
                  unfold evalDynamicRefStep
                  by_cases hc : ctx.spec.vocabularies.core = true <;> simp [hc, hDynNone]
                cases happ : spec.vocabularies.applicator with
                | false =>
                  have hcApp : ctx.spec.vocabularies.applicator = false := by rw [hCtxSpec]; exact happ
                  refine ⟨a1, a1, a1, a1, a1, a1, a1, ha1, ha2,
                    by simp [evalAllOfStep, hcApp], by simp [evalAnyOfStep, hcApp],
                    by simp [evalOneOfStep, hcApp], by simp [evalNotStep, hcApp],
                    by simp [evalIfThenElseStep, hcApp], ?_, ?_⟩
                  · simp only [Bool.not_false, ↓reduceIte, Bool.and_true]; exact hv1
                  · simp only [Bool.not_false, ↓reduceIte]; exact hag1
                | true =>
                  have hcApp : ctx.spec.vocabularies.applicator = true := by rw [hCtxSpec]; exact happ
                  have hAllK : (o.allOf = none ∧ allOf' = none) ∨
                      ∃ ss tns, o.allOf = some ss ∧ allOf' = some tns ∧
                        PairwiseRelIdx (fun idx sub subTn => ∃ out,
                          evalFuel reg K (ctx.enterSubschema reg ["allOf", toString idx] sub) sub v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                    rcases hAllEv with h | ⟨ss, tns, hss, htns, hpw⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨ss, tns, hss, htns, pairwiseRelIdx_mono (fun _ _ _ ⟨o, ho, hp⟩ => ⟨o, evalFuel_mono_ok ho (by omega), hp⟩) hpw⟩
                  have hAnyK : (o.anyOf = none ∧ anyOf' = none) ∨
                      ∃ ss tns, o.anyOf = some ss ∧ anyOf' = some tns ∧
                        PairwiseRelIdx (fun idx sub subTn => ∃ out,
                          evalFuel reg K (ctx.enterSubschema reg ["anyOf", toString idx] sub) sub v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                    rcases hAnyEv with h | ⟨ss, tns, hss, htns, hpw⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨ss, tns, hss, htns, pairwiseRelIdx_mono (fun _ _ _ ⟨o, ho, hp⟩ => ⟨o, evalFuel_mono_ok ho (by omega), hp⟩) hpw⟩
                  have hOneK : (o.oneOf = none ∧ oneOf' = none) ∨
                      ∃ ss tns, o.oneOf = some ss ∧ oneOf' = some tns ∧
                        PairwiseRelIdx (fun idx sub subTn => ∃ out,
                          evalFuel reg K (ctx.enterSubschema reg ["oneOf", toString idx] sub) sub v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel subTn v effTrack).2.agrees v out.annotations ctx.instanceLocation)) 0 ss tns := by
                    rcases hOneEv with h | ⟨ss, tns, hss, htns, hpw⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨ss, tns, hss, htns, pairwiseRelIdx_mono (fun _ _ _ ⟨o, ho, hp⟩ => ⟨o, evalFuel_mono_ok ho (by omega), hp⟩) hpw⟩
                  have hNotK : (o.«not» = none ∧ not' = none) ∨
                      ∃ ns nt, o.«not» = some ns ∧ not' = some nt ∧
                        ∃ out, evalFuel reg K (ctx.enterSubschema reg ["not"] ns) ns v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel nt v false).1 := by
                    rcases hNotEv with h | ⟨ns, nt, hns, hnt', out, ho, hv⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨ns, nt, hns, hnt', out, evalFuel_mono_ok ho (by omega), hv⟩
                  have hIteK : (o.«if» = none ∧ if' = none) ∨
                      ∃ iS iT, o.«if» = some iS ∧ if' = some iT ∧
                        (∃ out, evalFuel reg K (ctx.enterSubschema reg ["if"] iS) iS v = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel iT v effTrack).1 ∧
                          (effTrack = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel iT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) ∧
                        ((o.«then» = none ∧ then' = none) ∨
                          ∃ tS tT, o.«then» = some tS ∧ then' = some tT ∧
                            ∃ out, evalFuel reg K (ctx.enterSubschema reg ["then"] tS) tS v = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).1 ∧
                              (effTrack = true → out.valid = true →
                                (evalTableNode prog.nodes prog.maxRank inPlaceFuel tT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) ∧
                        ((o.«else» = none ∧ else' = none) ∨
                          ∃ eS eT, o.«else» = some eS ∧ else' = some eT ∧
                            ∃ out, evalFuel reg K (ctx.enterSubschema reg ["else"] eS) eS v = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).1 ∧
                              (effTrack = true → out.valid = true →
                                (evalTableNode prog.nodes prog.maxRank inPlaceFuel eT v effTrack).2.agrees v out.annotations ctx.instanceLocation)) := by
                    rcases hIteEv with h | ⟨iS, iT, hiS, hiT, ⟨oI, hoI, hvI, hagI⟩, hTh, hEl⟩
                    · exact Or.inl h
                    · refine Or.inr ⟨iS, iT, hiS, hiT, ⟨oI, evalFuel_mono_ok hoI (by omega), hvI, hagI⟩, ?_, ?_⟩
                      · rcases hTh with h | ⟨tS, tT, htS, htT, oT, hoT, hvT, hagT⟩
                        · exact Or.inl h
                        · exact Or.inr ⟨tS, tT, htS, htT, oT, evalFuel_mono_ok hoT (by omega), hvT, hagT⟩
                      · rcases hEl with h | ⟨eS, eT, heS, heT, oE, hoE, hvE, hagE⟩
                        · exact Or.inl h
                        · exact Or.inr ⟨eS, eT, heS, heT, oE, evalFuel_mono_ok hoE (by omega), hvE, hagE⟩
                  rcases evalLogical_steps_table hcApp hAllK hAnyK hOneK hNotK hIteK a1 rRef.2 hag1 with
                    ⟨a3, a4, a5, a6, a7, ha3, ha4, ha5, ha6, ha7, hv7, hag7⟩
                  refine ⟨a1, a1, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ?_, ?_⟩
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hv7, hv1]
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hag7
              -- Helper to wrap final `evalObjBody` result at fuel `K` into `EvaluatesTo`
              let objNode : TableNode :=
                .obj {
                  checkValidation := spec.vocabularies.validation
                  checkApplicator := spec.vocabularies.applicator
                  checkUnevaluated := spec.vocabularies.unevaluated
                  hasTypeCheck := o.«type».isSome
                  typeMask := match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts
                  enum? := o.«enum».map compileEnum
                  const? := o.«const»
                  multipleOf? := o.multipleOf
                  maximum? := o.maximum
                  exclusiveMaximum? := o.exclusiveMaximum
                  minimum? := o.minimum
                  exclusiveMinimum? := o.exclusiveMinimum
                  minLength? := o.minLength
                  maxLength? := o.maxLength
                  pattern? := o.pattern.map compileRegex
                  maxItems? := o.maxItems
                  minItems? := o.minItems
                  uniqueItems := o.uniqueItems == some true
                  maxProperties? := o.maxProperties
                  minProperties? := o.minProperties
                  required? := o.required
                  dependentRequired? := o.dependentRequired
                  ref? := refId?
                  allOf? := allOf'
                  anyOf? := anyOf'
                  oneOf? := oneOf'
                  not? := not'
                  ifThenElse? := if'.map fun iS => (iS, then', else')
                  prefixItems? := pre'
                  items? := items'.map fun itS => (match o.prefixItems with | some ps => ps.length | none => 0, itS)
                  contains? := cont'.map fun cS => (cS, if spec.vocabularies.validation then o.minContains.getD 1 else 1, if spec.vocabularies.validation then o.maxContains else none)
                  dependentSchemas? := dep'
                  properties? := props'
                  patternProperties := (patProps'.getD []).map fun p => (compileRegex p.1, p.2)
                  additionalProperties? := addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)
                  propertyNames? := pn'
                  unevaluatedItems? := ui'
                  unevaluatedProperties? := up'
                  needsFieldLookup := o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome
                  hasObjFieldScan := !((patProps'.getD []).map fun p => (compileRegex p.1, p.2)).isEmpty ||
                    (addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)).isSome || pn'.isSome
                  hasUneval := ui'.isSome || up'.isSome
                }
              have hFinish : ∀ (K : Nat) (acc : ObjAcc),
                  evalObjBody reg (evalFuel reg K) ctx o v = .ok acc →
                  acc.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel objNode v needTrack).1 →
                  (needTrack = true → acc.valid = true →
                    (evalTableNode prog.nodes prog.maxRank inPlaceFuel objNode v needTrack).2.agrees v acc.annots ctx.instanceLocation) →
                  ∃ out, EvaluatesTo reg ctx (.obj o) v out ∧
                    out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel objNode v needTrack).1 ∧
                    (needTrack = true → out.valid = true →
                      (evalTableNode prog.nodes prog.maxRank inPlaceFuel objNode v needTrack).2.agrees v out.annotations ctx.instanceLocation) := by
                intro K acc hbody hval htr
                refine ⟨if acc.valid then EvalOutcome.pass (acc.annots ++ collectDirectAnnotations ctx o v) else EvalOutcome.fail acc.errors,
                  ⟨K + 1, by rw [evalFuel, evalNode, hbody]; rfl⟩, ?_, ?_⟩
                · cases hv : acc.valid with
                  | true => simp only [↓reduceIte, EvalOutcome.pass]; rw [← hv, hval]
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, EvalOutcome.fail]; rw [← hv, hval]
                · intro hnt houtV
                  cases hv : acc.valid with
                  | false => simp [hv, EvalOutcome.fail] at houtV
                  | true =>
                    simp only [↓reduceIte, EvalOutcome.pass]
                    have hag := htr hnt hv
                    rcases collectDirectAnnotations_irrel ctx o v hUnkFalse ctx.instanceLocation with ⟨hirrP, hirrI⟩
                    exact LocalTrack.agrees_append_irrel hag hirrP hirrI
              have hValEq := evalValidation_table_eq spec.vocabularies o v
              have hA0Val : (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty =
                  evalValidationB spec.vocabularies o v := by
                rw [collectValidationErrors_isEmpty_iff, hCtxSpec]
              -- Now dispatch on `v`!
              cases v with
              | null =>
                rcases hRun1to7 kBase (Nat.le_refl _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, _⟩
                have hEffF : effTrack = false := rfl
                simp only [hEffF, evalTableRef_snd_false] at hv7
                rcases evalStep_nonArr_eq reg (evalFuel reg kBase) ctx o .null a7 (fun _ h => by cases h) with ⟨h9, h10, h11, h16⟩
                rcases evalStep_nonObj_eq reg (evalFuel reg kBase) ctx o .null a7 (fun _ h => by cases h) with ⟨h8, h12, h13, h14, h15, h17⟩
                have hbody : evalObjBody reg (evalFuel reg kBase) ctx o .null = .ok a7 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind,
                      h8, StepResult.bind, h9, StepResult.bind, h10, StepResult.bind, h11, StepResult.bind,
                      h12, StepResult.bind, h13, StepResult.bind, h14, StepResult.bind, h15, StepResult.bind,
                      h16, StepResult.bind, h17]
                apply hFinish kBase a7 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hv7 hValEq; simp only [Bool.and_true] at hValEq
                  rw [hv7, hA0Val, ← hValEq]
                  exact (bif2_app_fst _ _ _ _).symm
                · intro _ _; trivial
              | bool b =>
                rcases hRun1to7 kBase (Nat.le_refl _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, _⟩
                have hEffF : effTrack = false := rfl
                simp only [hEffF, evalTableRef_snd_false] at hv7
                rcases evalStep_nonArr_eq reg (evalFuel reg kBase) ctx o (.bool b) a7 (fun _ h => by cases h) with ⟨h9, h10, h11, h16⟩
                rcases evalStep_nonObj_eq reg (evalFuel reg kBase) ctx o (.bool b) a7 (fun _ h => by cases h) with ⟨h8, h12, h13, h14, h15, h17⟩
                have hbody : evalObjBody reg (evalFuel reg kBase) ctx o (.bool b) = .ok a7 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind,
                      h8, StepResult.bind, h9, StepResult.bind, h10, StepResult.bind, h11, StepResult.bind,
                      h12, StepResult.bind, h13, StepResult.bind, h14, StepResult.bind, h15, StepResult.bind,
                      h16, StepResult.bind, h17]
                apply hFinish kBase a7 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hv7 hValEq; simp only [Bool.and_true] at hValEq
                  rw [hv7, hA0Val, ← hValEq]
                  exact (bif2_app_fst _ _ _ _).symm
                · intro _ _; trivial
              | num n =>
                rcases hRun1to7 kBase (Nat.le_refl _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, _⟩
                have hEffF : effTrack = false := rfl
                simp only [hEffF, evalTableRef_snd_false] at hv7
                rcases evalStep_nonArr_eq reg (evalFuel reg kBase) ctx o (.num n) a7 (fun _ h => by cases h) with ⟨h9, h10, h11, h16⟩
                rcases evalStep_nonObj_eq reg (evalFuel reg kBase) ctx o (.num n) a7 (fun _ h => by cases h) with ⟨h8, h12, h13, h14, h15, h17⟩
                have hbody : evalObjBody reg (evalFuel reg kBase) ctx o (.num n) = .ok a7 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind,
                      h8, StepResult.bind, h9, StepResult.bind, h10, StepResult.bind, h11, StepResult.bind,
                      h12, StepResult.bind, h13, StepResult.bind, h14, StepResult.bind, h15, StepResult.bind,
                      h16, StepResult.bind, h17]
                apply hFinish kBase a7 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hv7 hValEq
                  rw [hv7, hA0Val, ← hValEq]
                  exact (bif3_app_fst _ _ _ _ _).symm
                · intro _ _; trivial
              | str sVal =>
                rcases hRun1to7 kBase (Nat.le_refl _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, _⟩
                have hEffF : effTrack = false := rfl
                simp only [hEffF, evalTableRef_snd_false] at hv7
                rcases evalStep_nonArr_eq reg (evalFuel reg kBase) ctx o (.str sVal) a7 (fun _ h => by cases h) with ⟨h9, h10, h11, h16⟩
                rcases evalStep_nonObj_eq reg (evalFuel reg kBase) ctx o (.str sVal) a7 (fun _ h => by cases h) with ⟨h8, h12, h13, h14, h15, h17⟩
                have hbody : evalObjBody reg (evalFuel reg kBase) ctx o (.str sVal) = .ok a7 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind,
                      h8, StepResult.bind, h9, StepResult.bind, h10, StepResult.bind, h11, StepResult.bind,
                      h12, StepResult.bind, h13, StepResult.bind, h14, StepResult.bind, h15, StepResult.bind,
                      h16, StepResult.bind, h17]
                apply hFinish kBase a7 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hv7 hValEq
                  rw [hv7, hA0Val, ← hValEq]
                  exact (bif3_app_fst _ _ _ _ _).symm
                · intro _ _; trivial
              | arr xs =>
                -- Array witnesses (`prefixItems`, `items`, `contains`, `unevaluatedItems`)
                have hItemLt : ∀ (j : Nat) (item : Value), xs[j]? = some item → item.size < (Value.arr xs).size :=
                  fun _ item hget => Value.size_lt_arr (List.mem_of_getElem? hget)
                have hPreEv : ∃ kPre, (o.prefixItems = none ∧ pre' = none) ∨
                    ∃ ps tns, o.prefixItems = some ps ∧ pre' = some tns ∧
                      PairwiseRelIdx (fun idx sub subTn => ∀ item, xs[idx]? = some item →
                        ∃ out, evalFuel reg kPre ((ctx.enterSubschema reg ["prefixItems", toString idx] sub).withInstanceLoc
                          (ctx.instanceLocation.pushIndex idx)) sub item = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank subTn item false).1) 0 ps tns := by
                  rcases optMapOptH_some' heqPre with ⟨h1, h2⟩ | ⟨ps, hps, tns, htns, hmap⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [htns] at hRkPre
                    rcases listMapOptH_pairwiseIdx_opt_fuel (reg := reg) (fullXs := xs)
                        (fctx := fun idx sub => (ctx.enterSubschema reg ["prefixItems", toString idx] sub).withInstanceLoc (ctx.instanceLocation.pushIndex idx))
                        (P := fun _ _ subTn item out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank subTn item false).1)
                        hmap 0 (fun idx sub hsub subTn hc hmemT item hget =>
                          hDescSub ["prefixItems", toString idx] (ctx.instanceLocation.pushIndex idx) sub subTn item
                            (hItemLt idx item hget)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hps, listHasUneval_mem hsub hu]))
                            hc (checkListRank_mem hRkPre subTn hmemT)) with ⟨kPre, hpw⟩
                    exact ⟨kPre, Or.inr ⟨ps, tns, hps, htns, hpw⟩⟩
                have hItEv : ∃ kIt, (o.items = none ∧ items' = none) ∨
                    ∃ itS itTn, o.items = some itS ∧ items' = some itTn ∧
                      ∀ (j : Nat) (x : Value), xs[j]? = some x →
                        ∃ out, evalFuel reg kIt ((ctx.enterSubschema reg ["items"] itS).withInstanceLoc
                          (ctx.instanceLocation.pushIndex j)) itS x = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank itTn x false).1 := by
                  rcases optMapOptH_some' heqIt with ⟨h1, h2⟩ | ⟨itS, hitS, itTn, hitTn, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hitTn] at hRkIt
                    simp only [Option.map_some] at hRkIt
                    rcases evaluatesTo_exists_fuel_idx (reg := reg)
                        (fctx := fun idx _ => (ctx.enterSubschema reg ["items"] itS).withInstanceLoc (ctx.instanceLocation.pushIndex idx))
                        (fs := fun _ _ => itS) (fv := fun _ x => x)
                        (P := fun _ x out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank itTn x false).1)
                        xs 0 (fun j x hget => by
                          simp only [Nat.zero_add]
                          exact hDescSub ["items"] (ctx.instanceLocation.pushIndex j) itS itTn x (hItemLt j x hget)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hitS, hu]))
                            hc hRkIt) with ⟨kIt, hkIt⟩
                    exact ⟨kIt, Or.inr ⟨itS, itTn, hitS, hitTn, fun j x hget => by simpa using hkIt j x hget⟩⟩
                have hContEv : ∃ kCont, (o.contains = none ∧ cont' = none) ∨
                    ∃ cS cTn, o.contains = some cS ∧ cont' = some cTn ∧
                      ∀ (j : Nat) (x : Value), xs[j]? = some x →
                        ∃ out, evalFuel reg kCont ((ctx.enterSubschema reg ["contains"] cS).withInstanceLoc
                          (ctx.instanceLocation.pushIndex j)) cS x = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank cTn x false).1 := by
                  rcases optMapOptH_some' heqCont with ⟨h1, h2⟩ | ⟨cS, hcS, cTn, hcTn, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hcTn] at hRkCont
                    simp only [Option.map_some] at hRkCont
                    rcases evaluatesTo_exists_fuel_idx (reg := reg)
                        (fctx := fun idx _ => (ctx.enterSubschema reg ["contains"] cS).withInstanceLoc (ctx.instanceLocation.pushIndex idx))
                        (fs := fun _ _ => cS) (fv := fun _ x => x)
                        (P := fun _ x out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank cTn x false).1)
                        xs 0 (fun j x hget => by
                          simp only [Nat.zero_add]
                          exact hDescSub ["contains"] (ctx.instanceLocation.pushIndex j) cS cTn x (hItemLt j x hget)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hcS, hu]))
                            hc hRkCont) with ⟨kCont, hkCont⟩
                    exact ⟨kCont, Or.inr ⟨cS, cTn, hcS, hcTn, fun j x hget => by simpa using hkCont j x hget⟩⟩
                have hUiEv : ∃ kUi, (o.unevaluatedItems = none ∧ ui' = none) ∨
                    ∃ uiS uiTn, o.unevaluatedItems = some uiS ∧ ui' = some uiTn ∧
                      ∀ (j : Nat) (x : Value), xs[j]? = some x →
                        ∃ out, evalFuel reg kUi ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
                          (ctx.instanceLocation.pushIndex j)) uiS x = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank uiTn x false).1 := by
                  rcases optMapOptH_some' heqUi with ⟨h1, h2⟩ | ⟨uiS, huiS, uiTn, huiTn, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [huiTn] at hRkUi
                    rcases evaluatesTo_exists_fuel_idx (reg := reg)
                        (fctx := fun idx _ => (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex idx))
                        (fs := fun _ _ => uiS) (fv := fun _ x => x)
                        (P := fun _ x out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank uiTn x false).1)
                        xs 0 (fun j x hget => by
                          simp only [Nat.zero_add]
                          exact hDescSub ["unevaluatedItems"] (ctx.instanceLocation.pushIndex j) uiS uiTn x (hItemLt j x hget)
                            (fun _ => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [huiS]))
                            hc hRkUi) with ⟨kUi, hkUi⟩
                    exact ⟨kUi, Or.inr ⟨uiS, uiTn, huiS, huiTn, fun j x hget => by simpa using hkUi j x hget⟩⟩
                rcases hPreEv with ⟨kPre, hPreEv⟩
                rcases hItEv with ⟨kIt, hItEv⟩
                rcases hContEv with ⟨kCont, hContEv⟩
                rcases hUiEv with ⟨kUi, hUiEv⟩
                let K := max kBase (max kPre (max kIt (max kCont kUi)))
                have hkPreK : kPre ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
                have hkItK : kIt ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
                have hkContK : kCont ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                have hkUiK : kUi ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                rcases hRun1to7 K (Nat.le_max_left _ _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, hag7⟩
                have hEffT : effTrack = trackHere := rfl
                simp only [hEffT] at hv7 hag7
                have ha8 := (evalStep_nonObj_eq reg (evalFuel reg K) ctx o (.arr xs) a7 (fun _ h => by cases h)).1
                let rRef := evalTableRef prog.nodes prog.maxRank inPlaceFuel refId? (.arr xs) trackHere
                let rLogRaw := evalTableLogical prog.nodes prog.maxRank inPlaceFuel allOf' anyOf' oneOf' not'
                  (if'.map fun iS => (iS, then', else')) (.arr xs) trackHere rRef.2
                let rPre := match (generalizing := false) pre' with
                  | none => (true, rLogRaw.2)
                  | some ps =>
                    let okP := evalTablePrefixItems prog.nodes prog.maxRank inPlaceFuel ps xs
                    bif okP then (true, if trackHere && ps.length > 0 && xs.length > 0 then rLogRaw.2.markPrefix (ps.length - 1) else rLogRaw.2)
                    else (false, LocalTrack.empty)
                let startIdx := match (generalizing := false) o.prefixItems with | some ps => ps.length | none => 0
                let rIt := match (generalizing := false) items'.map fun itS => (startIdx, itS) with
                  | none => (true, rPre.2)
                  | some (si, itS) =>
                    let okI := evalTableAllItems prog.nodes prog.maxRank inPlaceFuel itS (xs.drop si)
                    bif okI then (true, if trackHere && si < xs.length then rPre.2.markAllItems else rPre.2)
                    else (false, LocalTrack.empty)
                let minC := if spec.vocabularies.validation then o.minContains.getD 1 else 1
                let maxC? := if spec.vocabularies.validation then o.maxContains else none
                let rCont := match (generalizing := false) cont'.map fun cS => (cS, minC, maxC?) with
                  | none => (true, rIt.2)
                  | some (cS, mC, mxC?) => evalTableContains prog.nodes prog.maxRank inPlaceFuel cS mC mxC? 0 0 xs trackHere rIt.2
                let rApp := if !spec.vocabularies.applicator then (true, rRef.2)
                  else
                    bif !rLogRaw.1 then (false, LocalTrack.empty) else
                    bif !rPre.1 then (false, LocalTrack.empty) else
                    bif !rIt.1 then (false, LocalTrack.empty) else
                    rCont
                -- Steps 9-11 (`prefixItems`, `items`, `contains`)
                have hAppArr : ∃ a9 a10 a11,
                    evalPrefixItemsStep reg (evalFuel reg K) ctx o (.arr xs) a7 = .ok a9 ∧
                    evalItemsStep reg (evalFuel reg K) ctx o (.arr xs) a9 = .ok a10 ∧
                    evalContainsStep reg (evalFuel reg K) ctx o (.arr xs) a10 = .ok a11 ∧
                    a11.valid = ((collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o (.arr xs)).isEmpty && rRef.1 && rApp.1) ∧
                    (trackHere = true → a11.valid = true → rApp.2.agrees (.arr xs) a11.annots ctx.instanceLocation) := by
                  cases happ : spec.vocabularies.applicator with
                  | false =>
                    have hcApp : ctx.spec.vocabularies.applicator = false := by rw [hCtxSpec]; exact happ
                    refine ⟨a7, a7, a7, by simp [evalPrefixItemsStep, hcApp], by simp [evalItemsStep, hcApp],
                      by simp [evalContainsStep, hcApp], ?_, ?_⟩
                    · simpa [rApp, happ] using hv7
                    · simpa [rApp, happ] using hag7
                  | true =>
                    have hcApp : ctx.spec.vocabularies.applicator = true := by rw [hCtxSpec]; exact happ
                    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv7 hag7
                    -- Step 9: prefixItems
                    have hS9 : ∃ a9, evalPrefixItemsStep reg (evalFuel reg K) ctx o (.arr xs) a7 = .ok a9 ∧
                        a9.valid = (a7.valid && rPre.1) ∧
                        (trackHere = true → a9.valid = true → rPre.2.agrees (.arr xs) a9.annots ctx.instanceLocation) := by
                      rcases hPreEv with ⟨h1, h2⟩ | ⟨ps, tns, hps, htns, hpw⟩
                      · unfold evalPrefixItemsStep; simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, rPre, h2]
                        exact ⟨a7, rfl, by simp, fun hth hv => hag7 hth hv⟩
                      · have hpwK : PairwiseRelIdx (fun idx sub subTn => ∀ item, xs[idx]? = some item →
                            ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["prefixItems", toString idx] sub).withInstanceLoc
                              (ctx.instanceLocation.pushIndex idx)) sub item = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank subTn item false).1) 0 ps tns :=
                          pairwiseRelIdx_mono (fun _ _ _ hfn item hi => by
                            rcases hfn item hi with ⟨o, ho, hv⟩
                            exact ⟨o, evalFuel_mono_ok ho hkPreK, hv⟩) hpw
                        rcases foldStep_prefixItems_table (inPlaceFuel := inPlaceFuel) hpwK true none [] [] (fun _ => rfl) with
                          ⟨okP, m1, anP, erP, hfold, hokP, hirrP, hm1⟩
                        simp only [Bool.true_and, List.drop_zero, Nat.zero_add] at hokP hm1
                        have hlenEq : ps.length = tns.length := by
                          clear hps htns hpwK hfold hokP hirrP hm1
                          generalize (0 : Nat) = idx0 at hpw
                          induction hpw with | nil => rfl | cons _ _ ih => simp [ih]
                        have hstep : evalPrefixItemsStep reg (evalFuel reg K) ctx o (.arr xs) a7 =
                            .ok (if okP then
                              let acc1 := a7.addAnnots anP
                              match (generalizing := false) m1 with
                              | none => acc1
                              | some maxIdx =>
                                let annotVal : Value :=
                                  if ps.length ≥ xs.length then .bool true else .num (Decimal.ofNat maxIdx)
                                acc1.addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "prefixItems", annotVal⟩]
                            else { a7 with valid := false, errors := a7.errors ++ erP }) := by
                          unfold evalPrefixItemsStep
                          simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hps]
                          exact congrArg (StepResult.map _) hfold
                        rw [hstep]
                        clear hstep
                        simp only [rPre, htns]
                        cases hvP : okP with
                        | false =>
                          have hevP : evalTablePrefixItems prog.nodes prog.maxRank inPlaceFuel tns xs = false := by rw [← hokP, hvP]
                          exact ⟨_, rfl, by simp [hevP], fun _ h => by simp at h⟩
                        | true =>
                          have hevP : evalTablePrefixItems prog.nodes prog.maxRank inPlaceFuel tns xs = true := by rw [← hokP, hvP]
                          simp only [hevP, Bool.cond_true, ↓reduceIte]
                          by_cases hne : ps.length > 0 ∧ xs.length > 0
                          · have hmSome : m1 = some (min ps.length xs.length - 1) := by
                              rw [hm1]; simp [hne.1, hne.2]
                            rw [hmSome]
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hth hv9 i hi => ?_⟩
                            simp only [ObjAcc.addAnnots] at hv9 ⊢
                            have htrEq : (trackHere && decide (tns.length > 0) && decide (xs.length > 0)) = true := by
                              rw [← hlenEq]; simp [hth, hne.1, hne.2]
                            simp only [htrEq, ↓reduceIte, LocalTrack.isItemEval_markPrefix,
                              Annotation.isItemEvaluatedAt_append, hirrP, Bool.or_false]
                            have hag7' := hag7 hth hv9 i hi
                            by_cases hge : ps.length ≥ xs.length
                            · simp only [hge, ↓reduceIte, isItemEvaluatedAt_prefixBool, Bool.or_true]
                              have hle : i ≤ tns.length - 1 := by omega
                              simp [hle]
                            · simp only [hge, ↓reduceIte, isItemEvaluatedAt_prefixNum, ← hag7']
                              have hmin : min ps.length xs.length - 1 = tns.length - 1 := by omega
                              rw [hmin, Bool.or_comm]
                          · have hmNone : m1 = none := by
                              rw [hm1]
                              by_cases h1 : ps.length > 0 <;> by_cases h2 : xs.length > 0
                              · exact absurd ⟨h1, h2⟩ hne
                              · simp [h1, h2]
                              · simp [h1, h2]
                              · simp [h1, h2]
                            rw [hmNone]
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hth hv9 i hi => ?_⟩
                            simp only [ObjAcc.addAnnots] at hv9 ⊢
                            have htrF : (trackHere && decide (tns.length > 0) && decide (xs.length > 0)) = false := by
                              rw [← hlenEq]
                              by_cases h1 : ps.length > 0 <;> by_cases h2 : xs.length > 0
                              · exact absurd ⟨h1, h2⟩ hne
                              · simp [h1, h2]
                              · simp [h1, h2]
                              · simp [h1, h2]
                            simp only [htrF, Bool.false_eq_true, ↓reduceIte,
                              Annotation.isItemEvaluatedAt_append, hirrP, Bool.or_false]
                            exact hag7 hth hv9 i hi
                    rcases hS9 with ⟨a9, ha9, hv9, hag9⟩
                    -- Step 10: items
                    have hS10 : ∃ a10, evalItemsStep reg (evalFuel reg K) ctx o (.arr xs) a9 = .ok a10 ∧
                        a10.valid = (a9.valid && rIt.1) ∧
                        (trackHere = true → a10.valid = true → rIt.2.agrees (.arr xs) a10.annots ctx.instanceLocation) := by
                      rcases hItEv with ⟨h1, h2⟩ | ⟨itS, itTn, hitS, hitTn, hfn⟩
                      · unfold evalItemsStep; simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, rIt, h2, Option.map_none]
                        exact ⟨a9, rfl, by simp, fun hth hv => hag9 hth hv⟩
                      · have hfnK : ∀ (j : Nat) (x : Value), xs[j]? = some x →
                            ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["items"] itS).withInstanceLoc (ctx.instanceLocation.pushIndex (0 + j))) itS x = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank itTn x false).1 := by
                          intro j x hget; rcases hfn j x hget with ⟨o, ho, hv⟩
                          exact ⟨o, by simpa using evalFuel_mono_ok ho hkItK, hv⟩
                        rcases foldStep_items_table (startIdx := match (generalizing := false) o.prefixItems with | some ps => ps.length | none => 0) xs 0 true false [] [] hfnK (fun _ => rfl) with
                          ⟨okI, appI, anI, erI, hfold, hokI, happI, hirrI⟩
                        simp only [Bool.true_and, Nat.sub_zero, Bool.false_or, Nat.zero_add] at hokI happI
                        have hstep : evalItemsStep reg (evalFuel reg K) ctx o (.arr xs) a9 =
                            .ok (if okI then
                              let acc1 := a9.addAnnots anI
                              if appI then acc1.addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "items", .bool true⟩]
                              else acc1
                            else { a9 with valid := false, errors := a9.errors ++ erI }) := by
                          unfold evalItemsStep
                          simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hitS]
                          exact congrArg (StepResult.map _) hfold
                        rw [hstep]
                        clear hstep
                        simp only [rIt, hitTn, Option.map_some]
                        have hAppEq : appI = decide (startIdx < xs.length) := by
                          rw [happI]
                          dsimp only [startIdx]
                          cases xs with
                          | nil => simp
                          | cons _ _ => simp
                        cases hvI : okI with
                        | false =>
                          have hevI : evalTableAllItems prog.nodes prog.maxRank inPlaceFuel itTn (xs.drop startIdx) = false := by rw [← hokI, hvI]
                          exact ⟨_, rfl, by simp [hevI], fun _ h => by simp at h⟩
                        | true =>
                          have hevI : evalTableAllItems prog.nodes prog.maxRank inPlaceFuel itTn (xs.drop startIdx) = true := by rw [← hokI, hvI]
                          simp only [hevI, Bool.cond_true, ↓reduceIte]
                          by_cases hlt : startIdx < xs.length
                          · have happT : appI = true := by rw [hAppEq]; exact decide_eq_true hlt
                            simp only [happT, ↓reduceIte]
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hth hv10 i _ => ?_⟩
                            simp only [hth, decide_eq_true hlt, Bool.and_self, ↓reduceIte,
                              LocalTrack.isItemEval_markAllItems, ObjAcc.addAnnots,
                              Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_itemsBool, Bool.or_true]
                          · have happF : appI = false := by rw [hAppEq]; exact decide_eq_false hlt
                            simp only [happF, Bool.false_eq_true, ↓reduceIte]
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hth hv10 i hi => ?_⟩
                            simp only [ObjAcc.addAnnots] at hv10 ⊢
                            simp only [decide_eq_false hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                              Annotation.isItemEvaluatedAt_append, hirrI, Bool.or_false]
                            exact hag9 hth hv10 i hi
                    rcases hS10 with ⟨a10, ha10, hv10, hag10⟩
                    -- Step 11: contains
                    have hS11 : ∃ a11, evalContainsStep reg (evalFuel reg K) ctx o (.arr xs) a10 = .ok a11 ∧
                        a11.valid = (a10.valid && rCont.1) ∧
                        (trackHere = true → a11.valid = true → rCont.2.agrees (.arr xs) a11.annots ctx.instanceLocation) := by
                      unfold evalContainsStep
                      simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rcases hContEv with ⟨h1, h2⟩ | ⟨cS, cTn, hcS, hcTn, hfn⟩
                      · rw [h1]; simp only [rCont, h2, Option.map_none]; exact ⟨a10, rfl, by simp, fun hth hv => hag10 hth hv⟩
                      · rw [hcS]; dsimp only
                        have hfnK : ∀ (j : Nat) (x : Value), xs[j]? = some x →
                            ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["contains"] cS).withInstanceLoc (ctx.instanceLocation.pushIndex (0 + j))) cS x = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank cTn x false).1 := by
                          intro j x hget; rcases hfn j x hget with ⟨o, ho, hv⟩
                          exact ⟨o, by simpa using evalFuel_mono_ok ho hkContK, hv⟩
                        rcases foldStep_contains_table (inPlaceFuel := inPlaceFuel) (minC := minC) (maxC? := maxC?) (needTrack := trackHere)
                            xs 0 [] [] rIt.2 rIt.2 hfnK (fun _ => rfl) (fun _ _ => by simp) with
                          ⟨idxs1, anC, hfold, _, hirrC, hokC, htrC⟩
                        simp only [List.length_nil] at hokC htrC
                        rw [hfold]; simp only [StepResult.map, hCtxSpec]
                        simp only [rCont, hcTn, Option.map_some]
                        have hRunCont : ∀ (mC : Nat) (mxC? : Option Nat),
                            minC = mC → maxC? = mxC? →
                            ∃ a11,
                              StepResult.ok
                                (if (decide (idxs1.length ≥ mC) && match mxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) = true then
                                  (a10.addAnnots anC).addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "contains", .arr (idxs1.map fun i => .num (Decimal.ofNat i))⟩]
                                else
                                  a10.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "contains",
                                    s!"contains matched {idxs1.length} items (expected min={mC})", []⟩) = .ok a11 ∧
                              a11.valid = (a10.valid && (evalTableContains prog.nodes prog.maxRank inPlaceFuel cTn minC maxC? 0 0 xs trackHere rIt.2).1) ∧
                              (trackHere = true → a11.valid = true → (evalTableContains prog.nodes prog.maxRank inPlaceFuel cTn minC maxC? 0 0 xs trackHere rIt.2).2.agrees (.arr xs) a11.annots ctx.instanceLocation) := by
                          intro mC mxC?
                          cases hcc : (decide (idxs1.length ≥ mC) && match mxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) with
                          | false =>
                            intro hmC hmxC
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            have hcc' : (decide (idxs1.length ≥ minC) && match (generalizing := false) maxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) = false := by
                              rw [hmC, hmxC]; exact hcc
                            rw [← hokC, hcc']
                            exact ⟨_, rfl, by simp [ObjAcc.addError], fun _ h => by simp [ObjAcc.addError] at h⟩
                          | true =>
                            intro hmC hmxC
                            simp only [↓reduceIte]
                            have hcc' : (decide (idxs1.length ≥ minC) && match (generalizing := false) maxC? with | none => true | some maxC => decide (idxs1.length ≤ maxC)) = true := by
                              rw [hmC, hmxC]; exact hcc
                            refine ⟨_, rfl, ?_, fun hth hv11 i hi => ?_⟩
                            · rw [← hokC, hcc']; simp [ObjAcc.addAnnots]
                            · simp only [ObjAcc.addAnnots] at hv11 ⊢
                              rw [htrC hth hcc' i, hag10 hth hv11 i hi]
                              simp only [Annotation.isItemEvaluatedAt_append, hirrC, Bool.or_false,
                                isItemEvaluatedAt_containsArr]
                        exact hRunCont minC maxC? rfl rfl
                    rcases hS11 with ⟨a11, ha11, hv11, hag11⟩
                    refine ⟨a9, a10, a11, ha9, ha10, ha11, ?_, ?_⟩
                    · simp only [rApp, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [hv11, hv10, hv9, hv7]
                      cases rLogRaw.1 <;> cases rPre.1 <;> cases rIt.1 <;> simp [rRef, Bool.and_assoc]
                    · intro hth hv11'
                      simp only [rApp, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hv10' : a10.valid = true := by rw [hv11] at hv11'; exact (Bool.and_eq_true _ _ |>.mp hv11').1
                      have hv9' : a9.valid = true := by rw [hv10] at hv10'; exact (Bool.and_eq_true _ _ |>.mp hv10').1
                      have hv7' : a7.valid = true := by rw [hv9] at hv9'; exact (Bool.and_eq_true _ _ |>.mp hv9').1
                      have hrIt : rIt.1 = true := by rw [hv10] at hv10'; exact (Bool.and_eq_true _ _ |>.mp hv10').2
                      have hrPre : rPre.1 = true := by rw [hv9] at hv9'; exact (Bool.and_eq_true _ _ |>.mp hv9').2
                      have hrLog : rLogRaw.1 = true := by rw [hv7] at hv7'; exact (Bool.and_eq_true _ _ |>.mp hv7').2
                      simp only [hrLog, hrPre, hrIt, Bool.not_true, Bool.cond_false]
                      exact hag11 hth hv11'
                rcases hAppArr with ⟨a9, a10, a11, ha9, ha10, ha11, hv11, hag11⟩
                rcases evalStep_nonObj_eq reg (evalFuel reg K) ctx o (.arr xs) a11 (fun _ h => by cases h) with ⟨_, ha12, ha13, ha14, ha15, _⟩
                -- Step 16: unevaluatedItems
                let rUneval := evalTableArrUneval prog.nodes prog.maxRank inPlaceFuel spec.vocabularies.unevaluated ui' xs needTrack rApp.2
                have hS16 : ∃ a16, evalUnevaluatedItemsStep reg (evalFuel reg K) ctx o (.arr xs) a11 = .ok a16 ∧
                    a16.valid = (a11.valid && rUneval.1) ∧
                    (needTrack = true → a16.valid = true → rUneval.2.agrees (.arr xs) a16.annots ctx.instanceLocation) := by
                  unfold evalUnevaluatedItemsStep
                  cases hun : spec.vocabularies.unevaluated with
                  | false =>
                    have hcUn : ctx.spec.vocabularies.unevaluated = false := by rw [hCtxSpec]; exact hun
                    simp only [hcUn, Bool.not_false, ↓reduceIte, rUneval, evalTableArrUneval, hun]
                    exact ⟨a11, rfl, by simp, fun hnt hv => hag11 (by simp [trackHere, hnt]) hv⟩
                  | true =>
                    have hcUn : ctx.spec.vocabularies.unevaluated = true := by rw [hCtxSpec]; exact hun
                    simp only [hcUn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rUneval, evalTableArrUneval, hun]
                    rcases hUiEv with ⟨h1, h2⟩ | ⟨uiS, uiTn, huiS, huiTn, hfn⟩
                    · rw [h1, h2]; exact ⟨a11, rfl, by simp, fun hnt hv => hag11 (by simp [trackHere, hnt]) hv⟩
                    · rw [huiS, huiTn]; dsimp only
                      have hfnK : ∀ (j : Nat) (x : Value), xs[j]? = some x →
                          ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex (0 + j))) uiS x = .ok out ∧
                            out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank uiTn x false).1 := by
                        intro j x hget; rcases hfn j x hget with ⟨o, ho, hv⟩
                        exact ⟨o, by simpa using evalFuel_mono_ok ho hkUiK, hv⟩
                      have hthUi : trackHere = true := by simp [trackHere, hun, hasUnevalNode, huiTn]
                      by_cases hv11' : a11.valid = true
                      · have hag11' : ∀ j < xs.length, rApp.2.isItemEval (0 + j) = Annotation.isItemEvaluatedAt a11.annots ctx.instanceLocation (0 + j) :=
                          fun j hj => by simpa using hag11 hthUi hv11' j hj
                        rcases foldStep_unevalItems_table xs 0 true false [] [] hfnK hag11' (fun _ => rfl) with
                          ⟨okU, appU, anU, erU, hfold, hokU, hirrU, happU⟩
                        simp only [Bool.true_and] at hokU
                        rw [hfold]; simp only [StepResult.map]
                        cases hvU : okU with
                        | false =>
                          have hevU : evalTableUnevalItems prog.nodes prog.maxRank inPlaceFuel uiTn rApp.2 0 xs = false := by rw [← hokU, hvU]
                          exact ⟨_, rfl, by simp [hevU], fun _ h => by simp at h⟩
                        | true =>
                          have hevU : evalTableUnevalItems prog.nodes prog.maxRank inPlaceFuel uiTn rApp.2 0 xs = true := by rw [← hokU, hvU]
                          simp only [hevU, Bool.cond_true, ↓reduceIte]
                          cases happU' : appU with
                          | true =>
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hnt _ i _ => ?_⟩
                            simp only [hnt, ↓reduceIte, LocalTrack.isItemEval_markAllItems, ObjAcc.addAnnots,
                              Annotation.isItemEvaluatedAt_append, isItemEvaluatedAt_unevalItemsBool, Bool.or_true]
                          | false =>
                            refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hnt _ i hi => ?_⟩
                            simp only [hnt, Bool.false_eq_true, ↓reduceIte, LocalTrack.isItemEval_markAllItems, ObjAcc.addAnnots,
                              Annotation.isItemEvaluatedAt_append, hirrU, Bool.or_false]
                            have hallEv := happU happU' i hi
                            simp only [Nat.zero_add] at hallEv
                            exact hallEv.symm
                      · -- When `a11.valid = false`, we still need `.ok a16` with `a16.valid = false`!
                        have hFoldFail : ∀ (ys : List Value) (idx0 : Nat) (ok0 app0 : Bool) (an0 : List Annotation) (er0 : List ValidationError),
                            (∀ (j : Nat) (x : Value), ys[j]? = some x →
                              ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex (idx0 + j))) uiS x = .ok out) →
                            ∃ st, foldStepIdx (fun (ok, app, an, er) i item =>
                              if Annotation.isItemEvaluatedAt a11.annots ctx.instanceLocation i then .ok (ok, app, an, er)
                              else
                                let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex i)
                                (evalFuel reg K subCtx uiS item).map fun res =>
                                  if res.valid then (ok, true, an ++ res.annotations, er)
                                  else (false, true, an, er ++ res.errors)) idx0 (ok0, app0, an0, er0) ys = .ok st := by
                          intro ys; induction ys with
                          | nil => intro idx0 ok0 app0 an0 er0 _; exact ⟨_, rfl⟩
                          | cons y r ihy =>
                            intro idx0 ok0 app0 an0 er0 hfy
                            simp only [foldStepIdx]
                            have hfyR : ∀ (j : Nat) (x : Value), r[j]? = some x →
                                ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc (ctx.instanceLocation.pushIndex ((idx0 + 1) + j))) uiS x = .ok out := by
                              intro j x hx
                              have h := hfy (j + 1) x hx
                              rw [show (idx0 + 1) + j = idx0 + (j + 1) by omega]
                              exact h
                            by_cases he : Annotation.isItemEvaluatedAt a11.annots ctx.instanceLocation idx0 = true
                            · simp only [he, ↓reduceIte, StepResult.bind]; exact ihy (idx0 + 1) ok0 app0 an0 er0 hfyR
                            · simp only [he]
                              rcases hfy 0 y rfl with ⟨out, hout⟩; simp only [Nat.add_zero] at hout
                              rw [hout]; simp only [StepResult.map, StepResult.bind]
                              cases out.valid <;> exact ihy (idx0 + 1) _ _ _ _ hfyR
                        rcases hFoldFail xs 0 true false [] [] (fun j x hget => by rcases hfnK j x hget with ⟨o, ho, _⟩; exact ⟨o, ho⟩) with
                          ⟨⟨okU, appU, anU, erU⟩, hfold⟩
                        dsimp only at hfold
                        rw [hfold]; simp only [StepResult.map]
                        have hv11F : a11.valid = false := Bool.eq_false_iff.mpr hv11'
                        cases okU <;> (try cases appU) <;>
                          exact ⟨_, rfl, by simp [ObjAcc.addAnnots, hv11F], fun _ h => by simp [ObjAcc.addAnnots, hv11F] at h⟩
                rcases hS16 with ⟨a16, ha16, hv16, hag16⟩
                have ha17 := (evalStep_nonObj_eq reg (evalFuel reg K) ctx o (.arr xs) a16 (fun _ h => by cases h)).2.2.2.2.2
                have hbody : evalObjBody reg (evalFuel reg K) ctx o (.arr xs) = .ok a16 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind, ha8, StepResult.bind,
                      ha9, StepResult.bind, ha10, StepResult.bind, ha11, StepResult.bind, ha12, StepResult.bind,
                      ha13, StepResult.bind, ha14, StepResult.bind, ha15, StepResult.bind, ha16, StepResult.bind, ha17]
                apply hFinish K a16 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hValEq
                  rw [hv16, hv11, hA0Val, ← hValEq]
                  exact (bif4_arr_fst _ _ _ _ _ _ _).symm
                · intro hnt hv16'
                  have hv11' : a11.valid = true := by rw [hv16] at hv16'; exact (Bool.and_eq_true _ _ |>.mp hv16').1
                  have hrUn : rUneval.1 = true := by rw [hv16] at hv16'; exact (Bool.and_eq_true _ _ |>.mp hv16').2
                  rw [hv11, hA0Val, ← hValEq] at hv11'
                  simp only [Bool.and_eq_true] at hv11'
                  rcases hv11' with ⟨⟨⟨hOkU, hOkArr⟩, hOkRef⟩, hOkApp⟩
                  rw [evalTableNode.eq_def]; dsimp only [objNode]
                  change (bif !(if !spec.vocabularies.validation then true else (if o.«type».isSome then checkTypeMask (match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts) (.arr xs) else true) && optBool (o.«enum».map compileEnum) (fun ce => checkCompiledEnum ce (.arr xs)) && optBool o.«const» (fun c => checkConstB c (.arr xs))) then (false, LocalTrack.empty) else bif !(if !spec.vocabularies.validation then true else optBool o.maxItems (fun k => decide (xs.length ≤ k)) && optBool o.minItems (fun k => decide (xs.length ≥ k)) && (if (o.uniqueItems == some true) then Value.allUniqueFast xs else true)) then (false, LocalTrack.empty) else bif !rRef.1 then (false, LocalTrack.empty) else bif !rApp.1 then (false, LocalTrack.empty) else bif !rUneval.1 then (false, LocalTrack.empty) else (true, if needTrack then rUneval.2 else LocalTrack.empty)).2.agrees (.arr xs) a16.annots ctx.instanceLocation
                  simp only [hOkU, hOkArr, hOkRef, hOkApp, hrUn, Bool.not_true, Bool.cond_false]
                  simp only [hnt, ↓reduceIte]
                  exact hag16 hnt hv16'
              | obj fs =>
                -- Object witnesses (`dependentSchemas`, `properties`, `patternProperties`, `additionalProperties`, `propertyNames`, `unevaluatedProperties`)
                have hValLt : ∀ kv ∈ fs, kv.2.size < (Value.obj fs).size :=
                  fun kv hkv => Value.size_lt_obj_val hkv
                have hKeyLt : ∀ kv ∈ fs, (Value.str kv.1).size < (Value.obj fs).size :=
                  fun kv hkv => Value.size_lt_obj_key hkv
                have hDepEv : ∃ kDep, (o.dependentSchemas = none ∧ dep' = none) ∨
                    ∃ deps depTns, o.dependentSchemas = some deps ∧ dep' = some depTns ∧
                      PairwiseRel (fun p q => p.1 = q.1 ∧ ∃ out,
                        evalFuel reg kDep (ctx.enterSubschema reg ["dependentSchemas", p.1] p.2) p.2 (.obj fs) = .ok out ∧
                        out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).1 ∧
                        (trackHere = true → out.valid = true →
                          (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).2.agrees (.obj fs) out.annotations ctx.instanceLocation)) deps depTns := by
                  rcases optMapOptH_some' heqDep with ⟨h1, h2⟩ | ⟨deps, hdeps, depTns, hdepTns, hmap⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hdepTns] at hRkDep
                    rcases assocMapOptH_pairwise_fuel (reg := reg)
                        (fctx := fun p => ctx.enterSubschema reg ["dependentSchemas", p.1] p.2)
                        (fv := fun _ => .obj fs)
                        (P := fun _ q out =>
                          out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).1 ∧
                          (trackHere = true → out.valid = true →
                            (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).2.agrees (.obj fs) out.annotations ctx.instanceLocation))
                        hmap (fun p hp b hc hmemT =>
                          hInPlaceSub ["dependentSchemas", p.1] p.2 b allowInPlacePure trackHere
                            (obj_size_dep_lt hdeps hp) hTrackHereInv
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hdeps, assocHasUneval_mem hp hu]))
                            hc (checkAssocRank_mem hRkDep (p.1, b) hmemT)) with ⟨kDep, hpw⟩
                    exact ⟨kDep, Or.inr ⟨deps, depTns, hdeps, hdepTns, hpw⟩⟩
                have hPropEv : ∃ kProp, (o.properties = none ∧ props' = none) ∨
                    ∃ props propsTn, o.properties = some props ∧ props' = some propsTn ∧
                      PairwiseRel (fun p q => p.1 = q.1 ∧ ∀ val, Value.lookupField fs p.1 = some val →
                        ∃ out, evalFuel reg kProp ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc
                          (ctx.instanceLocation.push p.1)) p.2 val = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 val false).1) props propsTn := by
                  rcases optMapOptH_some' heqProp with ⟨h1, h2⟩ | ⟨props, hprops, propsTn, hpropsTn, hmap⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hpropsTn] at hRkProp
                    rcases assocMapOptH_pairwise_opt_fuel (reg := reg) (fs := fs)
                        (fctx := fun p => (ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push p.1))
                        (P := fun _ q val out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 val false).1)
                        hmap (fun p hp b hc hmemT val hlk =>
                          hDescSub ["properties", p.1] (ctx.instanceLocation.push p.1) p.2 b val
                            (lookupFieldAdaptive_size_lt fs false p.1 val hlk)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hprops, assocHasUneval_mem hp hu]))
                            hc (checkAssocRank_mem hRkProp (p.1, b) hmemT)) with ⟨kProp, hpw⟩
                    exact ⟨kProp, Or.inr ⟨props, propsTn, hprops, hpropsTn, hpw⟩⟩
                have hPatEv : ∃ kPat, (o.patternProperties = none ∧ patProps' = none) ∨
                    ∃ pps ppsT, o.patternProperties = some pps ∧ patProps' = some ppsT ∧
                      PairwiseRel (fun p q => p.1 = q.1 ∧ ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
                        ∃ out, evalFuel reg kPat ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc
                          (ctx.instanceLocation.push kv.1)) p.2 kv.2 = .ok out ∧
                          out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 kv.2 false).1) pps ppsT := by
                  rcases optMapOptH_some' heqPat with ⟨h1, h2⟩ | ⟨pps, hpps, ppsT, hppsT, hmap⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hppsT] at hRkPat
                    simp only [Option.getD_some] at hRkPat
                    rcases assocMapOptH_pairwise_2d_fuel (reg := reg) (fs := fs)
                        (fctx := fun p kv => (ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc (ctx.instanceLocation.push kv.1))
                        (P := fun _ q kv out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 kv.2 false).1)
                        hmap (fun p hp b hc hmemT kv hkv _ =>
                          hDescSub ["patternProperties", p.1] (ctx.instanceLocation.push kv.1) p.2 b kv.2 (hValLt kv hkv)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hpps, assocHasUneval_mem hp hu]))
                            hc (checkPatRank_mem hRkPat (compileRegex p.1, b) (List.mem_map.mpr ⟨(p.1, b), hmemT, rfl⟩))) with ⟨kPat, hpw⟩
                    exact ⟨kPat, Or.inr ⟨pps, ppsT, hpps, hppsT, hpw⟩⟩
                have hAddEv : ∃ kAdd, (o.additionalProperties = none ∧ addProps' = none) ∨
                    ∃ addS addT, o.additionalProperties = some addS ∧ addProps' = some addT ∧
                      ∀ kv ∈ fs, ∃ out, evalFuel reg kAdd ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
                        (ctx.instanceLocation.push kv.1)) addS kv.2 = .ok out ∧
                        out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank addT kv.2 false).1 := by
                  rcases optMapOptH_some' heqAdd with ⟨h1, h2⟩ | ⟨addS, haddS, addT, haddT, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [haddT] at hRkAdd
                    simp only [Option.map_some] at hRkAdd
                    rcases evaluatesTo_exists_fuel (reg := reg)
                        (fctx := fun kv => (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc (ctx.instanceLocation.push kv.1))
                        (fs := fun _ => addS) (fv := fun kv => kv.2)
                        (P := fun kv out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank addT kv.2 false).1)
                        fs (fun kv hkv =>
                          hDescSub ["additionalProperties"] (ctx.instanceLocation.push kv.1) addS addT kv.2 (hValLt kv hkv)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [haddS, hu]))
                            hc hRkAdd) with ⟨kAdd, hkAdd⟩
                    exact ⟨kAdd, Or.inr ⟨addS, addT, haddS, haddT, hkAdd⟩⟩
                have hPnEv : ∃ kPn, (o.propertyNames = none ∧ pn' = none) ∨
                    ∃ pnS pnT, o.propertyNames = some pnS ∧ pn' = some pnT ∧
                      ∀ kv ∈ fs, ∃ out, evalFuel reg kPn (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str kv.1) = .ok out ∧
                        out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank pnT (.str kv.1) false).1 := by
                  rcases optMapOptH_some' heqPn with ⟨h1, h2⟩ | ⟨pnS, hpnS, pnT, hpnT, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hpnT] at hRkPn
                    rcases evaluatesTo_exists_fuel (reg := reg)
                        (fctx := fun _ => ctx.enterSubschema reg ["propertyNames"] pnS)
                        (fs := fun _ => pnS) (fv := fun kv => .str kv.1)
                        (P := fun kv out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank pnT (.str kv.1) false).1)
                        fs (fun kv hkv => by
                          have h1 := hDescSub ["propertyNames"] ctx.instanceLocation pnS pnT (.str kv.1) (hKeyLt kv hkv)
                            (fun hu => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hpnS, hu]))
                            hc hRkPn
                          have hCtxEq : (ctx.enterSubschema reg ["propertyNames"] pnS).withInstanceLoc ctx.instanceLocation =
                              ctx.enterSubschema reg ["propertyNames"] pnS := by
                            unfold EvalCtx.withInstanceLoc
                            cases h : ctx.enterSubschema reg ["propertyNames"] pnS
                            have hloc := enterSubschema_instanceLocation reg ctx ["propertyNames"] pnS
                            rw [h] at hloc; simp at hloc; subst hloc; rfl
                          rwa [hCtxEq] at h1) with ⟨kPn, hkPn⟩
                    exact ⟨kPn, Or.inr ⟨pnS, pnT, hpnS, hpnT, hkPn⟩⟩
                have hUpEv : ∃ kUp, (o.unevaluatedProperties = none ∧ up' = none) ∨
                    ∃ upS upT, o.unevaluatedProperties = some upS ∧ up' = some upT ∧
                      ∀ kv ∈ fs, ∃ out, evalFuel reg kUp ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc
                        (ctx.instanceLocation.push kv.1)) upS kv.2 = .ok out ∧
                        out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank upT kv.2 false).1 := by
                  rcases optMapOptH_some' heqUp with ⟨h1, h2⟩ | ⟨upS, hupS, upT, hupT, hc⟩
                  · exact ⟨0, Or.inl ⟨h1, h2⟩⟩
                  · rw [hupT] at hRkUp
                    rcases evaluatesTo_exists_fuel (reg := reg)
                        (fctx := fun kv => (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push kv.1))
                        (fs := fun _ => upS) (fv := fun kv => kv.2)
                        (P := fun kv out => out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank upT kv.2 false).1)
                        fs (fun kv hkv =>
                          hDescSub ["unevaluatedProperties"] (ctx.instanceLocation.push kv.1) upS upT kv.2 (hValLt kv hkv)
                            (fun _ => hUnevalInv (by rw [schemaHasUneval_obj_unfold, objHasUneval_eq]; simp [hupS]))
                            hc hRkUp) with ⟨kUp, hkUp⟩
                    exact ⟨kUp, Or.inr ⟨upS, upT, hupS, hupT, hkUp⟩⟩
                rcases hDepEv with ⟨kDep, hDepEv⟩
                rcases hPropEv with ⟨kProp, hPropEv⟩
                rcases hPatEv with ⟨kPat, hPatEv⟩
                rcases hAddEv with ⟨kAdd, hAddEv⟩
                rcases hPnEv with ⟨kPn, hPnEv⟩
                rcases hUpEv with ⟨kUp, hUpEv⟩
                let K := max kBase (max kDep (max kProp (max kPat (max kAdd (max kPn kUp)))))
                have hkDepK : kDep ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
                have hkPropK : kProp ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
                have hkPatK : kPat ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                have hkAddK : kAdd ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
                have hkPnK : kPn ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
                have hkUpK : kUp ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
                rcases hRun1to7 K (Nat.le_max_left _ _) with ⟨a1, a2, a3, a4, a5, a6, a7, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hv7, hag7⟩
                have hEffT : effTrack = trackHere := rfl
                simp only [hEffT] at hv7 hag7
                let useMap := (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4
                let fieldMap? : Option (Std.HashMap String Value) := if useMap then some (Value.buildFirstFieldMap fs) else none
                let rRef := evalTableRef prog.nodes prog.maxRank inPlaceFuel refId? (.obj fs) trackHere
                let rLogRaw := evalTableLogical prog.nodes prog.maxRank inPlaceFuel allOf' anyOf' oneOf' not'
                  (if'.map fun iS => (iS, then', else')) (.obj fs) trackHere rRef.2
                -- Steps 8-15 (`dependentSchemas`, no-op 9-11, `properties`, `patternProperties`, `additionalProperties`, `propertyNames`)
                let patCompiled := (patProps'.getD []).map fun p => (compileRegex p.1, p.2)
                let addCompiled := addProps'.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), addS)
                let hasScan := !patCompiled.isEmpty || addCompiled.isSome || pn'.isSome
                let rDep := match (generalizing := false) dep' with
                  | none => (true, rLogRaw.2)
                  | some deps => evalTableDepSchemas prog.nodes prog.maxRank inPlaceFuel deps fs fieldMap? trackHere rLogRaw.2
                let rProps := match (generalizing := false) props' with
                  | none => (true, rDep.2)
                  | some props => evalTableProps prog.nodes prog.maxRank inPlaceFuel props fs fieldMap?
                      (fun k val h => lookupFieldAdaptive_size_lt fs useMap k val h) trackHere rDep.2
                let rApp := if !spec.vocabularies.applicator then (true, rRef.2)
                  else
                    bif !rLogRaw.1 then (false, LocalTrack.empty) else
                    bif !rDep.1 then (false, LocalTrack.empty) else
                    bif !rProps.1 then (false, LocalTrack.empty) else
                    if hasScan then evalTableObjFields prog.nodes prog.maxRank inPlaceFuel patCompiled addCompiled pn' fs trackHere rProps.2
                    else (true, rProps.2)
                have hAppObj : ∃ a8 a12 a13 a14 a15,
                    evalDependentSchemasStep reg (evalFuel reg K) ctx o (.obj fs) a7 = .ok a8 ∧
                    evalPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a8 = .ok a12 ∧
                    evalPatternPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a12 = .ok a13 ∧
                    evalAdditionalPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a13 = .ok a14 ∧
                    evalPropertyNamesStep reg (evalFuel reg K) ctx o (.obj fs) a14 = .ok a15 ∧
                    a15.valid = ((collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o (.obj fs)).isEmpty && rRef.1 && rApp.1) ∧
                    (trackHere = true → a15.valid = true → rApp.2.agrees (.obj fs) a15.annots ctx.instanceLocation) := by
                  cases happ : spec.vocabularies.applicator with
                  | false =>
                    have hcApp : ctx.spec.vocabularies.applicator = false := by rw [hCtxSpec]; exact happ
                    refine ⟨a7, a7, a7, a7, a7,
                      by simp [evalDependentSchemasStep, hcApp], by simp [evalPropertiesStep, hcApp],
                      by simp [evalPatternPropertiesStep, hcApp], by simp [evalAdditionalPropertiesStep, hcApp],
                      by simp [evalPropertyNamesStep, hcApp],
                      by simpa [rApp, happ] using hv7, by simpa [rApp, happ] using hag7⟩
                  | true =>
                    have hcApp : ctx.spec.vocabularies.applicator = true := by rw [hCtxSpec]; exact happ
                    simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv7 hag7
                    -- Step 8: dependentSchemas
                    have hS8 : ∃ a8, evalDependentSchemasStep reg (evalFuel reg K) ctx o (.obj fs) a7 = .ok a8 ∧
                        a8.valid = (a7.valid && rDep.1) ∧
                        (trackHere = true → a8.valid = true → rDep.2.agrees (.obj fs) a8.annots ctx.instanceLocation) := by
                      unfold evalDependentSchemasStep
                      simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rcases hDepEv with ⟨h1, h2⟩ | ⟨deps, depTns, hdeps, hdepTns, hpw⟩
                      · rw [h1]; simp only [rDep, h2]; exact ⟨a7, rfl, by simp, fun hth hv => hag7 hth hv⟩
                      · rw [hdeps]; dsimp only
                        have hpwK : PairwiseRel (fun p q => p.1 = q.1 ∧ ∃ out,
                            evalFuel reg K (ctx.enterSubschema reg ["dependentSchemas", p.1] p.2) p.2 (.obj fs) = .ok out ∧
                            out.valid = (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).1 ∧
                            (trackHere = true → out.valid = true →
                              (evalTableNode prog.nodes prog.maxRank inPlaceFuel q.2 (.obj fs) trackHere).2.agrees (.obj fs) out.annotations ctx.instanceLocation)) deps depTns :=
                          pairwiseRel_mono (fun _ _ ⟨heq, o, ho, hp⟩ => ⟨heq, o, evalFuel_mono_ok ho hkDepK, hp⟩) hpw
                        rcases foldStep_depSchemas_table (useMap := useMap) hpwK true a7.annots [] [] rLogRaw.2 with
                          ⟨okD, anD, erD, hfold, hokD, hagD⟩
                        simp only [Bool.true_and] at hokD
                        rw [hfold]; simp only [StepResult.map]
                        simp only [rDep, hdepTns]
                        cases okD with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ⟨_, rfl, by rw [← hokD]; simp, fun _ h => by cases h⟩
                        | true =>
                          simp only [↓reduceIte]
                          refine ⟨_, rfl, by rw [← hokD]; simp [ObjAcc.addAnnots], fun hth hv8 => ?_⟩
                          simp only [ObjAcc.addAnnots] at hv8 ⊢
                          exact hagD hth (by simpa using hag7 hth hv8) rfl
                    rcases hS8 with ⟨a8, ha8, hv8, hag8⟩
                    -- Step 12: properties
                    have hS12 : ∃ a12, evalPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a8 = .ok a12 ∧
                        a12.valid = (a8.valid && rProps.1) ∧
                        (trackHere = true → a12.valid = true → rProps.2.agrees (.obj fs) a12.annots ctx.instanceLocation) ∧
                        (a12.valid = true → ∀ kv ∈ fs, (o.properties.getD []).any (fun (pk, _) => pk == kv.1) = true →
                          Annotation.isPropEvaluatedAt a12.annots ctx.instanceLocation kv.1 = true) := by
                      rcases hPropEv with ⟨h1, h2⟩ | ⟨props, propsTn, hprops, hpropsTn, hpw⟩
                      · unfold evalPropertiesStep
                        simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, rProps, h2, Option.getD_none, List.any_nil]
                        exact ⟨a8, rfl, by simp, fun hth hv => hag8 hth hv, fun _ _ _ hc => by cases hc⟩
                      · have hpwK : PairwiseRel (fun p q => p.1 = q.1 ∧ ∀ val, Value.lookupField fs p.1 = some val →
                            ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["properties", p.1] p.2).withInstanceLoc
                              (ctx.instanceLocation.push p.1)) p.2 val = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 val false).1) props propsTn :=
                          pairwiseRel_mono (fun _ _ ⟨heq, hfn⟩ =>
                            ⟨heq, fun val hlk => by rcases hfn val hlk with ⟨o, ho, hv⟩; exact ⟨o, evalFuel_mono_ok ho hkPropK, hv⟩⟩) hpw
                        rcases foldStep_properties_table (useMap := useMap) (hm := fun k val h => lookupFieldAdaptive_size_lt fs useMap k val h)
                            hpwK true [] [] [] rDep.2 rDep.2 (fun _ => rfl) (fun _ _ => by simp) with
                          ⟨okP, ksP, anP, erP, hfold, hokP, hirrP, hksP, htrP⟩
                        simp only [Bool.true_and, List.any_nil, Bool.false_or] at hokP hksP
                        have hstep : evalPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a8 =
                            .ok (if okP then
                              (a8.addAnnots anP).addAnnots
                                [⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (ksP.map .str)⟩]
                            else { a8 with valid := false, errors := a8.errors ++ erP }) := by
                          unfold evalPropertiesStep
                          simp only [hcApp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hprops]
                          exact congrArg (StepResult.map _) hfold
                        rw [hstep, hprops]
                        clear hstep
                        simp only [rProps, hpropsTn]
                        cases okP with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ⟨_, rfl, (by rw [← hokP]; simp), (fun _ h => nomatch h), (fun h => nomatch h)⟩
                        | true =>
                          simp only [↓reduceIte]
                          refine ⟨_, rfl, by rw [← hokP]; simp [ObjAcc.addAnnots], fun hth hv12 kv hkv => ?_, fun _ kv hkv hany => ?_⟩
                          · simp only [ObjAcc.addAnnots] at hv12 ⊢
                            rw [htrP hth rfl kv.1, hag8 hth hv12 kv hkv]
                            simp only [Annotation.isPropEvaluatedAt_append, hirrP, Bool.or_false,
                              isPropEvaluatedAt_kwArr _ _ "properties" (Or.inl rfl)]
                          · simp only [ObjAcc.addAnnots, Annotation.isPropEvaluatedAt_append, hirrP, Bool.or_false,
                              isPropEvaluatedAt_kwArr _ _ "properties" (Or.inl rfl), hksP]
                            simp only [Option.getD_some, List.any_eq_true] at hany
                            rcases hany with ⟨⟨pk, sub⟩, hmem, hbeq⟩
                            have hpk : pk = kv.1 := beq_iff_eq.mp hbeq
                            subst hpk
                            have hsome := lookupField_isSome_of_mem hkv
                            have h1 : (props.any fun (pk, _) => pk == kv.1 && (Value.lookupField fs pk).isSome) = true :=
                              List.any_eq_true.mpr ⟨(kv.1, sub), hmem, by simp [hsome]⟩
                            simp [h1]
                    rcases hS12 with ⟨a12, ha12, hv12, hag12, hPropCov⟩
                    -- Steps 13-15 (`patternProperties`, `additionalProperties`, `propertyNames`)
                    have hPatK : (o.patternProperties = none ∧ patProps' = none) ∨
                        ∃ pps ppsT, o.patternProperties = some pps ∧ patProps' = some ppsT ∧
                          PairwiseRel (fun p q => p.1 = q.1 ∧ ∀ kv ∈ fs, Regex.test p.1 kv.1 = true →
                            ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["patternProperties", p.1] p.2).withInstanceLoc
                              (ctx.instanceLocation.push kv.1)) p.2 kv.2 = .ok out ∧
                              out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank q.2 kv.2 false).1) pps ppsT := by
                      rcases hPatEv with h | ⟨pps, ppsT, h1, h2, hpw⟩
                      · exact Or.inl h
                      · exact Or.inr ⟨pps, ppsT, h1, h2, pairwiseRel_mono (fun _ _ ⟨heq, hfn⟩ =>
                          ⟨heq, fun kv hkv hre => by rcases hfn kv hkv hre with ⟨o, ho, hv⟩; exact ⟨o, evalFuel_mono_ok ho hkPatK, hv⟩⟩) hpw⟩
                    have hAddK : (o.additionalProperties = none ∧ addProps' = none) ∨
                        ∃ addS addT, o.additionalProperties = some addS ∧ addProps' = some addT ∧
                          ∀ kv ∈ fs, ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
                            (ctx.instanceLocation.push kv.1)) addS kv.2 = .ok out ∧
                            out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank addT kv.2 false).1 := by
                      rcases hAddEv with h | ⟨addS, addT, h1, h2, hfn⟩
                      · exact Or.inl h
                      · exact Or.inr ⟨addS, addT, h1, h2, fun kv hkv => by rcases hfn kv hkv with ⟨o, ho, hv⟩; exact ⟨o, evalFuel_mono_ok ho hkAddK, hv⟩⟩
                    have hPnK : (o.propertyNames = none ∧ pn' = none) ∨
                        ∃ pnS pnT, o.propertyNames = some pnS ∧ pn' = some pnT ∧
                          ∀ kv ∈ fs, ∃ out, evalFuel reg K (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str kv.1) = .ok out ∧
                            out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank pnT (.str kv.1) false).1 := by
                      rcases hPnEv with h | ⟨pnS, pnT, h1, h2, hfn⟩
                      · exact Or.inl h
                      · exact Or.inr ⟨pnS, pnT, h1, h2, fun kv hkv => by rcases hfn kv hkv with ⟨o, ho, hv⟩; exact ⟨o, evalFuel_mono_ok ho hkPnK, hv⟩⟩
                    rcases evalObjFields_steps_table (inPlaceFuel := inPlaceFuel) hcApp hPatK hAddK hPnK a12 rProps.2 hag12 hPropCov with
                      ⟨a13, a14, a15, ha13, ha14, ha15, hv15, hag15⟩
                    refine ⟨a8, a12, a13, a14, a15, ha8, ha12, ha13, ha14, ha15, ?_, ?_⟩
                    · simp only [rApp, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [hv15, hv12, hv8, hv7]
                      cases rLogRaw.1 <;> cases rDep.1 <;> cases rProps.1 <;> simp [rRef, hasScan, patCompiled, addCompiled, Bool.and_assoc]
                    · intro hth hv15'
                      simp only [rApp, happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hv12' : a12.valid = true := by rw [hv15] at hv15'; exact (Bool.and_eq_true _ _ |>.mp hv15').1
                      have hv8' : a8.valid = true := by rw [hv12] at hv12'; exact (Bool.and_eq_true _ _ |>.mp hv12').1
                      have hv7' : a7.valid = true := by rw [hv8] at hv8'; exact (Bool.and_eq_true _ _ |>.mp hv8').1
                      have hrProps : rProps.1 = true := by rw [hv12] at hv12'; exact (Bool.and_eq_true _ _ |>.mp hv12').2
                      have hrDep : rDep.1 = true := by rw [hv8] at hv8'; exact (Bool.and_eq_true _ _ |>.mp hv8').2
                      have hrLog : rLogRaw.1 = true := by rw [hv7] at hv7'; exact (Bool.and_eq_true _ _ |>.mp hv7').2
                      simp only [hrLog, hrDep, hrProps, Bool.not_true, Bool.cond_false]
                      exact hag15 hth hv15'
                rcases hAppObj with ⟨a8, a12, a13, a14, a15, ha8, ha12, ha13, ha14, ha15, hv15, hag15⟩
                rcases evalStep_nonArr_eq reg (evalFuel reg K) ctx o (.obj fs) a8 (fun _ h => by cases h) with ⟨ha9, ha10, ha11, _⟩
                have ha16 := (evalStep_nonArr_eq reg (evalFuel reg K) ctx o (.obj fs) a15 (fun _ h => by cases h)).2.2.2
                -- Step 17: unevaluatedProperties
                let rUneval := evalTableObjUneval prog.nodes prog.maxRank inPlaceFuel spec.vocabularies.unevaluated up' fs needTrack rApp.2
                have hS17 : ∃ a17, evalUnevaluatedPropertiesStep reg (evalFuel reg K) ctx o (.obj fs) a15 = .ok a17 ∧
                    a17.valid = (a15.valid && rUneval.1) ∧
                    (needTrack = true → a17.valid = true → rUneval.2.agrees (.obj fs) a17.annots ctx.instanceLocation) := by
                  unfold evalUnevaluatedPropertiesStep
                  cases hun : spec.vocabularies.unevaluated with
                  | false =>
                    have hcUn : ctx.spec.vocabularies.unevaluated = false := by rw [hCtxSpec]; exact hun
                    simp only [hcUn, Bool.not_false, ↓reduceIte, rUneval, evalTableObjUneval, hun]
                    exact ⟨a15, rfl, by simp, fun hnt hv => hag15 (by simp [trackHere, hnt]) hv⟩
                  | true =>
                    have hcUn : ctx.spec.vocabularies.unevaluated = true := by rw [hCtxSpec]; exact hun
                    simp only [hcUn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rUneval, evalTableObjUneval, hun]
                    rcases hUpEv with ⟨h1, h2⟩ | ⟨upS, upT, hupS, hupT, hfn⟩
                    · rw [h1, h2]; exact ⟨a15, rfl, by simp, fun hnt hv => hag15 (by simp [trackHere, hnt]) hv⟩
                    · rw [hupS, hupT]; dsimp only
                      have hfnK : ∀ kv ∈ fs, ∃ out,
                          evalFuel reg K ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push kv.1)) upS kv.2 = .ok out ∧
                            out.valid = (evalTableNode prog.nodes prog.maxRank prog.maxRank upT kv.2 false).1 := by
                        intro kv hkv; rcases hfn kv hkv with ⟨o, ho, hv⟩
                        exact ⟨o, evalFuel_mono_ok ho hkUpK, hv⟩
                      have hthUp : trackHere = true := by simp [trackHere, hun, hasUnevalNode, hupT]
                      by_cases hv15' : a15.valid = true
                      · have hag15' := hag15 hthUp hv15'
                        rcases foldStep_unevalProps_table hfnK true [] [] [] hag15' (fun _ => rfl) with
                          ⟨okU, ksU, anU, erU, hfold, hokU, hirrU, hksU⟩
                        simp only [Bool.true_and, List.any_nil, Bool.false_or] at hokU hksU
                        rw [hfold]; simp only [StepResult.map]
                        cases hvU : okU with
                        | false =>
                          have hevU : evalTableUnevalProps prog.nodes prog.maxRank inPlaceFuel upT rApp.2 fs = false := by rw [← hokU, hvU]
                          exact ⟨_, rfl, by simp [hevU], fun _ h => by simp at h⟩
                        | true =>
                          have hevU : evalTableUnevalProps prog.nodes prog.maxRank inPlaceFuel upT rApp.2 fs = true := by rw [← hokU, hvU]
                          simp only [hevU, Bool.cond_true, ↓reduceIte]
                          refine ⟨_, rfl, by simp [ObjAcc.addAnnots], fun hnt _ kv hkv => ?_⟩
                          simp only [hnt, ↓reduceIte, LocalTrack.isPropEval_markAllProps, ObjAcc.addAnnots,
                            Annotation.isPropEvaluatedAt_append, hirrU, Bool.or_false,
                            isPropEvaluatedAt_kwArr _ _ "unevaluatedProperties" (Or.inr (Or.inr (Or.inr rfl))), hksU]
                          cases he : Annotation.isPropEvaluatedAt a15.annots ctx.instanceLocation kv.1 with
                          | true => simp
                          | false =>
                            have hany : (fs.any fun kv' => kv'.1 == kv.1 && !Annotation.isPropEvaluatedAt a15.annots ctx.instanceLocation kv'.1) = true :=
                              List.any_eq_true.mpr ⟨kv, hkv, by simp [he]⟩
                            simp [hany]
                      · have hFoldFail : ∀ (ys : List (String × Value)) (ok0 : Bool) (ks0 : List String) (an0 : List Annotation) (er0 : List ValidationError),
                            (∀ kv ∈ ys, ∃ out, evalFuel reg K ((ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push kv.1)) upS kv.2 = .ok out) →
                            ∃ st, foldStep (fun (ok, ks, an, er) (pk, val) =>
                              if Annotation.isPropEvaluatedAt a15.annots ctx.instanceLocation pk then .ok (ok, ks, an, er)
                              else
                                let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc (ctx.instanceLocation.push pk)
                                (evalFuel reg K subCtx upS val).map fun res =>
                                  if res.valid then (ok, ks ++ [pk], an ++ res.annotations, er)
                                  else (false, ks ++ [pk], an, er ++ res.errors)) (ok0, ks0, an0, er0) ys = .ok st := by
                          intro ys; induction ys with
                          | nil => intro ok0 ks0 an0 er0 _; exact ⟨_, rfl⟩
                          | cons kv r ihy =>
                            rcases kv with ⟨pk, val⟩
                            intro ok0 ks0 an0 er0 hfy
                            simp only [foldStep]
                            have hfyR := fun kv' hkv' => hfy kv' (List.mem_cons_of_mem _ hkv')
                            by_cases he : Annotation.isPropEvaluatedAt a15.annots ctx.instanceLocation pk = true
                            · simp only [he, ↓reduceIte, StepResult.bind]; exact ihy ok0 ks0 an0 er0 hfyR
                            · simp only [he]
                              rcases hfy (pk, val) List.mem_cons_self with ⟨out, hout⟩
                              rw [hout]; simp only [StepResult.map, StepResult.bind]
                              cases out.valid <;> exact ihy _ _ _ _ hfyR
                        rcases hFoldFail fs true [] [] [] (fun kv hkv => by rcases hfnK kv hkv with ⟨o, ho, _⟩; exact ⟨o, ho⟩) with
                          ⟨⟨okU, ksU, anU, erU⟩, hfold⟩
                        dsimp only at hfold
                        rw [hfold]; simp only [StepResult.map]
                        have hv15F : a15.valid = false := Bool.eq_false_iff.mpr hv15'
                        cases okU <;>
                          exact ⟨_, rfl, by simp [ObjAcc.addAnnots, hv15F], fun _ h => by simp [ObjAcc.addAnnots, hv15F] at h⟩
                rcases hS17 with ⟨a17, ha17, hv17, hag17⟩
                have hbody : evalObjBody reg (evalFuel reg K) ctx o (.obj fs) = .ok a17 := by
                  unfold evalObjBody; dsimp only
                  rw [ha1, StepResult.bind, ha2, StepResult.bind, ha3, StepResult.bind, ha4, StepResult.bind,
                      ha5, StepResult.bind, ha6, StepResult.bind, ha7, StepResult.bind, ha8, StepResult.bind,
                      ha9, StepResult.bind, ha10, StepResult.bind, ha11, StepResult.bind, ha12, StepResult.bind,
                      ha13, StepResult.bind, ha14, StepResult.bind, ha15, StepResult.bind, ha16, StepResult.bind, ha17]
                apply hFinish K a17 hbody
                · rw [evalTableNode.eq_def]; dsimp only [objNode]
                  dsimp only at hValEq
                  rw [hv17, hv15, hA0Val, ← hValEq]
                  exact (bif5_obj_fst _ _ _ _ _ _ _ _).symm
                · intro hnt hv17'
                  have hv15' : a15.valid = true := by rw [hv17] at hv17'; exact (Bool.and_eq_true _ _ |>.mp hv17').1
                  have hrUn : rUneval.1 = true := by rw [hv17] at hv17'; exact (Bool.and_eq_true _ _ |>.mp hv17').2
                  rw [hv15, hA0Val, ← hValEq] at hv15'
                  simp only [Bool.and_eq_true] at hv15'
                  rcases hv15' with ⟨⟨⟨hOkU, ⟨hOkSz, hOkVal⟩⟩, hOkRef⟩, hOkApp⟩
                  rw [evalTableNode.eq_def]; dsimp only [objNode]
                  have hOkVal' : (if !spec.vocabularies.validation then true else optBool o.required (fun req => checkReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) req) && optBool o.dependentRequired (fun deps => checkDepReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) deps)) = true := by
                    simpa only [useMap, Bool.and_eq_true] using hOkVal
                  change (bif !(if !spec.vocabularies.validation then true else (if o.«type».isSome then checkTypeMask (match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts) (.obj fs) else true) && optBool (o.«enum».map compileEnum) (fun ce => checkCompiledEnum ce (.obj fs)) && optBool o.«const» (fun c => checkConstB c (.obj fs))) then (false, LocalTrack.empty) else bif !(if !spec.vocabularies.validation then true else optBool o.maxProperties (fun k => decide (fs.length ≤ k)) && optBool o.minProperties (fun k => decide (fs.length ≥ k))) then (false, LocalTrack.empty) else bif !(if !spec.vocabularies.validation then true else optBool o.required (fun req => checkReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) req) && optBool o.dependentRequired (fun deps => checkDepReqList fs (if useMap then some (Value.buildFirstFieldMap fs) else none) deps)) then (false, LocalTrack.empty) else bif !rRef.1 then (false, LocalTrack.empty) else bif !rApp.1 then (false, LocalTrack.empty) else bif !rUneval.1 then (false, LocalTrack.empty) else (true, if needTrack then rUneval.2 else LocalTrack.empty)).2.agrees (.obj fs) a17.annots ctx.instanceLocation
                  simp only [hOkU, hOkSz, hOkVal', hOkRef, hOkApp, hrUn, Bool.not_true, Bool.cond_false]
                  simp only [hnt, ↓reduceIte]
                  exact hag17 hnt hv17'

/--
**Master Verified Node-Table Program Theorem**:
If `compileProgram ctx.spec.vocabularies root = some prog` succeeds for a registered root schema
`root` (supporting recursive/DAG local `$ref`s and local `unevaluatedProperties` / `unevaluatedItems`),
then `evalProgram prog v` is **100% sound and complete** with respect to the full declarative
JSON Schema specification `Spec.Validates`!
-/
theorem evalProgram_iff_validates
    {reg : Registry} {ctx : EvalCtx} {root : Schema} {prog : CompiledProgram}
    {baseUri : String} {res : Resource}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = ctx.spec)
    (hcb : ctx.dynamicScope.currentBaseUri = baseUri)
    (hprog : compileProgram ctx.spec.vocabularies root = some prog)
    (v : Value) :
    evalProgram prog v = true ↔ Validates reg ctx root v := by
  rcases compileProgram_entries hprog with ⟨_, hcp, _, hEntry⟩
  have hpos : 0 < prog.nodes.size := by
    unfold checkProgramRanks at hcp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
    exact hcp.1.1
  rcases hEntry 0 hpos with ⟨s0, tn0, r0, hs0, htn0, _, hr0Le, hcnr0, hcomp0, hsu0⟩
  have hs0Eq : s0 = root := by
    cases root <;> simp [rootSchemaTable] at hs0 <;> exact hs0.symm
  subst hs0Eq
  rcases evalTableNode_spec hget hbase hschema hspec hprog
      v.size r0 s0.size ctx s0 tn0 v true (!prog.hasUneval) false prog.maxRank
      (Nat.le_refl _) (Nat.le_refl _) hr0Le rfl (fun _ => hcb)
      (fun h => by cases h) hsu0 hcomp0 hcnr0 with ⟨out, hEv, hval, _⟩
  unfold evalProgram
  rw [htn0]
  dsimp only
  constructor
  · intro hf
    exact ⟨out, hEv, by rw [hval, hf]⟩
  · rintro ⟨out', hEv', hok⟩
    have heq := evaluatesTo_det hEv hEv'
    rw [heq, hok] at hval
    exact hval.symm

/-- **Registry-Independent Node-Table Soundness for Self-Contained `unevaluated*` Schemas**:
When `root` is self-contained (`root.isSelfContained = true`, zero `$ref`s or `$dynamicRef`s) and
has no embedded dialect switches (`noSubDialectSwitch root = true`), `compileProgram` is 100% sound
and complete under **any** `reg` (including `Registry.empty`!) — unlocking Tier-3 fast evaluation
for all self-contained `unevaluatedProperties`/`unevaluatedItems` schemas in `CertifiedCompiledValidator`
and `CompiledValidator`! -/
theorem evalProgram_iff_validates_of_selfContained
    {reg : Registry} {ctx : EvalCtx} {root : Schema} {prog : CompiledProgram}
    (hsc : root.isSelfContained = true)
    (hns : noSubDialectSwitch root = true)
    (hprog : compileProgram ctx.spec.vocabularies root = some prog)
    (v : Value) :
    evalProgram prog v = true ↔ Validates reg ctx root v := by
  let uri := ctx.dynamicScope.currentBaseUri
  let res : Resource := { baseUri := uri, spec := ctx.spec, contents := .bool true, schema := root }
  let reg' : Registry := { resources := Std.HashMap.emptyWithCapacity.insert uri res }
  have hget : reg'.resources.get? uri = some res := by
    simp [reg', Std.HashMap.get?_eq_getElem?]
  have h1 := evalProgram_iff_validates hget rfl rfl rfl rfl hprog v
  have h2 : Validates reg' ctx root v ↔ Validates reg ctx root v := by
    unfold Validates EvaluatesTo
    simp only [evalFuel_dialect_irrel_of_selfContained reg' reg _ ctx ctx root v rfl rfl rfl rfl hsc hns]
  exact h1.trans h2

end Jsonschema.Optimize
