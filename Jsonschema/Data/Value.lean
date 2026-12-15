module

public import Lean.Data.Json.Basic
import all Lean.Data.Json.Basic -- for unfolding `Lean.Json.mkObj` in proofs
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
public import Std.Data.HashMap.Basic
import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Basic
import Std.Data.HashSet.Lemmas
public import Std.Data.TreeMap.Raw.WF
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.DTreeMap.Internal.Lemmas
public import Jsonschema.Data.Decimal

@[expose] public section

namespace Jsonschema

/--
Verification-friendly JSON Value AST.

Uses exact arbitrary-precision `Decimal` numbers and inductive `List` collections so
structural induction, `Value.size` termination measures, and JSON Schema instance equality
(`1 == 1.0`, key-order-independent object equality) are clean and provable without axioms.
-/
inductive Value where
  | null
  | bool (b : Bool)
  | num (n : Decimal)
  | str (s : String)
  | arr (items : List Value)
  | obj (fields : List (String × Value))
  deriving Repr, Inhabited

namespace Value

/-- Look up a key in an association list of object fields. -/
def lookupField : List (String × Value) → String → Option Value
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else lookupField rest key

/-- Helper lemma: if `lookupField fs k = some v` then `(k, v) ∈ fs`. -/
theorem mem_of_lookupField {fs : List (String × Value)} {k : String} {v : Value}
    (h : lookupField fs k = some v) : (k, v) ∈ fs := by
  induction fs with
  | nil => simp [lookupField] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hk : k' = k := beq_iff_eq.mp heq
      cases h
      rw [hk]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! Strict structural size measure: every child element, field value, AND field name `Value.str k`
has strictly smaller size than its enclosing container. -/
mutual
def size : Value → Nat
  | .null => 1
  | .bool _ => 1
  | .num _ => 1
  | .str _ => 1
  | .arr xs => 1 + listSize xs
  | .obj fs => 1 + fieldsSize fs

def listSize : List Value → Nat
  | [] => 0
  | x :: xs => size x + listSize xs

def fieldsSize : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: rest => 1 + size v + fieldsSize rest
end

theorem size_pos (v : Value) : 0 < v.size := by
  cases v <;> simp [size] <;> omega

theorem size_lt_arr {v : Value} {xs : List Value} (h : v ∈ xs) :
    v.size < (Value.arr xs).size := by
  simp only [size]
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [listSize]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem size_lt_fieldsSize {k : String} {v : Value} {fs : List (String × Value)}
    (h : (k, v) ∈ fs) : v.size < fieldsSize fs := by
  induction fs with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [fieldsSize]
    cases h with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem size_lt_obj_val {k : String} {v : Value} {fs : List (String × Value)}
    (h : (k, v) ∈ fs) : v.size < (Value.obj fs).size := by
  simp only [size]
  have := size_lt_fieldsSize h
  omega

theorem size_lt_obj_key {k : String} {v : Value} {fs : List (String × Value)}
    (h : (k, v) ∈ fs) : (Value.str k).size < (Value.obj fs).size := by
  simp only [size]
  induction fs with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [fieldsSize]
    cases h with
    | head =>
      have := size_pos v
      omega
    | tail _ hmem =>
      have := ih hmem
      omega

/--
JSON Schema Instance Equality (Core §4.2.2):
- `null = null`, booleans equal iff identical, strings equal iff identical Unicode codepoints
- numbers equal iff mathematically equal (`1 == 1.0`, `-0.0 == 0`)
- arrays equal iff same length and pairwise equal
- objects equal iff same key-to-value mapping (independent of key order)
-/
def eqv : Value → Value → Prop
  | .null, .null => True
  | .bool b1, .bool b2 => b1 = b2
  | .num n1, .num n2 => n1.eqv n2
  | .str s1, .str s2 => s1 = s2
  | .arr xs, .arr ys =>
    xs.length = ys.length ∧ ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
      eqv xs[i] ys[i]
  | .obj fs1, .obj fs2 =>
    ∀ k : String,
      match h1 : lookupField fs1 k, lookupField fs2 k with
      | none, none => True
      | some v1, some v2 => eqv v1 v2
      | _, _ => False
  | _, _ => False
termination_by a _ => a.size
decreasing_by
  · exact size_lt_arr (List.getElem_mem h1)
  · exact size_lt_obj_val (mem_of_lookupField h1)

/-- Tail-recursive first-wins `Std.HashMap` builder for O(1) object field lookup (single hash per key). -/
def buildFirstFieldMap (fs : @& List (String × Value)) : Std.HashMap String Value :=
  fs.foldl (fun m (k, v) => m.insertIfNew k v)
    (Std.HashMap.emptyWithCapacity fs.length)

private theorem buildFirstFieldMap_go_get? (fs : List (String × Value))
    (m : Std.HashMap String Value) (k : String) :
    (fs.foldl (fun m (k', v') => m.insertIfNew k' v') m)[k]? =
      (m[k]?).or (lookupField fs k) := by
  induction fs generalizing m with
  | nil => simp [lookupField]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.foldl_cons, lookupField]
    rw [ih (m.insertIfNew k' v'), Std.HashMap.getElem?_insertIfNew]
    by_cases hk : k' = k
    · subst hk
      cases hm : m[k']? with
      | none =>
        have hnotmem : k' ∉ m := fun hm' => by
          have := Std.HashMap.mem_iff_isSome_getElem?.mp hm'
          simp [hm] at this
        simp [hnotmem]
      | some mv =>
        have hmem : k' ∈ m := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hm])
        simp [hmem]
    · simp [beq_false_of_ne hk]

theorem buildFirstFieldMap_get? (fs : List (String × Value)) (k : String) :
    (buildFirstFieldMap fs)[k]? = lookupField fs k := by
  unfold buildFirstFieldMap
  rw [buildFirstFieldMap_go_get?]
  simp [Option.or]

theorem buildFirstFieldMap_contains (fs : List (String × Value)) (k : String) :
    (buildFirstFieldMap fs).contains k = (lookupField fs k).isSome := by
  rw [← Std.HashMap.isSome_getElem?_eq_contains, buildFirstFieldMap_get?]

theorem lookupField_isSome_of_mem {fs : List (String × Value)} {k : String} {v : Value}
    (h : (k, v) ∈ fs) : (lookupField fs k).isSome = true := by
  induction fs with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [lookupField]
    by_cases hk : k' = k
    · simp [hk]
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
      cases h with
      | head => exact absurd rfl hk
      | tail _ hmem => exact ih hmem

/-! Executable boolean JSON Schema equality:
- O(k) per object level (single recursive value-comparison pass + key-existence-only second pass,
  avoiding the exponential O(2^d) blowup of running value equality twice!).
- Automatically builds O(1) first-wins `Std.HashMap`s on wide objects (`length ≥ 8`). -/
mutual
def eqvB (a b : @& Value) : Bool :=
  match a, b with
  | .null, .null => true
  | .bool b1, .bool b2 => b1 == b2
  | .num n1, .num n2 => n1.beqFast n2
  | .str s1, .str s2 => s1 == s2
  | .arr xs, .arr ys => arrEqvB xs ys
  | .obj fs1, .obj fs2 =>
    if fs1.length ≥ 8 && fs2.length ≥ 8 then
      let m1 := buildFirstFieldMap fs1
      let m2 := buildFirstFieldMap fs2
      objSubMapB fs1 fs1 m1 m2
        (fun k v h => size_lt_fieldsSize (mem_of_lookupField ((buildFirstFieldMap_get? fs1 k).symm.trans h))) &&
      fs2.all fun (k, _) => m1.contains k
    else
      objSubB fs1 fs1 fs2 && fs2.all fun (k, _) => (lookupField fs1 k).isSome
  | _, _ => false
termination_by (a.size, 0)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp [size])
  · exact Prod.Lex.left _ _ (by simp [size])
  · exact Prod.Lex.left _ _ (by simp [size])

def arrEqvB (xs ys : @& List Value) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => eqvB x y && arrEqvB xs ys
  | _, _ => false
termination_by (listSize xs, 1)
decreasing_by
  · simp [listSize]
    by_cases hz : listSize xs = 0
    · rw [hz]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)
  · simp [listSize]
    exact Prod.Lex.left _ _ (by have := size_pos x; omega)

def objSubB (todo fs1 fs2 : @& List (String × Value)) : Bool :=
  match todo with
  | [] => true
  | (k, _) :: rest =>
    (match _h1 : lookupField fs1 k, lookupField fs2 k with
     | some v1, some v2 => eqvB v1 v2
     | none, none => true
     | _, _ => false) && objSubB rest fs1 fs2
termination_by (fieldsSize fs1, todo.length + 1)
decreasing_by
  · exact Prod.Lex.left _ _ (size_lt_fieldsSize (mem_of_lookupField _h1))
  · exact Prod.Lex.right _ (by simp)

def objSubMapB (todo : @& List (String × Value)) (fs1 : @& List (String × Value))
    (m1 m2 : @& Std.HashMap String Value)
    (hm1 : ∀ (k : String) (v : Value), m1[k]? = some v → v.size < fieldsSize fs1) : Bool :=
  match todo with
  | [] => true
  | (k, _) :: rest =>
    (match _h1 : m1[k]?, m2[k]? with
     | some v1, some v2 => eqvB v1 v2
     | none, none => true
     | _, _ => false) && objSubMapB rest fs1 m1 m2 hm1
termination_by (fieldsSize fs1, todo.length + 1)
decreasing_by
  · exact Prod.Lex.left _ _ (hm1 k v1 _h1)
  · exact Prod.Lex.right _ (by simp)
end

theorem objSubMapB_eq_objSubB (todo fs1 fs2 : List (String × Value))
    (hm1 : ∀ (k : String) (v : Value), (buildFirstFieldMap fs1)[k]? = some v → v.size < fieldsSize fs1) :
    objSubMapB todo fs1 (buildFirstFieldMap fs1) (buildFirstFieldMap fs2) hm1 = objSubB todo fs1 fs2 := by
  induction todo with
  | nil => simp [objSubMapB, objSubB]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rw [objSubMapB.eq_def, objSubB.eq_def]
    dsimp only
    rw [ih]
    congr 1
    have h2m : (buildFirstFieldMap fs2)[k]? = lookupField fs2 k := buildFirstFieldMap_get? fs2 k
    rw [h2m]
    cases h1 : (buildFirstFieldMap fs1)[k]? with
    | none =>
      have hl1 : lookupField fs1 k = none := by rwa [buildFirstFieldMap_get?] at h1
      cases h1' : lookupField fs1 k with
      | none => cases lookupField fs2 k <;> rfl
      | some _ => rw [hl1] at h1'; cases h1'
    | some v1 =>
      have hl1 : lookupField fs1 k = some v1 := by rwa [buildFirstFieldMap_get?] at h1
      cases h1' : lookupField fs1 k with
      | none => rw [hl1] at h1'; cases h1'
      | some v1' =>
        rw [hl1] at h1'; injection h1' with hv; subst hv
        cases lookupField fs2 k <;> rfl

theorem eqv_obj_iff (fs1 fs2 : List (String × Value)) :
    (Value.obj fs1).eqv (Value.obj fs2) ↔
      ∀ k : String,
        match lookupField fs1 k, lookupField fs2 k with
        | none, none => True
        | some v1, some v2 => v1.eqv v2
        | _, _ => False := by
  rw [eqv]
  constructor
  · intro h k
    have hk := h k
    split at hk
    · rename_i h1 h2; simp [h1, h2]
    · rename_i v1 v2 h1 h2; simp [h1, h2]; exact hk
    · cases hk
  · intro h k
    have hk := h k
    split
    · trivial
    · rename_i v1 v2 h1 h2; simp [h1, h2] at hk; exact hk
    · cases hl1 : lookupField fs1 k <;> cases hl2 : lookupField fs2 k <;> simp_all

theorem objSubB_cons (k : String) (v : Value) (rest fs1 fs2 : List (String × Value)) :
    objSubB ((k, v) :: rest) fs1 fs2 =
      ((match lookupField fs1 k, lookupField fs2 k with
        | some v1, some v2 => eqvB v1 v2
        | none, none => true
        | _, _ => false) && objSubB rest fs1 fs2) := by
  rw [objSubB]
  cases h1 : lookupField fs1 k <;> cases h2 : lookupField fs2 k <;> simp

theorem eqv_refl (v : Value) : v.eqv v := by
  match v with
  | .null => simp [eqv]
  | .bool _ => simp [eqv]
  | .num n => simp [eqv, Decimal.eqv_refl]
  | .str _ => simp [eqv]
  | .arr xs =>
    rw [eqv]
    refine ⟨rfl, fun i h1 _ => ?_⟩
    have hlt : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h1)
    exact eqv_refl xs[i]
  | .obj fs =>
    rw [eqv]
    intro k
    cases hlook : lookupField fs k with
    | none => trivial
    | some v1 =>
      have hlt : v1.size < (Value.obj fs).size := size_lt_obj_val (mem_of_lookupField hlook)
      exact eqv_refl v1
termination_by v.size

theorem eqv_symm {a b : Value} (h : a.eqv b) : b.eqv a := by
  match a, b with
  | .null, .null => simp [eqv]
  | .bool b1, .bool b2 => simp [eqv] at h ⊢; exact h.symm
  | .num n1, .num n2 => simp [eqv] at h ⊢; exact Decimal.eqv_symm h
  | .str s1, .str s2 => simp [eqv] at h ⊢; exact h.symm
  | .arr xs, .arr ys =>
    rw [eqv] at h ⊢
    refine ⟨h.1.symm, fun i h1 h2 => ?_⟩
    have hlt : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h2)
    exact eqv_symm (h.2 i h2 h1)
  | .obj fs1, .obj fs2 =>
    rw [eqv_obj_iff] at h ⊢
    intro k
    have hk := h k
    cases h1 : lookupField fs1 k <;> cases h2 : lookupField fs2 k <;> simp [h1, h2] at hk ⊢
    · rename_i v1 v2
      have hlt : v1.size < (Value.obj fs1).size := size_lt_obj_val (mem_of_lookupField h1)
      exact eqv_symm hk
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    simp [eqv] at h
termination_by a.size

theorem eqv_trans {a b c : Value} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  match a, b, c with
  | .null, .null, .null => simp [eqv]
  | .bool _, .bool _, .bool _ => simp [eqv] at hab hbc ⊢; exact Eq.trans hab hbc
  | .num _, .num _, .num _ => simp [eqv] at hab hbc ⊢; exact Decimal.eqv_trans hab hbc
  | .str _, .str _, .str _ => simp [eqv] at hab hbc ⊢; exact Eq.trans hab hbc
  | .arr xs, .arr ys, .arr zs =>
    rw [eqv] at hab hbc ⊢
    refine ⟨Eq.trans hab.1 hbc.1, fun i h1 h3 => ?_⟩
    have h2 : i < ys.length := by omega
    have hlt : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h1)
    exact eqv_trans (hab.2 i h1 h2) (hbc.2 i h2 h3)
  | .obj fs1, .obj fs2, .obj fs3 =>
    rw [eqv_obj_iff] at hab hbc ⊢
    intro k
    have hk1 := hab k
    have hk2 := hbc k
    cases h1 : lookupField fs1 k <;> cases h2 : lookupField fs2 k <;> cases h3 : lookupField fs3 k <;>
      simp [h1, h2, h3] at hk1 hk2 ⊢
    · rename_i v1 v2 v3
      have hlt : v1.size < (Value.obj fs1).size := size_lt_obj_val (mem_of_lookupField h1)
      exact eqv_trans hk1 hk2
  | .null, .bool _, _ | .null, .num _, _ | .null, .str _, _ | .null, .arr _, _ | .null, .obj _, _
  | .bool _, .null, _ | .bool _, .num _, _ | .bool _, .str _, _ | .bool _, .arr _, _ | .bool _, .obj _, _
  | .num _, .null, _ | .num _, .bool _, _ | .num _, .str _, _ | .num _, .arr _, _ | .num _, .obj _, _
  | .str _, .null, _ | .str _, .bool _, _ | .str _, .num _, _ | .str _, .arr _, _ | .str _, .obj _, _
  | .arr _, .null, _ | .arr _, .bool _, _ | .arr _, .num _, _ | .arr _, .str _, _ | .arr _, .obj _, _
  | .obj _, .null, _ | .obj _, .bool _, _ | .obj _, .num _, _ | .obj _, .str _, _ | .obj _, .arr _, _ =>
    simp [eqv] at hab
  | .null, .null, .bool _ | .null, .null, .num _ | .null, .null, .str _ | .null, .null, .arr _ | .null, .null, .obj _
  | .bool _, .bool _, .null | .bool _, .bool _, .num _ | .bool _, .bool _, .str _ | .bool _, .bool _, .arr _ | .bool _, .bool _, .obj _
  | .num _, .num _, .null | .num _, .num _, .bool _ | .num _, .num _, .str _ | .num _, .num _, .arr _ | .num _, .num _, .obj _
  | .str _, .str _, .null | .str _, .str _, .bool _ | .str _, .str _, .num _ | .str _, .str _, .arr _ | .str _, .str _, .obj _
  | .arr _, .arr _, .null | .arr _, .arr _, .bool _ | .arr _, .arr _, .num _ | .arr _, .arr _, .str _ | .arr _, .arr _, .obj _
  | .obj _, .obj _, .null | .obj _, .obj _, .bool _ | .obj _, .obj _, .num _ | .obj _, .obj _, .str _ | .obj _, .obj _, .arr _ =>
    simp [eqv] at hbc
termination_by a.size

theorem eqvB_iff_eqv (a b : Value) : a.eqvB b = true ↔ a.eqv b := by
  match a, b with
  | .null, .null => simp [eqvB, eqv]
  | .bool b1, .bool b2 => simp [eqvB, eqv]
  | .num n1, .num n2 => simp [eqvB, eqv, Decimal.beqFast_iff_eqv]
  | .str s1, .str s2 => simp [eqvB, eqv]
  | .arr xs, .arr ys =>
    rw [eqvB, eqv]
    have aux : ∀ (l1 l2 : List Value),
        (∀ x ∈ l1, x.size < (Value.arr xs).size) →
        (arrEqvB l1 l2 = true ↔
          l1.length = l2.length ∧ ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length),
            l1[i].eqv l2[i]) := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _
        cases l2 with
        | nil => simp [arrEqvB]
        | cons _ _ => simp [arrEqvB]
      | cons x rest ih =>
        intro l2 hsz
        cases l2 with
        | nil => simp [arrEqvB]
        | cons y rest2 =>
          simp only [arrEqvB, Bool.and_eq_true, List.length_cons]
          have hx : x.size < (Value.arr xs).size := hsz x List.mem_cons_self
          have ihx := eqvB_iff_eqv x y
          have ihr := ih rest2 (fun z hz => hsz z (List.mem_cons_of_mem _ hz))
          rw [ihx, ihr]
          constructor
          · rintro ⟨hxy, hlen, hrest⟩
            refine ⟨by omega, fun i h1 h2 => ?_⟩
            cases i with
            | zero => exact hxy
            | succ j => exact hrest j (by omega) (by omega)
          · rintro ⟨hlen, hall⟩
            refine ⟨hall 0 (by omega) (by omega), by omega, fun j h1 h2 => ?_⟩
            exact hall (j + 1) (by omega) (by omega)
    exact aux xs ys (fun x hx => size_lt_arr hx)
  | .obj fs1, .obj fs2 =>
    rw [eqvB, eqv_obj_iff]
    have hbranch :
        (if fs1.length ≥ 8 && fs2.length ≥ 8 then
          let m1 := buildFirstFieldMap fs1
          let m2 := buildFirstFieldMap fs2
          objSubMapB fs1 fs1 m1 m2
            (fun k v h => size_lt_fieldsSize (mem_of_lookupField ((buildFirstFieldMap_get? fs1 k).symm.trans h))) &&
          fs2.all fun (k, _) => m1.contains k
        else
          objSubB fs1 fs1 fs2 && fs2.all fun (k, _) => (lookupField fs1 k).isSome) =
        (objSubB fs1 fs1 fs2 && fs2.all fun (k, _) => (lookupField fs1 k).isSome) := by
      split
      · dsimp only
        rw [objSubMapB_eq_objSubB]
        congr 1; congr 1; funext ⟨k, _⟩
        exact buildFirstFieldMap_contains fs1 k
      · rfl
    rw [hbranch]
    simp only [Bool.and_eq_true, List.all_eq_true]
    have aux : ∀ (todo : List (String × Value)),
        (objSubB todo fs1 fs2 = true ↔
          ∀ kv ∈ todo,
            match lookupField fs1 kv.1, lookupField fs2 kv.1 with
            | none, none => True
            | some v1, some v2 => v1.eqv v2
            | _, _ => False) := by
      intro todo
      induction todo with
      | nil => simp [objSubB]
      | cons kv rest ih =>
        rcases kv with ⟨k, v⟩
        rw [objSubB_cons]
        simp only [Bool.and_eq_true]
        rw [ih]
        have hhead :
            ((match lookupField fs1 k, lookupField fs2 k with
              | some v1, some v2 => v1.eqvB v2
              | none, none => true
              | _, _ => false) = true ↔
             match lookupField fs1 k, lookupField fs2 k with
             | none, none => True
             | some v1, some v2 => v1.eqv v2
             | _, _ => False) := by
          cases h1 : lookupField fs1 k <;> cases h2 : lookupField fs2 k <;> simp
          · rename_i v1 v2
            have hlt : v1.size < (Value.obj fs1).size := size_lt_obj_val (mem_of_lookupField h1)
            exact eqvB_iff_eqv v1 v2
        constructor
        · rintro ⟨hh, ht⟩ kv' hmem
          cases hmem with
          | head => exact hhead.mp hh
          | tail _ hmem' => exact ht kv' hmem'
        · intro hall
          exact ⟨hhead.mpr (hall (k, v) List.mem_cons_self), fun kv' hmem' => hall kv' (List.mem_cons_of_mem _ hmem')⟩
    rw [aux fs1]
    constructor
    · rintro ⟨h1, h2⟩ k
      cases hl1 : lookupField fs1 k with
      | some v1 =>
        have hmem := mem_of_lookupField hl1
        have := h1 (k, v1) hmem
        cases hl2 : lookupField fs2 k with
        | none => simp [hl1, hl2] at this
        | some v2 => simpa [hl1, hl2] using this
      | none =>
        cases hl2 : lookupField fs2 k with
        | none => trivial
        | some v2 =>
          have hmem := mem_of_lookupField hl2
          have hsome := h2 (k, v2) hmem
          simp [hl1] at hsome
    · intro hall
      refine ⟨fun kv _ => hall kv.1, fun kv hmem => ?_⟩
      have hk := hall kv.1
      have h2some := lookupField_isSome_of_mem hmem
      cases hl1 : lookupField fs1 kv.1 with
      | some _ => rfl
      | none =>
        cases hl2 : lookupField fs2 kv.1 with
        | none => simp [hl2] at h2some
        | some _ => simp [hl1, hl2] at hk
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    simp [eqvB, eqv]
termination_by a.size

instance (a b : Value) : Decidable (a.eqv b) :=
  decidable_of_iff (a.eqvB b = true) (eqvB_iff_eqv a b)

instance : BEq Value := ⟨eqvB⟩

instance : EquivBEq Value where
  rfl := (eqvB_iff_eqv _ _).mpr (eqv_refl _)
  symm h := (eqvB_iff_eqv _ _).mpr (eqv_symm ((eqvB_iff_eqv _ _).mp h))
  trans h1 h2 := (eqvB_iff_eqv _ _).mpr (eqv_trans ((eqvB_iff_eqv _ _).mp h1) ((eqvB_iff_eqv _ _).mp h2))

/-! Total, kernel-reducible conversion from `Lean.Json` into `Value` (O(n) time, O(depth) stack,
tail-recursive on arrays, zero `partial`!). -/
mutual
/-- Total conversion from `Lean.Json` into `Value`. -/
def ofJson : Lean.Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (Decimal.ofJsonNumber n)
  | .str s => .str s
  | .arr xs => .arr (ofJsonArray xs xs.size (Nat.le_refl _) [])
  | .obj kvs => .obj (ofJsonTree kvs.inner.inner [])
termination_by j => (sizeOf j, 1)
decreasing_by
  · apply Prod.Lex.left; simp_wf
  · cases kvs with | mk inner => cases inner with | mk t => apply Prod.Lex.left; simp_wf; omega

/-- Tail-recursive backwards array converter (`O(1)` stack depth for arbitrarily large JSON arrays,
zero intermediate `Array.toList` copy). -/
def ofJsonArray (xs : @& Array Lean.Json) (i : Nat) (hi : i ≤ xs.size) (acc : List Value) :
    List Value :=
  match i with
  | 0 => acc
  | i' + 1 =>
    have hlt : i' < xs.size := by omega
    ofJsonArray xs i' (Nat.le_of_lt hlt) (ofJson xs[i'] :: acc)
termination_by (sizeOf xs, i)
decreasing_by
  · apply Prod.Lex.left
    have hmem : xs[i'] ∈ xs.toList := by
      have : i' < xs.toList.length := by simpa using hlt
      exact List.getElem_mem this
    have hlt1 : sizeOf xs[i'] < sizeOf xs.toList := List.sizeOf_lt_of_mem hmem
    have hlt2 : sizeOf xs.toList < sizeOf xs := by cases xs; simp_wf
    omega
  · apply Prod.Lex.right; omega

def ofJsonTree :
    Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) →
    List (String × Value) → List (String × Value)
  | .leaf, acc => acc
  | .inner _ k v l r, acc => ofJsonTree l ((k, ofJson v) :: ofJsonTree r acc)
termination_by t _ => (sizeOf t, 0)
decreasing_by
  · apply Prod.Lex.left; simp_wf; omega
  · apply Prod.Lex.left; simp_wf; omega
  · apply Prod.Lex.left; simp_wf; omega
end

theorem ofJson_null : ofJson .null = .null := by simp [ofJson]
theorem ofJson_bool (b : Bool) : ofJson (.bool b) = .bool b := by simp [ofJson]
theorem ofJson_num (n : Lean.JsonNumber) : ofJson (.num n) = .num (Decimal.ofJsonNumber n) := by simp [ofJson]
theorem ofJson_str (s : String) : ofJson (.str s) = .str s := by simp [ofJson]

private theorem ofJsonArray_eq_take_map (xs : Array Lean.Json) (i : Nat) (hi : i ≤ xs.size)
    (acc : List Value) :
    ofJsonArray xs i hi acc = (xs.toList.take i).map ofJson ++ acc := by
  induction i generalizing acc with
  | zero => simp [ofJsonArray]
  | succ i' ih =>
    have hlt : i' < xs.toList.length := by simp only [Array.length_toList]; omega
    rw [ofJsonArray, ih (Nat.le_of_lt (by omega)) (ofJson xs[i'] :: acc)]
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    rfl

theorem ofJson_arr (xs : Array Lean.Json) :
    ofJson (.arr xs) = .arr (xs.toList.map ofJson) := by
  rw [ofJson, ofJsonArray_eq_take_map]
  have hlen : xs.toList.length = xs.size := rfl
  rw [← hlen, List.take_length, List.append_nil]

theorem ofJsonTree_append (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json))
    (acc : List (String × Value)) :
    ofJsonTree t acc = ofJsonTree t [] ++ acc := by
  induction t generalizing acc with
  | leaf => simp [ofJsonTree]
  | inner sz k v l r ihl ihr =>
    simp only [ofJsonTree]
    rw [ihl, ihr acc, ihl ((k, ofJson v) :: ofJsonTree r []), List.append_assoc, List.cons_append]

theorem ofJsonTree_eq_map_toListModel (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    ofJsonTree t [] = t.toListModel.map fun e => (e.1, ofJson e.2) := by
  induction t with
  | leaf => simp [ofJsonTree, Std.DTreeMap.Internal.Impl.toListModel]
  | inner sz k' j' l r ihl ihr =>
    simp only [ofJsonTree, Std.DTreeMap.Internal.Impl.toListModel, List.map_append, List.map_cons]
    rw [ofJsonTree_append, ihl, ihr]

/-- Convert our internal `Value` back to `Lean.Json`.
Object fields are reversed before `Lean.Json.mkObj` (`Std.TreeMap.Raw.ofList`, which is
last-wins) so that `toJson` uses the same first-wins semantics as `Value.lookupField`
and `Value.eqv` even on duplicate-key objects. -/
def toJson : Value → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n.toJsonNumber
  | .str s => .str s
  | .arr xs => .arr (xs.attach.map fun ⟨x, _⟩ => toJson x).toArray
  | .obj fs => Lean.Json.mkObj (fs.reverse.attach.map fun ⟨(k, v), _⟩ => (k, toJson v))
termination_by v => v.size
decreasing_by
  · exact size_lt_arr (by assumption)
  · exact size_lt_obj_val (List.mem_reverse.mp (by assumption))

theorem toJson_arr (xs : List Value) :
    toJson (.arr xs) = .arr (xs.map toJson).toArray := by
  rw [toJson]
  congr 2
  rw [List.map_attach_eq_pmap]
  induction xs with
  | nil => rfl
  | cons x rest ih => simp

private theorem pmap_toJson_attach {P : String × Value → Prop} (gs : List (String × Value))
    (hp : ∀ p ∈ gs, P p) :
    gs.pmap (fun p (h : P p) => match (⟨p, h⟩ : {x // P x}) with | ⟨(k, v), _⟩ => (k, toJson v)) hp =
      gs.map fun p => (p.1, toJson p.2) := by
  induction gs with
  | nil => rfl
  | cons p rest ih => cases p; simp [ih]

theorem toJson_obj (fs : List (String × Value)) :
    toJson (.obj fs) = Lean.Json.mkObj (fs.reverse.map fun p => (p.1, toJson p.2)) := by
  rw [toJson]
  congr 1
  rw [List.map_attach_eq_pmap]
  exact pmap_toJson_attach fs.reverse _

/-- Parse a JSON string into a `Value`. -/
def parse (s : String) : Except String Value :=
  Lean.Json.parse s |>.map ofJson

/-- Pretty-print a `Value` as JSON. -/
def compress (v : Value) : String :=
  v.toJson.compress

instance : ToString Value := ⟨compress⟩
instance : Lean.ToJson Value := ⟨toJson⟩
instance : Lean.FromJson Value := ⟨fun j => .ok (ofJson j)⟩

/-- Primitive JSON type name per JSON Schema Core §4.2.1. -/
def typeName : Value → String
  | .null => "null"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .arr _ => "array"
  | .obj _ => "object"

/-- Check whether `v` satisfies a JSON Schema primitive type string (including `"integer"`). -/
def hasType (ty : String) (v : Value) : Bool :=
  match ty, v with
  | "null", .null => true
  | "boolean", .bool _ => true
  | "number", .num _ => true
  | "integer", .num n => n.isIntegerB
  | "string", .str _ => true
  | "array", .arr _ => true
  | "object", .obj _ => true
  | _, _ => false

/-- Check whether all elements in a list are pairwise non-equivalent under `Value.eqv`. -/
def allUnique : List Value → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x.eqvB y)) && allUnique xs

theorem allUnique_iff (xs : List Value) :
    allUnique xs = true ↔
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ¬xs[i].eqv xs[j] := by
  induction xs with
  | nil => simp [allUnique]
  | cons x rest ih =>
    simp only [allUnique, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
    rw [ih]
    constructor
    · rintro ⟨hno, hrest⟩ i j hi hj hne
      simp only [List.length_cons] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hne
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          intro heq
          have hj' : j' < rest.length := by omega
          have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
          have hb := hno rest[j'] hmem
          have ht := (eqvB_iff_eqv x rest[j']).mpr heq
          exact hb ht
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          intro heq
          have hi' : i' < rest.length := by omega
          have hmem : rest[i'] ∈ rest := List.getElem_mem hi'
          have hb := hno rest[i'] hmem
          have ht := (eqvB_iff_eqv x rest[i']).mpr (eqv_symm heq)
          exact hb ht
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hrest i' j' (by omega) (by omega) (by omega)
    · intro hall
      refine ⟨fun y hy => ?_, fun i j hi hj hne =>
        hall (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      have hne : ¬x.eqv rest[j] := hall 0 (j + 1) (by simp) (by simp; omega) (by omega)
      intro hb
      exact hne ((eqvB_iff_eqv x rest[j]).mp hb)

/-- Predicate stating that an object's field list has no duplicate keys. -/
def UniqueKeys : List (String × Value) → Prop
  | [] => True
  | (k, _) :: rest => (∀ v, (k, v) ∉ rest) ∧ UniqueKeys rest

theorem lookupField_cons_of_ne {k k' : String} {v : Value} {rest : List (String × Value)}
    (hne : k' ≠ k) : lookupField ((k', v) :: rest) k = lookupField rest k := by
  simp [lookupField, beq_false_of_ne hne]

theorem lookupField_eq_some_of_uniqueKeys {fs : List (String × Value)} {k : String} {v : Value}
    (huniq : UniqueKeys fs) (hmem : (k, v) ∈ fs) : lookupField fs k = some v := by
  induction fs with
  | nil => cases hmem
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    rcases huniq with ⟨hnotmem, hrest⟩
    cases hmem with
    | head => simp [lookupField]
    | tail _ hmem' =>
      by_cases heq : k' = k
      · subst heq; exact absurd hmem' (hnotmem v)
      · rw [lookupField_cons_of_ne heq]
        exact ih hrest hmem'

theorem uniqueKeys_iff_nodup_keys {fs : List (String × Value)} :
    UniqueKeys fs ↔ (fs.map Prod.fst).Nodup := by
  induction fs with
  | nil => simp [UniqueKeys]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [UniqueKeys, List.map_cons, List.nodup_cons, ih]
    constructor
    · rintro ⟨hnot, hnd⟩
      refine ⟨fun hmem => ?_, hnd⟩
      rcases List.mem_map.mp hmem with ⟨⟨k', v'⟩, hm, hk⟩
      dsimp only at hk; subst hk
      exact hnot v' hm
    · rintro ⟨hnot, hnd⟩
      refine ⟨fun v' hm => hnot (List.mem_map.mpr ⟨(k, v'), hm, rfl⟩), hnd⟩

theorem uniqueKeys_of_perm {fs1 fs2 : List (String × Value)}
    (h1 : UniqueKeys fs1) (hperm : fs1.Perm fs2) : UniqueKeys fs2 :=
  uniqueKeys_iff_nodup_keys.mpr
    ((hperm.map Prod.fst).nodup_iff.mp (uniqueKeys_iff_nodup_keys.mp h1))

theorem obj_eqv_of_perm {fs1 fs2 : List (String × Value)}
    (h1 : UniqueKeys fs1) (hperm : fs1.Perm fs2) :
    (Value.obj fs1).eqv (Value.obj fs2) := by
  have h2 : UniqueKeys fs2 := uniqueKeys_of_perm h1 hperm
  rw [eqv]
  intro k
  cases hl1 : lookupField fs1 k with
  | none =>
    cases hl2 : lookupField fs2 k with
    | none => trivial
    | some v2 =>
      have hm2 : (k, v2) ∈ fs2 := mem_of_lookupField hl2
      have hm1 : (k, v2) ∈ fs1 := hperm.symm.subset hm2
      have := lookupField_eq_some_of_uniqueKeys h1 hm1
      rw [hl1] at this
      cases this
  | some v1 =>
    have hm1 : (k, v1) ∈ fs1 := mem_of_lookupField hl1
    have hm2 : (k, v1) ∈ fs2 := hperm.subset hm1
    have hl2 : lookupField fs2 k = some v1 := lookupField_eq_some_of_uniqueKeys h2 hm2
    rw [hl2]
    exact eqv_refl v1

/-! ### Recursive Well-Formedness (No Duplicate Object Keys Anywhere) -/

/-- A JSON value is well-formed iff every object anywhere inside it has unique keys. -/
def WellFormed : Value → Prop
  | .null => True
  | .bool _ => True
  | .num _ => True
  | .str _ => True
  | .arr xs => ∀ x ∈ xs, WellFormed x
  | .obj fs => UniqueKeys fs ∧ ∀ kv ∈ fs, WellFormed kv.2
termination_by v => v.size
decreasing_by
  · exact size_lt_arr ‹_›
  · exact size_lt_obj_val ‹_›

theorem wellFormed_arr_iff {xs : List Value} :
    (Value.arr xs).WellFormed ↔ ∀ x ∈ xs, x.WellFormed := by
  rw [WellFormed]

theorem wellFormed_obj_iff {fs : List (String × Value)} :
    (Value.obj fs).WellFormed ↔ UniqueKeys fs ∧ ∀ kv ∈ fs, kv.2.WellFormed := by
  rw [WellFormed]

theorem uniqueKeys_nodup_keys {fs : List (String × Value)} (h : UniqueKeys fs) :
    (fs.map Prod.fst).Nodup :=
  uniqueKeys_iff_nodup_keys.mp h

/-- Executable checker for `UniqueKeys` (no duplicate object keys). -/
def checkUniqueKeys : List (String × Value) → Bool
  | [] => true
  | (k, _) :: rest => !(rest.any fun p => p.1 == k) && checkUniqueKeys rest

theorem checkUniqueKeys_iff (fs : List (String × Value)) :
    checkUniqueKeys fs = true ↔ UniqueKeys fs := by
  induction fs with
  | nil => simp [checkUniqueKeys, UniqueKeys]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [checkUniqueKeys, UniqueKeys, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq, ih]
    constructor
    · rintro ⟨hno, hrest⟩
      refine ⟨fun v' hm => hno (k, v') hm rfl, hrest⟩
    · rintro ⟨hno, hrest⟩
      refine ⟨fun p hm hp => ?_, hrest⟩
      rcases p with ⟨k', v'⟩
      dsimp only at hp; subst hp
      exact hno v' hm

/-- Executable recursive checker for `Value.WellFormed` (no duplicate object keys anywhere). -/
def checkWellFormed : Value → Bool
  | .null => true
  | .bool _ => true
  | .num _ => true
  | .str _ => true
  | .arr xs => xs.attach.all fun ⟨x, _⟩ => checkWellFormed x
  | .obj fs => checkUniqueKeys fs && fs.attach.all fun ⟨(_, v), _⟩ => checkWellFormed v
termination_by v => v.size
decreasing_by
  · exact size_lt_arr (by assumption)
  · exact size_lt_obj_val (by assumption)

theorem checkWellFormed_iff (v : Value) :
    v.checkWellFormed = true ↔ v.WellFormed := by
  match v with
  | .null | .bool _ | .num _ | .str _ => simp [checkWellFormed, WellFormed]
  | .arr xs =>
    rw [checkWellFormed, wellFormed_arr_iff]
    simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
    constructor
    · intro h x hx
      have hsz : x.size < (Value.arr xs).size := size_lt_arr hx
      exact (checkWellFormed_iff x).mp (h x hx)
    · intro h x hx
      have hsz : x.size < (Value.arr xs).size := size_lt_arr hx
      exact (checkWellFormed_iff x).mpr (h x hx)
  | .obj fs =>
    rw [checkWellFormed, wellFormed_obj_iff]
    simp only [Bool.and_eq_true, checkUniqueKeys_iff, List.all_eq_true, List.mem_attach,
      true_implies, Subtype.forall]
    constructor
    · rintro ⟨hu, hall⟩
      refine ⟨hu, fun kv hkv => ?_⟩
      have hsz : kv.2.size < (Value.obj fs).size := size_lt_obj_val hkv
      exact (checkWellFormed_iff kv.2).mp (hall kv hkv)
    · rintro ⟨hu, hall⟩
      refine ⟨hu, fun kv hkv => ?_⟩
      have hsz : kv.2.size < (Value.obj fs).size := size_lt_obj_val hkv
      exact (checkWellFormed_iff kv.2).mpr (hall kv hkv)
termination_by v.size

private theorem findSomeRev?_append_singleton {α β : Type} (xs : List α) (a : α) (f : α → Option β) :
    (xs ++ [a]).findSomeRev? f = (f a).or (xs.findSomeRev? f) := by
  induction xs with
  | nil => simp [List.findSomeRev?]
  | cons x rest ih =>
    simp only [List.cons_append, List.findSomeRev?, ih]
    cases f a <;> cases rest.findSomeRev? f <;> rfl

private theorem findSomeRev?_reverse_toJson (fs : List (String × Value)) (k : String) :
    (fs.reverse.map fun p => (p.1, toJson p.2)).findSomeRev?
        (fun x => if compare x.1 k = Ordering.eq then some x.2 else none) =
      (lookupField fs k).map toJson := by
  induction fs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.reverse_cons, List.map_append, List.map_singleton, findSomeRev?_append_singleton,
      lookupField]
    by_cases h : k' = k
    · subst h; simp
    · have hcmp : compare k' k ≠ Ordering.eq := fun hc => h (Std.LawfulEqCmp.eq_of_compare hc)
      simp only [hcmp, ↓reduceIte, beq_false_of_ne h, Option.none_or]
      exact ih

private theorem uniqueKeys_of_ordered_list
    (l : List ((_ : String) × Lean.Json))
    (hord : List.Pairwise (fun a b => compare a.1 b.1 = Ordering.lt) l) :
    UniqueKeys (l.map fun e => (e.1, ofJson e.2)) := by
  rw [uniqueKeys_iff_nodup_keys]
  have hmap : (l.map fun e => (e.1, ofJson e.2)).map Prod.fst = l.map Sigma.fst := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp
  rw [hmap]
  clear hmap
  induction l with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    rw [List.pairwise_cons] at hord
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hord.2⟩
    rcases List.mem_map.mp hmem with ⟨e', hm', heq⟩
    have hlt : compare e.1 e'.1 = Ordering.lt := hord.1 e' hm'
    rw [heq] at hlt
    rw [Std.ReflCmp.compare_self (cmp := compare)] at hlt
    cases hlt

private theorem lookupField_ofJsonTree_of_wf
    (m : Std.TreeMap.Raw String Lean.Json compare) (hwf : m.WF) (k : String) :
    lookupField (ofJsonTree m.inner.inner []) k = (m[k]?).map ofJson := by
  rw [ofJsonTree_eq_map_toListModel]
  have huniq : UniqueKeys (m.inner.inner.toListModel.map fun e => (e.1, ofJson e.2)) :=
    uniqueKeys_of_ordered_list m.inner.inner.toListModel hwf.out.out.ordered
  cases hg : m[k]? with
  | some j =>
    have hmemToList : (k, j) ∈ m.toList := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mpr hg
    have hmemModel : (k, j) ∈ Std.DTreeMap.Internal.Impl.Const.toList m.inner.inner := hmemToList
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map] at hmemModel
    rcases List.mem_map.mp hmemModel with ⟨e, he, hpair⟩
    have h1 : e.1 = k := congrArg Prod.fst hpair
    have h2 : e.2 = j := congrArg Prod.snd hpair
    have hmem : (k, ofJson j) ∈ m.inner.inner.toListModel.map fun e => (e.1, ofJson e.2) :=
      List.mem_map.mpr ⟨e, he, by simp [h1, h2]⟩
    exact lookupField_eq_some_of_uniqueKeys huniq hmem
  | none =>
    cases hl : lookupField (m.inner.inner.toListModel.map fun e => (e.1, ofJson e.2)) k with
    | none => rfl
    | some w =>
      have hmem := mem_of_lookupField hl
      rcases List.mem_map.mp hmem with ⟨e, he, hpair⟩
      have h1 : e.1 = k := congrArg Prod.fst hpair
      have hmemToList : (e.1, e.2) ∈ m.toList := by
        change (e.1, e.2) ∈ Std.DTreeMap.Internal.Impl.Const.toList m.inner.inner
        rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      have hget := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hmemToList
      rw [h1, hg] at hget
      cases hget

/-- **Round-Trip Equivalence of `Value.toJson` and `Value.ofJson`**: because `Value.toJson`
uses first-wins key resolution matching `Value.lookupField`, converting any `Value` (even one
with duplicate keys!) to `Lean.Json` and back yields a semantically equivalent `Value`. -/
theorem ofJson_toJson_eqv (v : Value) : (ofJson v.toJson).eqv v := by
  match v with
  | .null => simp [toJson, ofJson, eqv]
  | .bool b => simp [toJson, ofJson, eqv]
  | .num n =>
    simp only [toJson, ofJson, Decimal.ofJsonNumber, Decimal.toJsonNumber, eqv]
    exact Decimal.eqv_refl n
  | .str s => simp [toJson, ofJson, eqv]
  | .arr xs =>
    rw [toJson_arr, ofJson_arr, eqv]
    simp only [List.map_map, List.length_map, true_and]
    intro i h1 h2
    simp only [List.getElem_map, Function.comp_apply]
    have hsz : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h2)
    exact ofJson_toJson_eqv xs[i]
  | .obj fs =>
    rw [toJson_obj]
    unfold Lean.Json.mkObj
    rw [ofJson, eqv_obj_iff]
    intro k
    let kvs := fs.reverse.map fun p => (p.1, toJson p.2)
    let m : Std.TreeMap.Raw String Lean.Json compare := Std.TreeMap.Raw.ofList kvs compare
    have hwf : m.WF := Std.TreeMap.Raw.WF.ofList
    change match lookupField (ofJsonTree m.inner.inner []) k, lookupField fs k with
      | none, none => True | some v1, some v2 => v1.eqv v2 | _, _ => False
    rw [lookupField_ofJsonTree_of_wf m hwf k]
    have hget : m[k]? =
        kvs.findSomeRev? (fun x => if compare x.1 k = Ordering.eq then some x.2 else none) := by
      change Std.DTreeMap.Internal.Impl.Const.get? m.inner.inner k = _
      have himpl : m.inner.inner =
          (Std.DTreeMap.Internal.Impl.Const.insertMany Std.DTreeMap.Internal.Impl.empty kvs
            (Std.DTreeMap.Internal.Impl.WF.balanced Std.DTreeMap.Internal.Impl.WF.empty)).val := rfl
      rw [himpl, Std.DTreeMap.Internal.Impl.Const.get?_insertMany_list Std.DTreeMap.Internal.Impl.WF.empty]
      have hempty : Std.DTreeMap.Internal.Impl.Const.get?
          (Std.DTreeMap.Internal.Impl.empty : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) k = none := rfl
      rw [hempty, Option.or_none]
    rw [hget, findSomeRev?_reverse_toJson]
    cases hl : lookupField fs k with
    | none => trivial
    | some w =>
      have hsz : w.size < (Value.obj fs).size := size_lt_obj_val (mem_of_lookupField hl)
      exact ofJson_toJson_eqv w
termination_by v.size

theorem eqv_obj_lookup_some {fs1 fs2 : List (String × Value)}
    (heqv : (Value.obj fs1).eqv (Value.obj fs2)) {k : String} {v1 : Value}
    (h1 : lookupField fs1 k = some v1) :
    ∃ v2, lookupField fs2 k = some v2 ∧ v1.eqv v2 := by
  have hk := (eqv_obj_iff fs1 fs2).mp heqv k
  rw [h1] at hk
  cases h2 : lookupField fs2 k with
  | none => rw [h2] at hk; exact False.elim hk
  | some v2 => rw [h2] at hk; exact ⟨v2, rfl, hk⟩

theorem eqv_obj_mem_keys_iff {fs1 fs2 : List (String × Value)}
    (h1 : UniqueKeys fs1) (h2 : UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2)) (k : String) :
    k ∈ fs1.map Prod.fst ↔ k ∈ fs2.map Prod.fst := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨⟨k', v1⟩, hmem1, rfl⟩
    have hl1 := lookupField_eq_some_of_uniqueKeys h1 hmem1
    rcases eqv_obj_lookup_some heqv hl1 with ⟨v2, hl2, _⟩
    exact List.mem_map.mpr ⟨(k', v2), mem_of_lookupField hl2, rfl⟩
  · intro hm
    rcases List.mem_map.mp hm with ⟨⟨k', v2⟩, hmem2, rfl⟩
    have hl2 := lookupField_eq_some_of_uniqueKeys h2 hmem2
    rcases eqv_obj_lookup_some (eqv_symm heqv) hl2 with ⟨v1, hl1, _⟩
    exact List.mem_map.mpr ⟨(k', v1), mem_of_lookupField hl1, rfl⟩

theorem eqv_obj_keys_perm {fs1 fs2 : List (String × Value)}
    (h1 : UniqueKeys fs1) (h2 : UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2)) :
    (fs1.map Prod.fst).Perm (fs2.map Prod.fst) := by
  exact (List.perm_ext_iff_of_nodup (uniqueKeys_nodup_keys h1) (uniqueKeys_nodup_keys h2)).mpr
    (eqv_obj_mem_keys_iff h1 h2 heqv)

theorem eqv_obj_length_eq {fs1 fs2 : List (String × Value)}
    (h1 : UniqueKeys fs1) (h2 : UniqueKeys fs2)
    (heqv : (Value.obj fs1).eqv (Value.obj fs2)) :
    fs1.length = fs2.length := by
  have hp := eqv_obj_keys_perm h1 h2 heqv
  have hlen := hp.length_eq
  simpa using hlen

/-! ### Exact Syntactic Equality (`structEq`) -/

mutual
/-- Exact syntactic equality on `Value` (unlike `eqvB`, distinguishes `1` from `1.0` and object key order). -/
def structEq : Value → Value → Bool
  | .null, .null => true
  | .bool b1, .bool b2 => b1 == b2
  | .num n1, .num n2 => decide (n1 = n2)
  | .str s1, .str s2 => s1 == s2
  | .arr xs, .arr ys => arrStructEq xs ys
  | .obj fs1, .obj fs2 => objStructEq fs1 fs2
  | _, _ => false

def arrStructEq : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => structEq x y && arrStructEq xs ys
  | _, _ => false

def objStructEq : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (k1, v1) :: fs1, (k2, v2) :: fs2 => (k1 == k2) && structEq v1 v2 && objStructEq fs1 fs2
  | _, _ => false
end

theorem structEq_iff (a b : Value) : structEq a b = true ↔ a = b := by
  match a, b with
  | .null, .null => simp [structEq]
  | .bool b1, .bool b2 => simp [structEq]
  | .num n1, .num n2 => simp [structEq]
  | .str s1, .str s2 => simp [structEq]
  | .arr xs, .arr ys =>
    simp only [structEq, Value.arr.injEq]
    have aux : ∀ (l1 l2 : List Value),
        (∀ x ∈ l1, x.size < (Value.arr xs).size) →
        (arrStructEq l1 l2 = true ↔ l1 = l2) := by
      intro l1
      induction l1 with
      | nil => intro l2 _; cases l2 <;> simp [arrStructEq]
      | cons x rest ih =>
        intro l2 hsz
        cases l2 with
        | nil => simp [arrStructEq]
        | cons y rest2 =>
          have hx : x.size < (Value.arr xs).size := hsz x List.mem_cons_self
          simp only [arrStructEq, Bool.and_eq_true, List.cons.injEq]
          rw [structEq_iff x y, ih rest2 (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
    exact aux xs ys (fun x hx => size_lt_arr hx)
  | .obj fs1, .obj fs2 =>
    simp only [structEq, Value.obj.injEq]
    have aux : ∀ (l1 l2 : List (String × Value)),
        (∀ kv ∈ l1, kv.2.size < (Value.obj fs1).size) →
        (objStructEq l1 l2 = true ↔ l1 = l2) := by
      intro l1
      induction l1 with
      | nil => intro l2 _; cases l2 <;> simp [objStructEq]
      | cons kv1 rest1 ih =>
        rcases kv1 with ⟨k1, v1⟩
        intro l2 hsz
        cases l2 with
        | nil => simp [objStructEq]
        | cons kv2 rest2 =>
          rcases kv2 with ⟨k2, v2⟩
          have hv : v1.size < (Value.obj fs1).size := hsz (k1, v1) List.mem_cons_self
          simp only [objStructEq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
          rw [structEq_iff v1 v2, ih rest2 (fun kv hkv => hsz kv (List.mem_cons_of_mem _ hkv))]
    exact aux fs1 fs2 (fun kv hkv => size_lt_obj_val hkv)
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    simp [structEq]
termination_by a.size

instance : DecidableEq Value := fun a b =>
  decidable_of_iff (structEq a b = true) (structEq_iff a b)

end Value

/-! ### Canonicalized Values (`CanonValue`) & O(n) Verified `allUniqueFast` -/

/--
Canonical normal form of a JSON `Value`:
- `num` is `Decimal.normalize`d (so `1` and `1.00` become identical)
- `obj` keys are first-wins deduplicated and sorted strictly ascending by key (so object key
  permutations become bit-identical)

Because `a.canonicalize = b.canonicalize ↔ a.eqv b`, `CanonValue` supports a sound
`LawfulBEq` and `Hashable`, powering O(n) `uniqueItems` and O(1) `enum` hash lookup!
-/
inductive CanonValue where
  | null
  | bool (b : Bool)
  | num (n : Decimal)
  | str (s : String)
  | arr (items : List CanonValue)
  | obj (fields : List (String × CanonValue))
  deriving Repr, Inhabited

namespace CanonValue

mutual
def beq : CanonValue → CanonValue → Bool
  | .null, .null => true
  | .bool b1, .bool b2 => b1 == b2
  | .num n1, .num n2 => decide (n1 = n2)
  | .str s1, .str s2 => s1 == s2
  | .arr xs, .arr ys => arrBeq xs ys
  | .obj fs1, .obj fs2 => objBeq fs1 fs2
  | _, _ => false

def arrBeq : List CanonValue → List CanonValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && arrBeq xs ys
  | _, _ => false

def objBeq : List (String × CanonValue) → List (String × CanonValue) → Bool
  | [], [] => true
  | (k1, v1) :: fs1, (k2, v2) :: fs2 => (k1 == k2) && beq v1 v2 && objBeq fs1 fs2
  | _, _ => false
end

mutual
def size : CanonValue → Nat
  | .null => 1
  | .bool _ => 1
  | .num _ => 1
  | .str _ => 1
  | .arr xs => 1 + listSize xs
  | .obj fs => 1 + fieldsSize fs

def listSize : List CanonValue → Nat
  | [] => 0
  | x :: xs => size x + listSize xs

def fieldsSize : List (String × CanonValue) → Nat
  | [] => 0
  | (_, v) :: rest => 1 + size v + fieldsSize rest
end

private theorem size_lt_arr {x : CanonValue} {xs : List CanonValue} (h : x ∈ xs) :
    x.size < (CanonValue.arr xs).size := by
  simp only [size]
  induction xs with
  | nil => cases h
  | cons y rest ih =>
    simp only [listSize]
    cases h with
    | head => omega
    | tail _ hm => have := ih hm; omega

private theorem size_lt_obj {k : String} {v : CanonValue} {fs : List (String × CanonValue)}
    (h : (k, v) ∈ fs) : v.size < (CanonValue.obj fs).size := by
  simp only [size]
  induction fs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [fieldsSize]
    cases h with
    | head => omega
    | tail _ hm => have := ih hm; omega

theorem beq_iff_eq (a b : CanonValue) : a.beq b = true ↔ a = b := by
  match a, b with
  | .null, .null => simp [beq]
  | .bool _, .bool _ => simp [beq]
  | .num _, .num _ => simp [beq]
  | .str _, .str _ => simp [beq]
  | .arr xs, .arr ys =>
    simp only [beq, CanonValue.arr.injEq]
    have aux : ∀ (l1 l2 : List CanonValue),
        (∀ x ∈ l1, x.size < (CanonValue.arr xs).size) →
        (arrBeq l1 l2 = true ↔ l1 = l2) := by
      intro l1
      induction l1 with
      | nil => intro l2 _; cases l2 <;> simp [arrBeq]
      | cons x r1 ih =>
        intro l2 hsz
        cases l2 with
        | nil => simp [arrBeq]
        | cons y r2 =>
          have hx := hsz x List.mem_cons_self
          simp only [arrBeq, Bool.and_eq_true, List.cons.injEq]
          rw [beq_iff_eq x y, ih r2 (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
    exact aux xs ys (fun _ h => size_lt_arr h)
  | .obj fs1, .obj fs2 =>
    simp only [beq, CanonValue.obj.injEq]
    have aux : ∀ (l1 l2 : List (String × CanonValue)),
        (∀ p ∈ l1, p.2.size < (CanonValue.obj fs1).size) →
        (objBeq l1 l2 = true ↔ l1 = l2) := by
      intro l1
      induction l1 with
      | nil => intro l2 _; cases l2 <;> simp [objBeq]
      | cons p1 r1 ih =>
        rcases p1 with ⟨k1, v1⟩
        intro l2 hsz
        cases l2 with
        | nil => simp [objBeq]
        | cons p2 r2 =>
          rcases p2 with ⟨k2, v2⟩
          have hv := hsz (k1, v1) List.mem_cons_self
          simp only [objBeq, Bool.and_eq_true, _root_.beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
          rw [beq_iff_eq v1 v2, ih r2 (fun p hp => hsz p (List.mem_cons_of_mem _ hp))]
    exact aux fs1 fs2 (fun _ h => size_lt_obj h)
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    simp [beq]
termination_by a.size

instance : BEq CanonValue := ⟨CanonValue.beq⟩

instance : LawfulBEq CanonValue where
  eq_of_beq h := (beq_iff_eq _ _).mp h
  rfl := (beq_iff_eq _ _).mpr rfl

instance : DecidableEq CanonValue := fun a b =>
  decidable_of_iff (a.beq b = true) (beq_iff_eq a b)

mutual
def hashVal : CanonValue → UInt64
  | .null => 11
  | .bool b => mixHash 17 (Hashable.hash b)
  | .num d => mixHash 23 (Hashable.hash d)
  | .str s => mixHash 31 (Hashable.hash s)
  | .arr xs => mixHash 37 (arrHash xs 1)
  | .obj fs => mixHash 43 (objHash fs 1)

def arrHash : List CanonValue → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => arrHash xs (mixHash acc (hashVal x))

def objHash : List (String × CanonValue) → UInt64 → UInt64
  | [], acc => acc
  | (k, v) :: fs, acc => objHash fs (mixHash acc (mixHash (Hashable.hash k) (hashVal v)))
end

instance : Hashable CanonValue := ⟨CanonValue.hashVal⟩

end CanonValue

namespace Value

def dedupFirstGo {α : Type} (seen : Std.HashSet String) (acc : List (String × α)) :
    List (String × α) → List (String × α)
  | [] => acc.reverse
  | (k, v) :: rest =>
    let (present, seen') := seen.containsThenInsert k
    if present then dedupFirstGo seen' acc rest
    else dedupFirstGo seen' ((k, v) :: acc) rest

def dedupFirst {α : Type} (fs : List (String × α)) : List (String × α) :=
  dedupFirstGo (Std.HashSet.emptyWithCapacity fs.length) [] fs

def lookupAssoc {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else lookupAssoc rest key

private theorem lookupAssoc_map_val {α β : Type} (f : α → β) (fs : List (String × α)) (k : String) :
    lookupAssoc (fs.map fun p => (p.1, f p.2)) k = (lookupAssoc fs k).map f := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, lookupAssoc]
    split <;> simp [ih]

private theorem lookupAssoc_eq_lookupField (fs : List (String × Value)) (k : String) :
    lookupAssoc fs k = lookupField fs k := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [lookupAssoc, lookupField]
    split <;> simp [ih]

private theorem dedupFirstGo_spec {α : Type} (fs : List (String × α))
    (seen : Std.HashSet String) (acc : List (String × α))
    (haccNodup : (acc.map Prod.fst).Nodup)
    (haccInSeen : ∀ p ∈ acc, seen.contains p.1 = true) :
    ((dedupFirstGo seen acc fs).map Prod.fst).Nodup ∧
    (∀ k v, (k, v) ∈ dedupFirstGo seen acc fs ↔
      (k, v) ∈ acc ∨ (seen.contains k = false ∧ lookupAssoc fs k = some v)) := by
  induction fs generalizing seen acc with
  | nil =>
    simp only [dedupFirstGo, List.map_reverse, List.mem_reverse, lookupAssoc]
    exact ⟨(List.reverse_perm _).nodup_iff.mpr haccNodup, fun k v => by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [dedupFirstGo, lookupAssoc, Std.HashSet.containsThenInsert_fst,
      Std.HashSet.containsThenInsert_snd]
    by_cases hc : seen.contains k' = true
    · simp only [hc, ↓reduceIte]
      have hseen' : ∀ p ∈ acc, (seen.insert k').contains p.1 = true := by
        intro p hp
        rw [Std.HashSet.contains_insert]
        simp [haccInSeen p hp]
      rcases ih (seen.insert k') acc haccNodup hseen' with ⟨hn, hmem⟩
      refine ⟨hn, fun k v => ?_⟩
      rw [hmem]
      by_cases hk : k' = k
      · subst hk; simp [hc, Std.HashSet.contains_insert]
      · simp [beq_false_of_ne hk, Std.HashSet.contains_insert]
    · have hcf : seen.contains k' = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hnotInAcc : k' ∉ acc.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        have := haccInSeen p hp
        simp [this] at hcf
      have hnodup' : (((k', v') :: acc).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hnotInAcc, haccNodup⟩
      have hseen' : ∀ p ∈ (k', v') :: acc, (seen.insert k').contains p.1 = true := by
        intro p hp
        rw [Std.HashSet.contains_insert]
        cases hp with
        | head => simp
        | tail _ hp' => simp [haccInSeen p hp']
      rcases ih (seen.insert k') ((k', v') :: acc) hnodup' hseen' with ⟨hn, hmem⟩
      refine ⟨hn, fun k v => ?_⟩
      rw [hmem]
      simp only [List.mem_cons, Prod.mk.injEq, Std.HashSet.contains_insert]
      by_cases hk : k' = k
      · subst hk
        simp only [beq_self_eq_true, Bool.true_or, Bool.true_eq_false, false_and, or_false,
          true_and, hcf, true_and, Option.some.injEq, ↓reduceIte]
        constructor
        · rintro (rfl | hacc)
          · exact Or.inr rfl
          · exact Or.inl hacc
        · rintro (hacc | rfl)
          · exact Or.inr hacc
          · exact Or.inl rfl
      · have hkf : (k' == k) = false := beq_false_of_ne hk
        have hk' : k ≠ k' := fun h => hk h.symm
        simp [hkf, hk']

private theorem dedupFirst_spec {α : Type} (fs : List (String × α)) :
    ((dedupFirst fs).map Prod.fst).Nodup ∧
    (∀ k v, (k, v) ∈ dedupFirst fs ↔ lookupAssoc fs k = some v) := by
  unfold dedupFirst
  rcases dedupFirstGo_spec fs (Std.HashSet.emptyWithCapacity fs.length) [] List.nodup_nil
    (fun _ h => by cases h) with ⟨hn, hmem⟩
  refine ⟨hn, fun k v => ?_⟩
  rw [hmem]
  simp

def isStrictlySortedKeysGo {α : Type} (prev : String) : List (String × α) → Bool
  | [] => true
  | (k, _) :: rest => decide (prev < k) && isStrictlySortedKeysGo k rest

def isStrictlySortedKeys {α : Type} : List (String × α) → Bool
  | [] => true
  | (k, _) :: rest => isStrictlySortedKeysGo k rest

def sortCanonFields (fs : List (String × CanonValue)) : List (String × CanonValue) :=
  if isStrictlySortedKeys fs then fs
  else (dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))

private theorem string_le_trans (a b c : String) : a ≤ b → b ≤ c → a ≤ c :=
  Std.le_trans

private theorem string_le_total (a b : String) : a ≤ b ∨ b ≤ a :=
  Std.le_total

private theorem string_lt_of_le_of_ne {a b : String} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Std.lt_of_le_of_ne hle hne

private theorem string_lt_irrefl (a : String) : ¬(a < a) := Std.lt_irrefl

private theorem string_lt_asymm {a b : String} (h : a < b) : ¬(b < a) :=
  fun h2 => Std.lt_irrefl (Std.lt_trans h h2)

private theorem isStrictlySortedKeysGo_spec {α : Type} (prev : String) (fs : List (String × α))
    (h : isStrictlySortedKeysGo prev fs = true) :
    (∀ p ∈ fs, prev < p.1) ∧ fs.Pairwise (fun a b => a.1 < b.1) := by
  induction fs generalizing prev with
  | nil => exact ⟨fun _ hm => (by cases hm), List.Pairwise.nil⟩
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [isStrictlySortedKeysGo, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases ih k h.2 with ⟨hgt, hpw⟩
    refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨hgt, hpw⟩⟩
    cases hq with
    | head => exact h.1
    | tail _ hq' => exact Std.lt_trans h.1 (hgt q hq')

private theorem isStrictlySortedKeys_pairwise {α : Type} {fs : List (String × α)}
    (h : isStrictlySortedKeys fs = true) :
    fs.Pairwise (fun a b => a.1 < b.1) := by
  cases fs with
  | nil => exact List.Pairwise.nil
  | cons p rest =>
    rcases p with ⟨k, v⟩
    rcases isStrictlySortedKeysGo_spec k rest h with ⟨hgt, hpw⟩
    exact List.pairwise_cons.mpr ⟨hgt, hpw⟩

private theorem mem_iff_lookupAssoc_of_pairwise_lt {α : Type} {fs : List (String × α)}
    (hpw : fs.Pairwise (fun a b => a.1 < b.1)) (k : String) (v : α) :
    (k, v) ∈ fs ↔ lookupAssoc fs k = some v := by
  induction fs with
  | nil => simp [lookupAssoc]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    rw [List.pairwise_cons] at hpw
    simp only [lookupAssoc, List.mem_cons, Prod.mk.injEq]
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, true_and]
      constructor
      · rintro (rfl | hmem)
        · rfl
        · exact absurd (hpw.1 (k', v) hmem) (string_lt_irrefl k')
      · intro hv; exact Or.inl hv.symm
    · have hkf : (k' == k) = false := beq_false_of_ne hk
      have hk' : k ≠ k' := fun h => hk h.symm
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, hk', false_and, false_or]
      exact ih hpw.2

private theorem sortCanonFields_spec (fs : List (String × CanonValue)) :
    (sortCanonFields fs).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ k v, (k, v) ∈ sortCanonFields fs ↔ lookupAssoc fs k = some v) := by
  unfold sortCanonFields
  split
  · rename_i hsorted
    have hpw := isStrictlySortedKeys_pairwise hsorted
    exact ⟨hpw, mem_iff_lookupAssoc_of_pairwise_lt hpw⟩
  · rcases dedupFirst_spec fs with ⟨hnodup, hmem⟩
    have hperm : ((dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))).Perm (dedupFirst fs) :=
      List.mergeSort_perm _ _
    have hnodupS : (((dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup :=
      (hperm.map Prod.fst).nodup_iff.mpr hnodup
    have hpwLe : ((dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))).Pairwise
        (fun a b => a.1 ≤ b.1) := by
      have h := List.pairwise_mergeSort
        (le := fun (a b : String × CanonValue) => decide (a.1 ≤ b.1))
        (fun a b c h1 h2 => decide_eq_true (string_le_trans a.1 b.1 c.1 (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun a b => by
          rcases string_le_total a.1 b.1 with h1 | h2
          · simp [h1]
          · simp [h2])
        (dedupFirst fs)
      exact h.imp (fun h => of_decide_eq_true h)
    have hpwNe : ((dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))).Pairwise
        (fun a b => a.1 ≠ b.1) :=
      List.pairwise_map.mp hnodupS
    have hpwLt : ((dedupFirst fs).mergeSort (fun a b => decide (a.1 ≤ b.1))).Pairwise
        (fun a b => a.1 < b.1) := by
      have hboth := List.Pairwise.imp₂ (R := fun a b : String × CanonValue => a.1 ≤ b.1)
        (S := fun a b : String × CanonValue => a.1 ≠ b.1)
        (T := fun a b : String × CanonValue => a.1 < b.1)
        (fun _ _ hle hne => string_lt_of_le_of_ne hle hne) hpwLe hpwNe
      exact hboth
    refine ⟨hpwLt, fun k v => ?_⟩
    rw [hperm.mem_iff, hmem]

private theorem eq_of_pairwise_lt_mem_iff {l1 l2 : List (String × CanonValue)}
    (h1 : l1.Pairwise (fun a b => a.1 < b.1))
    (h2 : l2.Pairwise (fun a b => a.1 < b.1))
    (hmem : ∀ k v, (k, v) ∈ l1 ↔ (k, v) ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons p _ =>
      have := (hmem p.1 p.2).mpr List.mem_cons_self
      cases this
  | cons p1 r1 ih =>
    rcases p1 with ⟨k1, v1⟩
    cases l2 with
    | nil =>
      have := (hmem k1 v1).mp List.mem_cons_self
      cases this
    | cons p2 r2 =>
      rcases p2 with ⟨k2, v2⟩
      rw [List.pairwise_cons] at h1 h2
      have h1in2 := (hmem k1 v1).mp List.mem_cons_self
      have h2in1 := (hmem k2 v2).mpr List.mem_cons_self
      have hhead : (k1, v1) = (k2, v2) := by
        cases h1in2 with
        | head => rfl
        | tail _ hm1 =>
          cases h2in1 with
          | head => rfl
          | tail _ hm2 =>
            have hlt1 : k1 < k2 := h1.1 (k2, v2) hm2
            have hlt2 : k2 < k1 := h2.1 (k1, v1) hm1
            exact absurd hlt2 (string_lt_asymm hlt1)
      cases hhead
      congr 1
      apply ih h1.2 h2.2
      intro k v
      constructor
      · intro hm
        have hne : k1 ≠ k := fun h => by
          subst h; exact string_lt_irrefl k1 (h1.1 (k1, v) hm)
        have h2m := (hmem k v).mp (List.mem_cons_of_mem _ hm)
        cases h2m with
        | head => exact absurd rfl hne
        | tail _ hr => exact hr
      · intro hm
        have hne : k1 ≠ k := fun h => by
          subst h; exact string_lt_irrefl k1 (h2.1 (k1, v) hm)
        have h1m := (hmem k v).mpr (List.mem_cons_of_mem _ hm)
        cases h1m with
        | head => exact absurd rfl hne
        | tail _ hr => exact hr

/-- Canonicalize a JSON `Value` into a unique `CanonValue` normal form. -/
def canonicalize : Value → CanonValue
  | .null => .null
  | .bool b => .bool b
  | .num d => .num d.normalize
  | .str s => .str s
  | .arr xs => .arr (xs.attach.map fun ⟨x, _⟩ => canonicalize x)
  | .obj fs => .obj (sortCanonFields (fs.attach.map fun ⟨(k, v), _⟩ => (k, canonicalize v)))
termination_by v => v.size
decreasing_by
  · exact size_lt_arr (by assumption)
  · exact size_lt_obj_val (by assumption)

theorem canonicalize_arr (xs : List Value) :
    canonicalize (.arr xs) = .arr (xs.map canonicalize) := by
  rw [canonicalize]
  congr 1
  rw [List.map_attach_eq_pmap]
  induction xs with
  | nil => rfl
  | cons x rest ih => simp

theorem canonicalize_obj (fs : List (String × Value)) :
    canonicalize (.obj fs) = .obj (sortCanonFields (fs.map fun p => (p.1, canonicalize p.2))) := by
  rw [canonicalize]
  congr 2
  rw [List.map_attach_eq_pmap]
  induction fs with
  | nil => rfl
  | cons p rest ih => simp

/-- **Master Canonicalization Theorem**: two JSON values have identical `CanonValue` normal forms
iff they are semantically equal under `Value.eqv`. -/
theorem canonicalize_eq_iff_eqv (a b : Value) :
    a.canonicalize = b.canonicalize ↔ a.eqv b := by
  match a, b with
  | .null, .null => simp [canonicalize, eqv]
  | .bool b1, .bool b2 => simp [canonicalize, eqv]
  | .num n1, .num n2 =>
    simp only [canonicalize, CanonValue.num.injEq, eqv]
    exact (Decimal.eqv_iff_normalize_eq n1 n2).symm
  | .str s1, .str s2 => simp [canonicalize, eqv]
  | .arr xs, .arr ys =>
    rw [canonicalize_arr, canonicalize_arr, eqv]
    simp only [CanonValue.arr.injEq]
    constructor
    · intro hmap
      have hlen : xs.length = ys.length := by
        have := congrArg List.length hmap; simpa using this
      refine ⟨hlen, fun i h1 h2 => ?_⟩
      have hi : (xs.map canonicalize)[i]'(by simp; omega) = (ys.map canonicalize)[i]'(by simp; omega) := by
        simp [hmap]
      simp only [List.getElem_map] at hi
      have hsz : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h1)
      exact (canonicalize_eq_iff_eqv xs[i] ys[i]).mp hi
    · rintro ⟨hlen, hall⟩
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp only [List.getElem_map]
      have h1' : i < xs.length := by simpa using h1
      have h2' : i < ys.length := by simpa using h2
      have hsz : xs[i].size < (Value.arr xs).size := size_lt_arr (List.getElem_mem h1')
      exact (canonicalize_eq_iff_eqv xs[i] ys[i]).mpr (hall i h1' h2')
  | .obj fs1, .obj fs2 =>
    rw [canonicalize_obj, canonicalize_obj, eqv_obj_iff]
    simp only [CanonValue.obj.injEq]
    rcases sortCanonFields_spec (fs1.map fun p => (p.1, canonicalize p.2)) with ⟨hpw1, hmem1⟩
    rcases sortCanonFields_spec (fs2.map fun p => (p.1, canonicalize p.2)) with ⟨hpw2, hmem2⟩
    constructor
    · intro heq k
      cases hl1 : lookupField fs1 k with
      | none =>
        cases hl2 : lookupField fs2 k with
        | none => trivial
        | some v2 =>
          have hm2 : (k, canonicalize v2) ∈ sortCanonFields (fs2.map fun p => (p.1, canonicalize p.2)) := by
            rw [hmem2, lookupAssoc_map_val, lookupAssoc_eq_lookupField, hl2]; rfl
          rw [← heq, hmem1, lookupAssoc_map_val, lookupAssoc_eq_lookupField, hl1] at hm2
          cases hm2
      | some v1 =>
        have hm1 : (k, canonicalize v1) ∈ sortCanonFields (fs1.map fun p => (p.1, canonicalize p.2)) := by
          rw [hmem1, lookupAssoc_map_val, lookupAssoc_eq_lookupField, hl1]; rfl
        rw [heq, hmem2, lookupAssoc_map_val, lookupAssoc_eq_lookupField] at hm1
        cases hl2 : lookupField fs2 k with
        | none => rw [hl2] at hm1; cases hm1
        | some v2 =>
          rw [hl2] at hm1
          simp only [Option.map, Option.some.injEq] at hm1
          have hsz : v1.size < (Value.obj fs1).size := size_lt_obj_val (mem_of_lookupField hl1)
          exact (canonicalize_eq_iff_eqv v1 v2).mp hm1.symm
    · intro hall
      apply eq_of_pairwise_lt_mem_iff hpw1 hpw2
      intro k cv
      rw [hmem1, hmem2, lookupAssoc_map_val, lookupAssoc_map_val,
          lookupAssoc_eq_lookupField, lookupAssoc_eq_lookupField]
      have hk := hall k
      cases hl1 : lookupField fs1 k <;> cases hl2 : lookupField fs2 k <;> simp [hl1, hl2] at hk ⊢
      · rename_i v1 v2
        have hsz : v1.size < (Value.obj fs1).size := size_lt_obj_val (mem_of_lookupField hl1)
        have hceq := (canonicalize_eq_iff_eqv v1 v2).mpr hk
        rw [hceq]
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    simp [canonicalize, eqv]
termination_by a.size

/-- O(n) hash-set uniqueness check for `uniqueItems`, using `CanonValue` normal forms.
Fast-paths empty/singleton/tiny arrays (`length ≤ 4`) with pairwise `eqvB` to avoid
`CanonValue` + `HashSet` allocation completely. -/
def allUniqueFast (xs : @& List Value) : Bool :=
  match xs with
  | [] | [_] => true
  | [a, b] => !a.eqvB b
  | [a, b, c] => !a.eqvB b && !a.eqvB c && !b.eqvB c
  | [a, b, c, d] =>
    !a.eqvB b && !a.eqvB c && !a.eqvB d &&
    !b.eqvB c && !b.eqvB d && !c.eqvB d
  | _ =>
    let rec go (seen : Std.HashSet CanonValue) : List Value → Bool
      | [] => true
      | x :: rest =>
        let cx := x.canonicalize
        let (present, seen') := seen.containsThenInsert cx
        if present then false
        else go seen' rest
    go (Std.HashSet.emptyWithCapacity xs.length) xs

private theorem all_not_contains_insert (seen : Std.HashSet CanonValue) (x : Value) (xs : List Value) :
    xs.all (fun y => !(seen.insert x.canonicalize).contains y.canonicalize) =
      (xs.all (fun y => !seen.contains y.canonicalize) && !(xs.any fun y => x.eqvB y)) := by
  induction xs with
  | nil => simp
  | cons y r ihr =>
    rw [List.all_cons, List.all_cons, List.any_cons, ihr, Std.HashSet.contains_insert,
        Bool.not_or, Bool.not_or]
    have hbeq : (x.canonicalize == y.canonicalize) = x.eqvB y := by
      cases h1 : (x.canonicalize == y.canonicalize) with
      | true =>
        symm
        exact (eqvB_iff_eqv x y).mpr ((canonicalize_eq_iff_eqv x y).mp (beq_iff_eq.mp h1))
      | false =>
        cases h2 : x.eqvB y with
        | false => rfl
        | true =>
          have heq := (canonicalize_eq_iff_eqv x y).mpr ((eqvB_iff_eqv x y).mp h2)
          have htrue : (x.canonicalize == y.canonicalize) = true := beq_iff_eq.mpr heq
          rw [htrue] at h1; cases h1
    rw [hbeq]
    cases seen.contains y.canonicalize <;> cases x.eqvB y <;>
      cases r.all (fun z => !seen.contains z.canonicalize) <;> cases r.any (fun z => x.eqvB z) <;> rfl

theorem allUniqueFast_go_eq (xs : List Value) (seen : Std.HashSet CanonValue) :
    allUniqueFast.go seen xs =
      (xs.all (fun x => !seen.contains x.canonicalize) && allUnique xs) := by
  induction xs generalizing seen with
  | nil => simp [allUniqueFast.go, allUnique]
  | cons x rest ih =>
    simp only [allUniqueFast.go, List.all_cons, allUnique,
      Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]
    by_cases hcont : seen.contains x.canonicalize = true
    · simp [hcont]
    · have hcf : seen.contains x.canonicalize = false := Bool.eq_false_iff.mpr hcont
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [ih (seen.insert x.canonicalize), all_not_contains_insert]
      cases rest.all (fun y => !seen.contains y.canonicalize) <;>
        cases rest.any (fun y => x.eqvB y) <;> cases allUnique rest <;> rfl

/-- **O(n) `uniqueItems` Equivalence Theorem**: `allUniqueFast` returns the exact same boolean
as the quadratic specification `allUnique` on every JSON array. -/
theorem allUniqueFast_eq_allUnique (xs : List Value) :
    allUniqueFast xs = allUnique xs := by
  match xs with
  | [] => rfl
  | [_] => simp [allUniqueFast, allUnique]
  | [_, _] => simp [allUniqueFast, allUnique]
  | [_, _, _] => simp [allUniqueFast, allUnique, Bool.not_or]
  | [_, _, _, _] => simp [allUniqueFast, allUnique, Bool.not_or, Bool.and_assoc]
  | _ :: _ :: _ :: _ :: _ :: _ =>
    unfold allUniqueFast
    rw [allUniqueFast_go_eq]
    simp

end Value

end Jsonschema
