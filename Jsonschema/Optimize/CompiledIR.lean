module

import all Lean.Data.Json.Basic -- for unfolding `Lean.Json.mkObj` in proofs
public import Std.Data.HashMap
public import Std.Data.HashSet
public import Std.Data.TreeMap.Raw.WF
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.DTreeMap.Internal.Lemmas
public import Jsonschema.Optimize.InlineRefs
public import Jsonschema.Eval.Reference

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval

/-!
# Verified Schema Compiler & Pre-Compiled Fast IR

Compiles annotation-free schemas (`mayNeedAnnotations = false ∧ noSubVocabSwitch = true`) into a
compact, pre-compiled intermediate representation (`CompiledSchema`) that:
1. Applies the verified compiler-focused simplifier (`simplifyForCompile`: vacuous keyword
   stripping, decimal normalization, sibling `if/then/else` folding, `allOf`/`anyOf` flattening,
   singleton disjoint `allOf` merging, dead-keyword pruning, bound tightening, constant folding)
   when `validation && applicator` are active.
2. Emits compact specialized leaf variants (`.bool`, `.typeOnly`, `.numCheck`, `.strCheck`)
   avoiding full `CompiledObj` allocation and RC traffic on leaf schemas.
3. Compiles `type` into a 7-bit `UInt8` bitmask (`compileTypeMask` / `checkTypeMask`).
4. Compiles `enum` into a tag-partitioned `O(1)` lookup table (`CompiledEnum`) for `> 4` entries.
5. Uses `O(1)` UTF-8 byte-size short-circuits (`checkStrLenBounds`) for `minLength`/`maxLength`,
   computing `String.length` at most once.
6. Pre-compiles **every** ECMA-262 regular expression once at compile time and fuses
   `patternProperties` + `additionalProperties` + `propertyNames` into a **single pass** over
   object entries (executing each pattern regex at most once per key).
7. Uses tail-recursive `Value.buildFirstFieldMap` (allocated only after `minProperties`/`maxProperties`
   checks pass) and `O(n)` `Value.allUniqueFast` for `uniqueItems`.
8. Uses `@&`-borrowed direct `mutual` structural recursion (zero `listAllH`/`optBindH` closure
   chains in generated C code).
9. Provides a direct `Lean.Json` evaluator (`evalCompiledJson`) avoiding `Value.ofJson` conversion
   entirely, formally proved equivalent to `evalCompiled cs (Value.ofJson j)` for all well-formed
   `Lean.Json` values (`JsonWF j`).

**Master Theorems**:
- `evalCompiled_iff_validates`:
  `evalCompiled (compilePure ctx.spec.vocabularies s) v = true ↔ Validates reg ctx s v`
- `evalCompiledJson_eq`:
  `JsonWF j → evalCompiledJson cs j = evalCompiled cs (Value.ofJson j)`
-/

/-! ### 1. Pre-Compiled Regex, KeySet & Adaptive Field Lookup Helpers -/

def compileRegex (pat : String) : Option Regex.Compiled :=
  match Regex.compile pat with
  | .ok r => some r
  | .error _ => none

@[inline] def matchCompiledRegex (r? : Option Regex.Compiled) (s : @& String) : Bool :=
  match r? with
  | some r => Regex.isMatch r s
  | none => false

theorem matchCompiledRegex_eq_test (pat : String) (s : String) :
    matchCompiledRegex (compileRegex pat) s = Regex.test pat s := by
  unfold compileRegex matchCompiledRegex Regex.test
  cases Regex.compile pat <;> rfl

/-- Build a `Std.HashSet` from a list of property keys (tail-recursive, pre-sized). -/
def buildKeySet (ks : List String) : Std.HashSet String :=
  ks.foldl (fun s k => s.insert k) (Std.HashSet.emptyWithCapacity ks.length)

private theorem buildKeySet_go_contains (ks : List String) (s : Std.HashSet String) (k : String) :
    (ks.foldl (fun acc k0 => acc.insert k0) s).contains k = (s.contains k || ks.any (· == k)) := by
  induction ks generalizing s with
  | nil => simp
  | cons k0 rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Std.HashSet.contains_insert]
    cases s.contains k <;> cases (k0 == k) <;> cases rest.any (· == k) <;> rfl

theorem buildKeySet_contains_eq (ks : List String) (k : String) :
    (buildKeySet ks).contains k = ks.any (· == k) := by
  unfold buildKeySet
  rw [buildKeySet_go_contains]
  simp

theorem buildKeySet_map_fst_eq {α : Type} (ps : List (String × α)) (k : String) :
    (buildKeySet (ps.map Prod.fst)).contains k = ps.any (fun p => p.1 == k) := by
  rw [buildKeySet_contains_eq]
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [ih]

@[inline] def lookupFieldAdaptive (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value)) (k : @& String) : Option Value :=
  match m? with
  | some m => m[k]?
  | none => Value.lookupField fs k

theorem lookupFieldAdaptive_eq (flag : Bool) (fs : List (String × Value)) (k : String) :
    lookupFieldAdaptive fs (if flag then some (Value.buildFirstFieldMap fs) else none) k =
      Value.lookupField fs k := by
  cases flag <;> simp [lookupFieldAdaptive, Value.buildFirstFieldMap_get?]

/-- Unboxed key-presence check on a `List (String × Value)` (avoids `Option Value` allocation). -/
@[inline] def hasFieldList (fs : @& List (String × Value)) (k : @& String) : Bool :=
  match fs with
  | [] => false
  | (k', _) :: rest => if k' == k then true else hasFieldList rest k

theorem hasFieldList_eq (fs : List (String × Value)) (k : String) :
    hasFieldList fs k = (Value.lookupField fs k).isSome := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [hasFieldList, Value.lookupField]
    cases (k' == k) <;> simp [ih]

/-- Unboxed adaptive key-presence check (zero `Option Value` boxing on both HashMap and list paths). -/
@[inline] def hasFieldAdaptive (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value)) (k : @& String) : Bool :=
  match m? with
  | some m => m.contains k
  | none => hasFieldList fs k

theorem hasFieldAdaptive_eq (flag : Bool) (fs : List (String × Value)) (k : String) :
    hasFieldAdaptive fs (if flag then some (Value.buildFirstFieldMap fs) else none) k =
      (Value.lookupField fs k).isSome := by
  cases flag <;> simp [hasFieldAdaptive, hasFieldList_eq, Value.buildFirstFieldMap_contains]

theorem hasFieldAdaptive_eq_lookup (fs : List (String × Value))
    (m? : Option (Std.HashMap String Value)) (k : String) :
    hasFieldAdaptive fs m? k = (lookupFieldAdaptive fs m? k).isSome := by
  cases m? with
  | none => exact hasFieldList_eq fs k
  | some m => simp [hasFieldAdaptive, lookupFieldAdaptive, Std.HashMap.isSome_getElem?_eq_contains]

/-- Unboxed 3-variant result for `patternProperties` per-field evaluation (compiles to a scalar
`uint8_t` with zero heap allocation, replacing `Option Bool`). -/
inductive PatPropRes where
  | failed
  | noMatch
  | matched
  deriving DecidableEq, Repr

/-! ### 2. 7-Bit `UInt8` Type Mask -/

/-- Bit position for each JSON Schema primitive type. -/
@[inline] def simpleTypeBit : SimpleType → UInt8
  | .null    => 1
  | .boolean => 2
  | .object  => 4
  | .array   => 8
  | .number  => 16
  | .integer => 32
  | .string  => 64

/-- Bitmask with all 7 JSON Schema primitive types enabled. -/
def allTypesMask : UInt8 := 127

/-- Compile a `type` list into a single 7-bit `UInt8` bitmask. -/
def compileTypeMask (ts : List SimpleType) : UInt8 :=
  ts.foldl (fun acc t => acc ||| simpleTypeBit t) 0

/-- O(1) bitmask type check on `Value`. -/
@[inline] def checkTypeMask (mask : UInt8) (v : @& Value) : Bool :=
  match v with
  | .null   => (mask &&& 1) != 0
  | .bool _ => (mask &&& 2) != 0
  | .obj _  => (mask &&& 4) != 0
  | .arr _  => (mask &&& 8) != 0
  | .str _  => (mask &&& 64) != 0
  | .num n  =>
    if (mask &&& 16) != 0 then true
    else if (mask &&& 32) != 0 then n.isIntegerB
    else false

/-- O(1) bitmask type check directly on `Lean.Json` (zero `Value` allocation). -/
@[inline] def checkTypeMaskJson (mask : UInt8) (j : @& Lean.Json) : Bool :=
  match j with
  | .null   => (mask &&& 1) != 0
  | .bool _ => (mask &&& 2) != 0
  | .obj _  => (mask &&& 4) != 0
  | .arr _  => (mask &&& 8) != 0
  | .str _  => (mask &&& 64) != 0
  | .num n  =>
    if (mask &&& 16) != 0 then true
    else if (mask &&& 32) != 0 then Decimal.isIntegerFields n.mantissa n.exponent
    else false

theorem checkTypeMaskJson_eq (mask : UInt8) (j : Lean.Json) :
    checkTypeMaskJson mask j = checkTypeMask mask (Value.ofJson j) := by
  cases j <;> simp [checkTypeMaskJson, checkTypeMask, Decimal.isIntegerB, Decimal.ofJsonNumber,
    Value.ofJson_null, Value.ofJson_bool, Value.ofJson_num, Value.ofJson_str,
    Value.ofJson_arr, Value.ofJson]

private theorem uint8_or_eq_zero_iff (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hbv : (x ||| y).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec h
    constructor
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi' := congrArg (fun bv : BitVec 8 => bv[i]'hi) hbv
      simp only [UInt8.toBitVec_or, UInt8.toBitVec_zero, BitVec.getElem_or, BitVec.getElem_zero,
        Bool.or_eq_false_iff] at hi' ⊢
      exact hi'.1
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi' := congrArg (fun bv : BitVec 8 => bv[i]'hi) hbv
      simp only [UInt8.toBitVec_or, UInt8.toBitVec_zero, BitVec.getElem_or, BitVec.getElem_zero,
        Bool.or_eq_false_iff] at hi' ⊢
      exact hi'.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem uint8_and_or_ne_zero (a b bit : UInt8) :
    (((a ||| b) &&& bit) != 0) = (((a &&& bit) != 0) || ((b &&& bit) != 0)) := by
  have hdist : (a ||| b) &&& bit = (a &&& bit) ||| (b &&& bit) := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases bit.toBitVec[i] <;> rfl
  rw [hdist]
  cases h1 : ((a &&& bit) == 0) <;> cases h2 : ((b &&& bit) == 0)
  · simp only [bne, h1, Bool.not_false, Bool.true_or]
    have hne : ((a &&& bit) ||| (b &&& bit)) ≠ 0 := by
      intro h0
      have ha := (uint8_or_eq_zero_iff _ _).mp h0 |>.1
      rw [ha] at h1; cases h1
    simp [beq_false_of_ne hne]
  · simp only [bne, h1, h2, Bool.not_false, Bool.not_true, Bool.true_or]
    have hne : ((a &&& bit) ||| (b &&& bit)) ≠ 0 := by
      intro h0
      have ha := (uint8_or_eq_zero_iff _ _).mp h0 |>.1
      rw [ha] at h1; cases h1
    simp [beq_false_of_ne hne]
  · simp only [bne, h1, h2, Bool.not_true, Bool.not_false, Bool.false_or]
    have hne : ((a &&& bit) ||| (b &&& bit)) ≠ 0 := by
      intro h0
      have hb := (uint8_or_eq_zero_iff _ _).mp h0 |>.2
      rw [hb] at h2; cases h2
    simp [beq_false_of_ne hne]
  · simp only [bne, h1, h2, Bool.not_true, Bool.false_or]
    have ha : (a &&& bit) = 0 := beq_iff_eq.mp h1
    have hb : (b &&& bit) = 0 := beq_iff_eq.mp h2
    rw [ha, hb]; rfl

private theorem checkTypeMask_or (a b : UInt8) (v : Value) :
    checkTypeMask (a ||| b) v = (checkTypeMask a v || checkTypeMask b v) := by
  cases v with
  | null => exact uint8_and_or_ne_zero a b 1
  | bool _ => exact uint8_and_or_ne_zero a b 2
  | obj _ => exact uint8_and_or_ne_zero a b 4
  | arr _ => exact uint8_and_or_ne_zero a b 8
  | str _ => exact uint8_and_or_ne_zero a b 64
  | num n =>
    simp only [checkTypeMask, uint8_and_or_ne_zero]
    cases ((a &&& 16) != 0) <;> cases ((b &&& 16) != 0) <;>
      cases ((a &&& 32) != 0) <;> cases ((b &&& 32) != 0) <;>
      cases n.isIntegerB <;> rfl

private theorem checkTypeMask_bit (t : SimpleType) (v : Value) :
    checkTypeMask (simpleTypeBit t) v = t.matchesB v := by
  cases t <;> cases v <;> simp [checkTypeMask, simpleTypeBit, SimpleType.matchesB]

private theorem checkTypeMask_foldl (ts : List SimpleType) (acc : UInt8) (v : Value) :
    checkTypeMask (ts.foldl (fun a t => a ||| simpleTypeBit t) acc) v =
      (checkTypeMask acc v || ts.any (·.matchesB v)) := by
  induction ts generalizing acc with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, checkTypeMask_or, checkTypeMask_bit, Bool.or_assoc]

theorem checkTypeMask_compileTypeMask (ts : List SimpleType) (v : Value) :
    checkTypeMask (compileTypeMask ts) v = checkTypeB ts v := by
  unfold compileTypeMask checkTypeB
  rw [checkTypeMask_foldl]
  have h0 : checkTypeMask 0 v = false := by cases v <;> rfl
  simp [h0]

theorem checkTypeMask_allTypesMask (v : Value) : checkTypeMask allTypesMask v = true := by
  cases v <;> rfl

/-! ### 3. Tag-Partitioned `O(1)` `CompiledEnum` -/

/-- Pre-compiled `enum` matcher: linear scan for `≤ 4` entries, `O(1)` tag-partitioned
`HashSet` dispatch for `> 4` entries. -/
inductive CompiledEnum where
  | small (vs : List Value)
  | indexed
      (hasNull : Bool)
      (hasTrue : Bool)
      (hasFalse : Bool)
      (strs : Std.HashSet String)
      (nums : Std.HashSet Decimal)
      (other : Std.HashSet CanonValue)

/-- Compile a `List Value` enum into `CompiledEnum`. -/
def compileEnum (vs : List Value) : CompiledEnum :=
  if vs.length ≤ 4 then
    .small vs
  else
    let rec go (hn ht hf : Bool)
        (strs : Std.HashSet String) (nums : Std.HashSet Decimal)
        (other : Std.HashSet CanonValue) : List Value → CompiledEnum
      | [] => .indexed hn ht hf strs nums other
      | v :: rest =>
        match v with
        | .null => go true ht hf strs nums other rest
        | .bool true => go hn true hf strs nums other rest
        | .bool false => go hn ht true strs nums other rest
        | .str s => go hn ht hf (strs.insert s) nums other rest
        | .num n => go hn ht hf strs (nums.insert n.normalize) other rest
        | .arr _ | .obj _ => go hn ht hf strs nums (other.insert v.canonicalize) rest
    go false false false {} {} {} vs

/-- Direct `const` check on `Lean.Json` avoiding `Value.ofJson` and `Decimal` boxing for primitives. -/
@[inline] def checkConstJson (c : @& Value) (j : @& Lean.Json) : Bool :=
  match c, j with
  | .null, .null => true
  | .bool b1, .bool b2 => b1 == b2
  | .str s1, .str s2 => s1 == s2
  | .num n1, .num n2 => Decimal.beqFastFields n2.mantissa n2.exponent n1.mantissa n1.scale
  | .arr _, .arr _ => (Value.ofJson j).eqvB c
  | .obj _, .obj _ => (Value.ofJson j).eqvB c
  | _, _ => false

theorem checkConstJson_eq (c : Value) (j : Lean.Json) :
    checkConstJson c j = checkConstB c (Value.ofJson j) := by
  cases c with
  | bool b1 =>
    cases j with
    | bool b2 => cases b1 <;> cases b2 <;> simp [checkConstJson, checkConstB, Value.ofJson_bool, Value.eqvB]
    | _ => simp [checkConstJson, checkConstB, Value.ofJson_null, Value.ofJson_num, Value.ofJson_str, Value.ofJson_arr, Value.ofJson, Value.eqvB]
  | str s1 =>
    cases j with
    | str s2 =>
      simp only [checkConstJson, checkConstB, Value.ofJson_str, Value.eqvB]
      cases h : (s1 == s2) with
      | true => simp [beq_iff_eq.mp h]
      | false =>
        cases h' : (s2 == s1) with
        | false => rfl
        | true => rw [beq_iff_eq.mp h'] at h; simp at h
    | _ => simp [checkConstJson, checkConstB, Value.ofJson_null, Value.ofJson_bool, Value.ofJson_num, Value.ofJson_arr, Value.ofJson, Value.eqvB]
  | num n1 =>
    cases j with
    | num n2 => simp [checkConstJson, checkConstB, Value.ofJson_num, Value.eqvB, Decimal.beqFast, Decimal.ofJsonNumber]
    | _ => simp [checkConstJson, checkConstB, Value.ofJson_null, Value.ofJson_bool, Value.ofJson_str, Value.ofJson_arr, Value.ofJson, Value.eqvB]
  | _ =>
    cases j <;> simp [checkConstJson, checkConstB, Value.ofJson_null, Value.ofJson_bool, Value.ofJson_num, Value.ofJson_str, Value.ofJson_arr, Value.ofJson, Value.eqvB]

private theorem hashSet_not_isEmpty_and_contains {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (s : Std.HashSet α) (x : α) :
    (!s.isEmpty && s.contains x) = s.contains x := by
  cases he : s.isEmpty with
  | false => rfl
  | true =>
    have h0 := (Std.HashSet.isEmpty_iff_forall_contains.mp he) x
    simp [h0]

/-- Check membership in a `CompiledEnum` on `Value`, skipping empty bucket sets before normalizing
or canonicalizing. -/
@[inline] def checkCompiledEnum (ce : @& CompiledEnum) (v : @& Value) : Bool :=
  match ce with
  | .small vs => checkEnumB vs v
  | .indexed hasNull hasTrue hasFalse strs nums other =>
    match v with
    | .null => hasNull
    | .bool true => hasTrue
    | .bool false => hasFalse
    | .str s => !strs.isEmpty && strs.contains s
    | .num n => !nums.isEmpty && nums.contains n.normalize
    | .arr _ | .obj _ => !other.isEmpty && other.contains v.canonicalize

/-- Check membership in a `CompiledEnum` directly on `Lean.Json`, avoiding `Value.ofJson`,
`Decimal.normalize`, and `Value.canonicalize` whenever the matching bucket is empty or `.small`
can be matched directly via `checkConstJson`. -/
@[inline] def checkCompiledEnumJson (ce : @& CompiledEnum) (j : @& Lean.Json) : Bool :=
  match ce with
  | .small vs => vs.any fun c => checkConstJson c j
  | .indexed hasNull hasTrue hasFalse strs nums other =>
    match j with
    | .null => hasNull
    | .bool true => hasTrue
    | .bool false => hasFalse
    | .str s => !strs.isEmpty && strs.contains s
    | .num n => !nums.isEmpty && nums.contains (Decimal.ofJsonNumber n).normalize
    | .arr _ | .obj _ => !other.isEmpty && other.contains (Value.ofJson j).canonicalize

theorem checkCompiledEnumJson_eq (ce : CompiledEnum) (j : Lean.Json) :
    checkCompiledEnumJson ce j = checkCompiledEnum ce (Value.ofJson j) := by
  cases ce with
  | small vs =>
    simp only [checkCompiledEnumJson, checkCompiledEnum, checkEnumB, checkConstJson_eq, checkConstB]
  | indexed hn ht hf strs nums other =>
    cases j with
    | null => simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson_null]
    | bool b => cases b <;> simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson_bool]
    | str s => simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson_str]
    | num n => simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson_num]
    | arr xs => simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson_arr]
    | obj kvs => simp [checkCompiledEnumJson, checkCompiledEnum, Value.ofJson]

private theorem decimal_beq_normalize_eq (a b : Decimal) :
    (a.normalize == b.normalize) = b.beqFast a := by
  cases h1 : (a.normalize == b.normalize) with
  | true =>
    symm
    have heqv := (Decimal.eqv_iff_normalize_eq a b).mpr (beq_iff_eq.mp h1)
    exact (Decimal.beqFast_iff_eqv b a).mpr (Decimal.eqv_symm heqv)
  | false =>
    cases h2 : b.beqFast a with
    | false => rfl
    | true =>
      have heqv := Decimal.eqv_symm ((Decimal.beqFast_iff_eqv b a).mp h2)
      have hne : (a.normalize == b.normalize) = true :=
        beq_iff_eq.mpr ((Decimal.eqv_iff_normalize_eq a b).mp heqv)
      rw [hne] at h1; cases h1

private theorem canon_beq_eq_eqvB (a b : Value) :
    (a.canonicalize == b.canonicalize) = b.eqvB a := by
  cases h1 : (a.canonicalize == b.canonicalize) with
  | true =>
    symm
    have heqv := (Value.canonicalize_eq_iff_eqv a b).mp (beq_iff_eq.mp h1)
    exact (Value.eqvB_iff_eqv b a).mpr (Value.eqv_symm heqv)
  | false =>
    cases h2 : b.eqvB a with
    | false => rfl
    | true =>
      have heqv := Value.eqv_symm ((Value.eqvB_iff_eqv b a).mp h2)
      have hne : (a.canonicalize == b.canonicalize) = true :=
        beq_iff_eq.mpr ((Value.canonicalize_eq_iff_eqv a b).mpr heqv)
      rw [hne] at h1; cases h1

private theorem compileEnum_go_eq (vs : List Value)
    (hn ht hf : Bool) (strs : Std.HashSet String)
    (nums : Std.HashSet Decimal) (other : Std.HashSet CanonValue) (v : Value) :
    checkCompiledEnum (compileEnum.go hn ht hf strs nums other vs) v =
      (checkCompiledEnum (.indexed hn ht hf strs nums other) v || checkEnumB vs v) := by
  induction vs generalizing hn ht hf strs nums other with
  | nil => simp [compileEnum.go, checkEnumB]
  | cons x rest ih =>
    simp only [compileEnum.go, checkEnumB, List.any_cons]
    cases x with
    | null =>
      rw [ih]
      cases v with
      | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
    | bool b =>
      cases b with
      | true =>
        rw [ih]
        cases v with
        | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
        | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | false =>
        rw [ih]
        cases v with
        | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
        | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
    | str s =>
      rw [ih]
      cases v with
      | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | str sv =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, Value.eqvB]
        have hsym : (s == sv) = (sv == s) := by
          cases h : (s == sv) with
          | true => simp [beq_iff_eq.mp h]
          | false =>
            cases h' : (sv == s) with
            | false => rfl
            | true => rw [beq_iff_eq.mp h'] at h; simp at h
        rw [hsym]; ac_rfl
      | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
    | num n =>
      rw [ih]
      cases v with
      | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | num nv =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, Value.eqvB, decimal_beq_normalize_eq]
        ac_rfl
      | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
    | arr xs =>
      rw [ih]
      cases v with
      | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | arr ys =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, canon_beq_eq_eqvB]
        ac_rfl
      | obj fs =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, canon_beq_eq_eqvB]
        ac_rfl
      | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]
    | obj fs =>
      rw [ih]
      cases v with
      | bool vb => cases vb <;> simp [checkCompiledEnum, checkEnumB, Value.eqvB]
      | arr ys =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, canon_beq_eq_eqvB]
        ac_rfl
      | obj gs =>
        simp only [checkCompiledEnum, checkEnumB]
        simp only [hashSet_not_isEmpty_and_contains]
        simp only [Std.HashSet.contains_insert, canon_beq_eq_eqvB]
        ac_rfl
      | _ => simp [checkCompiledEnum, checkEnumB, Value.eqvB]

theorem checkCompiledEnum_compileEnum (vs : List Value) (v : Value) :
    checkCompiledEnum (compileEnum vs) v = checkEnumB vs v := by
  unfold compileEnum
  split
  · rfl
  · rw [compileEnum_go_eq]
    have h0 : checkCompiledEnum (.indexed false false false {} {} {}) v = false := by
      cases v with
      | null => rfl
      | bool b => cases b <;> rfl
      | str _ | num _ | arr _ | obj _ => simp [checkCompiledEnum]
    simp [h0]

/-! ### 4. `O(1)` UTF-8 Byte-Size String Length Bounds -/

private theorem string_ofList_append_singleton (cs : List Char) (c : Char) :
    String.ofList (cs ++ [c]) = (String.ofList cs).push c := by
  apply String.toList_inj.mp
  simp [String.toList_push]

private theorem string_utf8ByteSize_bounds_rev (cs : List Char) :
    (String.ofList cs.reverse).length ≤ (String.ofList cs.reverse).utf8ByteSize ∧
    (String.ofList cs.reverse).utf8ByteSize ≤ 4 * (String.ofList cs.reverse).length := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [List.reverse_cons, string_ofList_append_singleton, String.length_push, String.utf8ByteSize_push]
    have hpos := Char.utf8Size_pos c
    have hle4 := Char.utf8Size_le_four c
    omega

theorem string_length_le_utf8ByteSize (s : String) : s.length ≤ s.utf8ByteSize := by
  have h := (string_utf8ByteSize_bounds_rev s.toList.reverse).1
  rwa [List.reverse_reverse, String.ofList_toList] at h

theorem string_utf8ByteSize_le_four_mul_length (s : String) : s.utf8ByteSize ≤ 4 * s.length := by
  have h := (string_utf8ByteSize_bounds_rev s.toList.reverse).2
  rwa [List.reverse_reverse, String.ofList_toList] at h

/-- Combined `minLength`/`maxLength` check with `O(1)` UTF-8 byte-size short-circuits (both
lower and upper bounds, including `minLength = 1` non-empty strings in O(1)) and at most one
`String.length` traversal. -/
@[inline] def checkStrLenBounds (minL? maxL? : Option Nat) (s : @& String) : Bool :=
  match minL?, maxL? with
  | none, none => true
  | some minL, none =>
    if minL == 0 then true
    else if s.utf8ByteSize < minL then false
    else if s.utf8ByteSize > 4 * (minL - 1) then true
    else decide (s.length ≥ minL)
  | none, some maxL =>
    if s.utf8ByteSize ≤ maxL then true
    else if s.utf8ByteSize > 4 * maxL then false
    else decide (s.length ≤ maxL)
  | some minL, some maxL =>
    if s.utf8ByteSize < minL then false
    else if s.utf8ByteSize > 4 * maxL then false
    else if (minL == 0 || s.utf8ByteSize > 4 * (minL - 1)) && s.utf8ByteSize ≤ maxL then true
    else
      let len := s.length
      decide (len ≥ minL) && decide (len ≤ maxL)

theorem checkStrLenBounds_eq (minL? maxL? : Option Nat) (s : String) :
    checkStrLenBounds minL? maxL? s =
      (optBool maxL? (fun k => decide (s.length ≤ k)) &&
       optBool minL? (fun k => decide (s.length ≥ k))) := by
  have hlo := string_length_le_utf8ByteSize s
  have hhi := string_utf8ByteSize_le_four_mul_length s
  cases minL? with
  | none =>
    cases maxL? with
    | none => rfl
    | some maxL =>
      simp only [checkStrLenBounds, optBool, Bool.and_true]
      split
      · symm; simp only [decide_eq_true_eq]; omega
      · split
        · symm; simp only [decide_eq_false_iff_not]; omega
        · rfl
  | some minL =>
    cases maxL? with
    | none =>
      simp only [checkStrLenBounds, optBool, Bool.true_and]
      split
      · rename_i h0
        have hm0 : minL = 0 := beq_iff_eq.mp h0
        symm; simp only [decide_eq_true_eq]; omega
      · rename_i hne0
        have hmpos : minL ≠ 0 := fun h => hne0 (beq_iff_eq.mpr h)
        split
        · symm; simp only [decide_eq_false_iff_not]; omega
        · split
          · symm; simp only [decide_eq_true_eq]; omega
          · rfl
    | some maxL =>
      simp only [checkStrLenBounds, optBool]
      split
      · symm
        have hfalse : decide (s.length ≥ minL) = false := by
          simp only [decide_eq_false_iff_not]; omega
        rw [hfalse, Bool.and_false]
      · split
        · symm
          have hfalse : decide (s.length ≤ maxL) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hfalse, Bool.false_and]
        · split
          · rename_i hok
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
            symm
            rw [Bool.and_eq_true]
            simp only [decide_eq_true_eq]
            rcases hok.1 with rfl | hgt
            · exact ⟨by omega, by omega⟩
            · exact ⟨by omega, by omega⟩
          · exact Bool.and_comm _ _

/-! ### 5. Compiled Schema IR (`CompiledObj` + Compact Leaf `CompiledSchema`) -/

structure CompiledObj (S : Type) where
  checkValidation : Bool
  checkApplicator : Bool
  -- Universal validation
  hasTypeCheck : Bool
  typeMask : UInt8
  enum? : Option CompiledEnum
  const? : Option Value
  -- Numeric validation
  multipleOf? : Option Decimal
  maximum? : Option Decimal
  exclusiveMaximum? : Option Decimal
  minimum? : Option Decimal
  exclusiveMinimum? : Option Decimal
  -- String validation (pre-compiled regex + O(1) UTF-8 byte-size length bounds!)
  minLength? : Option Nat
  maxLength? : Option Nat
  pattern? : Option (Option Regex.Compiled)
  -- Array validation
  maxItems? : Option Nat
  minItems? : Option Nat
  uniqueItems : Bool
  -- Object validation
  maxProperties? : Option Nat
  minProperties? : Option Nat
  required? : Option (List String)
  dependentRequired? : Option (List (String × List String))
  -- Logical applicators
  allOf? : Option (List S)
  anyOf? : Option (List S)
  oneOf? : Option (List S)
  not? : Option S
  ifThenElse? : Option (S × Option S × Option S)
  -- Array applicators
  prefixItems? : Option (List S)
  items? : Option (Nat × S)
  contains? : Option (S × Nat × Option Nat)
  -- Object applicators (single-pass fused patProps + addProps + propNames!)
  dependentSchemas? : Option (List (String × S))
  properties? : Option (List (String × S))
  patternProperties : List (Option Regex.Compiled × S)
  additionalProperties? : Option (Std.HashSet String × S)
  propertyNames? : Option S
  -- Pre-computed dispatch flags
  needsFieldLookup : Bool
  hasObjFieldScan : Bool

/-- Compact pre-compiled schema IR with specialized leaf variants avoiding `CompiledObj`
allocation and reference-counting overhead on common leaf schemas. -/
inductive CompiledSchema where
  | bool (b : Bool)
  | typeOnly (mask : UInt8)
  | numCheck
      (hasType : Bool) (typeMask : UInt8)
      (multipleOf? : Option Decimal)
      (maximum? : Option Decimal) (exclusiveMaximum? : Option Decimal)
      (minimum? : Option Decimal) (exclusiveMinimum? : Option Decimal)
  | strCheck
      (hasType : Bool) (typeMask : UInt8)
      (minLength? : Option Nat) (maxLength? : Option Nat)
      (pattern? : Option (Option Regex.Compiled))
  | obj (o : CompiledObj CompiledSchema)

/-! ### 6. Direct-Style `@&`-Borrowed Fast Compiled Evaluator (Zero Closure Chains) -/

@[inline] def checkNumBounds
    (mult? max? emax? min? emin? : Option Decimal) (n : @& Decimal) : Bool :=
  optBool mult? (fun d => n.isMultipleOfB d) &&
  optBool max? (fun hi => n.bleFast hi) &&
  optBool emax? (fun ehi => n.bltFast ehi) &&
  optBool min? (fun lo => lo.bleFast n) &&
  optBool emin? (fun elo => elo.bltFast n)

/-- Zero-allocation numeric bounds check directly on a borrowed `Lean.JsonNumber` (no `Decimal`
wrapper allocation). -/
@[inline] def checkNumBoundsJson
    (mult? max? emax? min? emin? : Option Decimal) (n : @& Lean.JsonNumber) : Bool :=
  optBool mult? (fun d => Decimal.isMultipleOfFields n.mantissa n.exponent d.mantissa d.scale) &&
  optBool max? (fun hi => Decimal.bleFastFields n.mantissa n.exponent hi.mantissa hi.scale) &&
  optBool emax? (fun ehi => Decimal.bltFastFields n.mantissa n.exponent ehi.mantissa ehi.scale) &&
  optBool min? (fun lo => Decimal.bleFastFields lo.mantissa lo.scale n.mantissa n.exponent) &&
  optBool emin? (fun elo => Decimal.bltFastFields elo.mantissa elo.scale n.mantissa n.exponent)

theorem checkNumBoundsJson_eq
    (mult? max? emax? min? emin? : Option Decimal) (n : Lean.JsonNumber) :
    checkNumBoundsJson mult? max? emax? min? emin? n =
      checkNumBounds mult? max? emax? min? emin? (Decimal.ofJsonNumber n) := rfl

@[inline] def checkStrChecks
    (minL? maxL? : Option Nat) (pat? : Option (Option Regex.Compiled)) (s : @& String) : Bool :=
  checkStrLenBounds minL? maxL? s &&
  optBool pat? (fun r? => matchCompiledRegex r? s)

def checkReqList (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value)) : List String → Bool
  | [] => true
  | k :: rest => hasFieldAdaptive fs m? k && checkReqList fs m? rest

theorem checkReqList_eq (fs : List (String × Value))
    (m? : Option (Std.HashMap String Value)) (req : List String) :
    checkReqList fs m? req = req.all fun k => (lookupFieldAdaptive fs m? k).isSome := by
  induction req with
  | nil => rfl
  | cons k rest ih => simp [checkReqList, hasFieldAdaptive_eq_lookup, ih]

def checkDepReqList (fs : @& List (String × Value))
    (m? : @& Option (Std.HashMap String Value)) : List (String × List String) → Bool
  | [] => true
  | (k, reqs) :: rest =>
    (if hasFieldAdaptive fs m? k then checkReqList fs m? reqs else true) &&
    checkDepReqList fs m? rest

theorem checkDepReqList_eq (fs : List (String × Value))
    (m? : Option (Std.HashMap String Value)) (deps : List (String × List String)) :
    checkDepReqList fs m? deps =
      deps.all fun (k, reqs) =>
        if (lookupFieldAdaptive fs m? k).isSome then
          reqs.all fun r => (lookupFieldAdaptive fs m? r).isSome
        else true := by
  induction deps with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, reqs⟩
    simp [checkDepReqList, hasFieldAdaptive_eq_lookup, checkReqList_eq, ih]

mutual
/-- Fast direct-style compiled evaluator for `CompiledSchema` over `Value`.
Uses `@&`-borrowed parameters and direct `mutual` recursion (zero closure allocations). -/
def evalCompiled (cs : @& CompiledSchema) (v : @& Value) : Bool :=
  match cs with
  | .bool b => b
  | .typeOnly mask => checkTypeMask mask v
  | .numCheck hasType mask mult? max? emax? min? emin? =>
    if hasType && !checkTypeMask mask v then false
    else match v with
      | .num n => checkNumBounds mult? max? emax? min? emin? n
      | _ => true
  | .strCheck hasType mask minL? maxL? pat? =>
    if hasType && !checkTypeMask mask v then false
    else match v with
      | .str s => checkStrChecks minL? maxL? pat? s
      | _ => true
  | .obj ⟨checkValidation, checkApplicator, hasTypeCheck, typeMask, enum?, const?,
      multipleOf?, maximum?, exclusiveMaximum?, minimum?, exclusiveMinimum?,
      minLength?, maxLength?, pattern?, maxItems?, minItems?, uniqueItems,
      maxProperties?, minProperties?, required?, dependentRequired?,
      allOf?, anyOf?, oneOf?, not?, ifThenElse?,
      prefixItems?, items?, contains?,
      dependentSchemas?, properties?, patternProperties, additionalProperties?, propertyNames?,
      needsFieldLookup, hasObjFieldScan⟩ =>
    -- 1. Universal validation checks
    let okUniv :=
      if !checkValidation then true
      else
        (if hasTypeCheck then checkTypeMask typeMask v else true) &&
        optBool enum? (fun ce => checkCompiledEnum ce v) &&
        optBool const? (fun c => checkConstB c v)
    if !okUniv then false else
    -- 2. Object size checks BEFORE building fieldMap?
    match v with
    | .obj fs =>
      if checkValidation then
        if !(optBool maxProperties? (fun k => decide (fs.length ≤ k)) &&
             optBool minProperties? (fun k => decide (fs.length ≥ k))) then
          false
        else
          let fieldMap? : Option (Std.HashMap String Value) :=
            if needsFieldLookup && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none
          let okObjVal :=
            optBool required? (fun req => checkReqList fs fieldMap? req) &&
            optBool dependentRequired? (fun deps => checkDepReqList fs fieldMap? deps)
          if !okObjVal then false
          else if !checkApplicator then true
          else
            evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v &&
            (match dependentSchemas? with
              | none => true
              | some deps => evalDepSchemas deps v fs fieldMap?) &&
            (match properties? with
              | none => true
              | some props => evalProps props fs fieldMap?) &&
            (if hasObjFieldScan then
              evalObjFields patternProperties additionalProperties? propertyNames? fs
            else true)
      else if !checkApplicator then true
      else
        let fieldMap? : Option (Std.HashMap String Value) :=
          if needsFieldLookup && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none
        evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v &&
        (match dependentSchemas? with
          | none => true
          | some deps => evalDepSchemas deps v fs fieldMap?) &&
        (match properties? with
          | none => true
          | some props => evalProps props fs fieldMap?) &&
        (if hasObjFieldScan then
          evalObjFields patternProperties additionalProperties? propertyNames? fs
        else true)
    | .arr xs =>
      let okArrVal :=
        if !checkValidation then true
        else
          optBool maxItems? (fun k => decide (xs.length ≤ k)) &&
          optBool minItems? (fun k => decide (xs.length ≥ k)) &&
          (if uniqueItems then Value.allUniqueFast xs else true)
      if !okArrVal then false
      else if !checkApplicator then true
      else
        evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v &&
        (match prefixItems? with
          | none => true
          | some ps => evalPrefixItems ps xs) &&
        (match items? with
          | none => true
          | some (startIdx, itS) => evalAllItems itS (xs.drop startIdx)) &&
        (match contains? with
          | none => true
          | some (cS, minC, maxC?) => evalContains cS minC maxC? 0 xs)
    | .num n =>
      let okNumVal :=
        if !checkValidation then true
        else checkNumBounds multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum? n
      if !okNumVal then false
      else if !checkApplicator then true
      else evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v
    | .str s =>
      let okStrVal :=
        if !checkValidation then true
        else checkStrChecks minLength? maxLength? pattern? s
      if !okStrVal then false
      else if !checkApplicator then true
      else evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v
    | .null =>
      if !checkApplicator then true
      else evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v
    | .bool _ =>
      if !checkApplicator then true
      else evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v
termination_by (sizeOf cs, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)

def evalLogicalObj (allOf? anyOf? oneOf? : @& Option (List CompiledSchema))
    (not? : @& Option CompiledSchema)
    (ifThenElse? : @& Option (CompiledSchema × Option CompiledSchema × Option CompiledSchema))
    (v : @& Value) : Bool :=
  (match allOf? with
    | none => true
    | some subs => evalAllOf subs v) &&
  (match anyOf? with
    | none => true
    | some subs => evalAnyOf subs v) &&
  (match oneOf? with
    | none => true
    | some subs => evalOneOf subs v false) &&
  (match not? with
    | none => true
    | some sub => !(evalCompiled sub v)) &&
  (match ifThenElse? with
    | none => true
    | some (ifS, then?, else?) =>
      bif evalCompiled ifS v then
        match then? with | none => true | some t => evalCompiled t v
      else
        match else? with | none => true | some e => evalCompiled e v)
termination_by (sizeOf allOf? + sizeOf anyOf? + sizeOf oneOf? + sizeOf not? + sizeOf ifThenElse?, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)

def evalAllOf (ss : @& List CompiledSchema) (v : @& Value) : Bool :=
  match ss with
  | [] => true
  | s :: rest => evalCompiled s v && evalAllOf rest v
termination_by (sizeOf ss, 0)

def evalAnyOf (ss : @& List CompiledSchema) (v : @& Value) : Bool :=
  match ss with
  | [] => false
  | s :: rest => evalCompiled s v || evalAnyOf rest v
termination_by (sizeOf ss, 0)

def evalOneOf (ss : @& List CompiledSchema) (v : @& Value) (seen : Bool) : Bool :=
  match ss with
  | [] => seen
  | s :: rest =>
    bif evalCompiled s v then
      bif seen then false else evalOneOf rest v true
    else evalOneOf rest v seen
termination_by (sizeOf ss, 0)

def evalPrefixItems (ps : @& List CompiledSchema) (xs : @& List Value) : Bool :=
  match ps, xs with
  | [], _ => true
  | _, [] => true
  | s :: ss, x :: rest => evalCompiled s x && evalPrefixItems ss rest
termination_by (sizeOf ps, 0)

def evalAllItems (sub : @& CompiledSchema) (xs : @& List Value) : Bool :=
  match xs with
  | [] => true
  | x :: rest => evalCompiled sub x && evalAllItems sub rest
termination_by (sizeOf sub + 1, xs.length)

def evalContains (sub : @& CompiledSchema) (minC : Nat) (maxC? : Option Nat)
    (cnt : Nat) (xs : @& List Value) : Bool :=
  match xs with
  | [] =>
    decide (cnt ≥ minC) &&
      match maxC? with | none => true | some maxC => decide (cnt ≤ maxC)
  | x :: rest =>
    let cnt' := bif evalCompiled sub x then cnt + 1 else cnt
    match maxC? with
    | none =>
      bif decide (cnt' ≥ minC) then true
      else evalContains sub minC none cnt' rest
    | some maxC =>
      bif decide (cnt' > maxC) then false
      else evalContains sub minC (some maxC) cnt' rest
termination_by (sizeOf sub + 1, xs.length)

def evalDepSchemas (deps : @& List (String × CompiledSchema)) (v : @& Value)
    (fs : @& List (String × Value)) (m? : @& Option (Std.HashMap String Value)) : Bool :=
  match deps with
  | [] => true
  | (k, sub) :: rest =>
    (bif hasFieldAdaptive fs m? k then evalCompiled sub v else true) &&
    evalDepSchemas rest v fs m?
termination_by (sizeOf deps, 0)

def evalProps (props : @& List (String × CompiledSchema))
    (fs : @& List (String × Value)) (m? : @& Option (Std.HashMap String Value)) : Bool :=
  match props with
  | [] => true
  | (k, sub) :: rest =>
    (match lookupFieldAdaptive fs m? k with | none => true | some val => evalCompiled sub val) &&
    evalProps rest fs m?
termination_by (sizeOf props, 0)

/-- Evaluates all `patternProperties` on a single field `(k, val)`:
returns unboxed `.failed` if a matching pattern subschema fails, `.matched` if at least one
pattern matched and all passed, or `.noMatch` otherwise. -/
def evalPatPropsForField (pps : @& List (Option Regex.Compiled × CompiledSchema))
    (k : @& String) (val : @& Value) (matched : Bool) : PatPropRes :=
  match pps with
  | [] => if matched then .matched else .noMatch
  | (r?, sub) :: rest =>
    bif matchCompiledRegex r? k then
      bif evalCompiled sub val then evalPatPropsForField rest k val true
      else .failed
    else evalPatPropsForField rest k val matched
termination_by (sizeOf pps, 0)

/-- Single-pass fused loop for `patternProperties` + `additionalProperties` + `propertyNames`.
Each pattern regex is executed at most ONCE per key, with zero heap allocation per field. -/
def evalObjFields (pps : @& List (Option Regex.Compiled × CompiledSchema))
    (add? : @& Option (Std.HashSet String × CompiledSchema))
    (pn? : @& Option CompiledSchema)
    (fs : @& List (String × Value)) : Bool :=
  match fs with
  | [] => true
  | (k, val) :: rest =>
    (match pn? with
      | none => true
      | some pnS => evalCompiled pnS (.str k)) &&
    (let ppRes := if pps.isEmpty then PatPropRes.noMatch else evalPatPropsForField pps k val false
     match ppRes with
      | .failed => false
      | .noMatch =>
        (match add? with
          | none => true
          | some (propSet, addS) =>
            bif propSet.contains k then true
            else evalCompiled addS val) &&
        evalObjFields pps add? pn? rest
      | .matched =>
        evalObjFields pps add? pn? rest)
termination_by (sizeOf pps + sizeOf add? + sizeOf pn? + 1, fs.length)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; simp_wf; first | done | omega)
    | (apply Prod.Lex.right; simp_wf; first | done | omega)
end

/-! ### 7. Spec Lemmas for `evalCompiled` Mutual Helpers -/

private theorem evalAllOf_eq (ss : List CompiledSchema) (v : Value) :
    evalAllOf ss v = ss.all (evalCompiled · v) := by
  induction ss with
  | nil => simp [evalAllOf]
  | cons s rest ih => simp [evalAllOf, ih]

private theorem evalAnyOf_eq (ss : List CompiledSchema) (v : Value) :
    evalAnyOf ss v = ss.any (evalCompiled · v) := by
  induction ss with
  | nil => simp [evalAnyOf]
  | cons s rest ih => simp [evalAnyOf, ih]

private theorem evalOneOf_eq (ss : List CompiledSchema) (v : Value) (seen : Bool) :
    evalOneOf ss v seen = ((if seen then 1 else 0) + ss.countP (evalCompiled · v) == 1) := by
  induction ss generalizing seen with
  | nil => cases seen <;> simp [evalOneOf]
  | cons s rest ih =>
    simp only [evalOneOf, List.countP_cons]
    cases hs : evalCompiled s v with
    | false =>
      simp only [cond, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih seen
    | true =>
      simp only [cond, ↓reduceIte]
      cases seen with
      | true =>
        simp only [↓reduceIte]
        symm
        have hne : 1 + (rest.countP (evalCompiled · v) + 1) ≠ 1 := by omega
        exact beq_false_of_ne hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [ih true]
        simp only [↓reduceIte]
        congr 1; omega

def prefixItemsCompiled (evalSub : CompiledSchema → Value → Bool) :
    List CompiledSchema → List Value → Bool
  | [], _ => true
  | _, [] => true
  | s :: ss, x :: xs => evalSub s x && prefixItemsCompiled evalSub ss xs

private theorem evalPrefixItems_eq (ps : List CompiledSchema) (xs : List Value) :
    evalPrefixItems ps xs = prefixItemsCompiled evalCompiled ps xs := by
  induction ps generalizing xs with
  | nil => simp [evalPrefixItems, prefixItemsCompiled]
  | cons p rest ih =>
    cases xs with
    | nil => simp [evalPrefixItems, prefixItemsCompiled]
    | cons x rxs => simp [evalPrefixItems, prefixItemsCompiled, ih]

private theorem evalAllItems_eq (sub : CompiledSchema) (xs : List Value) :
    evalAllItems sub xs = xs.all (evalCompiled sub) := by
  induction xs with
  | nil => simp [evalAllItems]
  | cons x rest ih => simp [evalAllItems, ih]

private theorem evalContains_eq (sub : CompiledSchema) (minC : Nat) (maxC? : Option Nat)
    (cnt : Nat) (xs : List Value) :
    evalContains sub minC maxC? cnt xs =
      (decide (cnt + xs.countP (evalCompiled sub) ≥ minC) &&
        match maxC? with | none => true | some maxC => decide (cnt + xs.countP (evalCompiled sub) ≤ maxC)) := by
  induction xs generalizing cnt with
  | nil =>
    rw [evalContains.eq_def]
    cases maxC? <;> simp <;> rfl
  | cons x rest ih =>
    rw [evalContains.eq_def]
    dsimp only
    simp only [List.countP_cons]
    cases maxC? with
    | none =>
      cases hx : evalCompiled sub x with
      | false =>
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Nat.add_zero]
        by_cases hge : cnt ≥ minC
        · simp only [decide_eq_true hge, Bool.cond_true]
          have hge2 : cnt + rest.countP (evalCompiled sub) ≥ minC := by omega
          simp [hge2]
        · simp only [decide_eq_false hge, Bool.cond_false]
          simpa using ih cnt
      | true =>
        simp only [Bool.cond_true, ↓reduceIte, Bool.and_true]
        by_cases hge : cnt + 1 ≥ minC
        · simp only [decide_eq_true hge, Bool.cond_true]
          have hge2 : cnt + (rest.countP (evalCompiled sub) + 1) ≥ minC := by omega
          simp [hge2]
        · simp only [decide_eq_false hge, Bool.cond_false]
          rw [ih (cnt + 1)]
          simp only [Bool.and_true]
          have h1 : cnt + 1 + rest.countP (evalCompiled sub) = cnt + (rest.countP (evalCompiled sub) + 1) := by omega
          rw [h1]
    | some maxC =>
      cases hx : evalCompiled sub x with
      | false =>
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hgt : cnt > maxC
        · simp only [decide_eq_true hgt, Bool.cond_true]
          have hnot : ¬(cnt + rest.countP (evalCompiled sub) ≤ maxC) := by omega
          simp [hnot]
        · simp only [decide_eq_false hgt, Bool.cond_false]
          exact ih cnt
      | true =>
        simp only [Bool.cond_true, ↓reduceIte]
        by_cases hgt : cnt + 1 > maxC
        · simp only [decide_eq_true hgt, Bool.cond_true]
          have hnot : ¬(cnt + (rest.countP (evalCompiled sub) + 1) ≤ maxC) := by omega
          simp [hnot]
        · simp only [decide_eq_false hgt, Bool.cond_false]
          rw [ih (cnt + 1)]
          have h1 : cnt + 1 + rest.countP (evalCompiled sub) = cnt + (rest.countP (evalCompiled sub) + 1) := by omega
          rw [h1]

private theorem evalDepSchemas_eq (deps : List (String × CompiledSchema))
    (fs : List (String × Value)) (m? : Option (Std.HashMap String Value)) :
    evalDepSchemas deps (.obj fs) fs m? =
      deps.all fun (k, sub) =>
        if (lookupFieldAdaptive fs m? k).isSome then evalCompiled sub (.obj fs) else true := by
  induction deps with
  | nil => simp [evalDepSchemas]
  | cons p rest ih => rcases p with ⟨k, sub⟩; simp [evalDepSchemas, hasFieldAdaptive_eq_lookup, ih]

private theorem evalProps_eq (props : List (String × CompiledSchema))
    (fs : List (String × Value)) (m? : Option (Std.HashMap String Value)) :
    evalProps props fs m? =
      props.all fun (k, sub) =>
        match lookupFieldAdaptive fs m? k with | none => true | some val => evalCompiled sub val := by
  induction props with
  | nil => simp [evalProps]
  | cons p rest ih => rcases p with ⟨k, sub⟩; simp [evalProps, ih]

private theorem evalPatPropsForField_spec
    (pps : List (Option Regex.Compiled × CompiledSchema)) (k : String) (val : Value) (matched : Bool) :
    evalPatPropsForField pps k val matched =
      if pps.all (fun p => if matchCompiledRegex p.1 k then evalCompiled p.2 val else true) then
        if matched || pps.any (fun p => matchCompiledRegex p.1 k) then .matched else .noMatch
      else .failed := by
  induction pps generalizing matched with
  | nil =>
    rw [evalPatPropsForField.eq_def]
    cases matched <;> simp
  | cons p rest ih =>
    rcases p with ⟨r?, sub⟩
    rw [evalPatPropsForField.eq_def]
    dsimp only
    simp only [List.all_cons, List.any_cons]
    by_cases hm : matchCompiledRegex r? k = true
    · simp only [hm, Bool.cond_true, ↓reduceIte, Bool.true_or, Bool.or_true]
      by_cases hev : evalCompiled sub val = true
      · simp only [hev, Bool.cond_true, Bool.true_and]
        rw [ih true]
        simp
      · have hevf : evalCompiled sub val = false := Bool.eq_false_iff.mpr hev
        simp [hevf]
    · have hmf : matchCompiledRegex r? k = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or]
      exact ih matched

private theorem evalPatPropsForField_empty_skip
    (pps : List (Option Regex.Compiled × CompiledSchema)) (k : String) (val : Value) :
    (if pps.isEmpty then PatPropRes.noMatch else evalPatPropsForField pps k val false) =
      evalPatPropsForField pps k val false := by
  cases pps with
  | nil => rw [evalPatPropsForField.eq_def]; rfl
  | cons _ _ => rfl

private theorem list_all_and {α : Type} (xs : List α) (p q : α → Bool) :
    xs.all (fun x => p x && q x) = (xs.all p && xs.all q) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.all_cons, ih]
    ac_rfl

private theorem list_all_swap {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    xs.all (fun x => ys.all (fun y => p x y)) = ys.all (fun y => xs.all (fun x => p x y)) := by
  induction xs with
  | nil => induction ys <;> simp
  | cons x rest ih =>
    simp only [List.all_cons, ih, list_all_and]

private theorem evalObjFields_eq
    (pps : List (Option Regex.Compiled × CompiledSchema))
    (add? : Option (Std.HashSet String × CompiledSchema))
    (pn? : Option CompiledSchema)
    (fs : List (String × Value)) :
    evalObjFields pps add? pn? fs =
      ((pps.all fun p => fs.all fun kv => if matchCompiledRegex p.1 kv.1 then evalCompiled p.2 kv.2 else true) &&
       (match add? with
        | none => true
        | some (propSet, addS) =>
          fs.all fun kv =>
            if propSet.contains kv.1 || pps.any (fun p => matchCompiledRegex p.1 kv.1) then true
            else evalCompiled addS kv.2) &&
       (match pn? with
        | none => true
        | some pnS => fs.all fun kv => evalCompiled pnS (.str kv.1))) := by
  have hsingle : evalObjFields pps add? pn? fs =
      fs.all (fun kv =>
        (pps.all fun p => if matchCompiledRegex p.1 kv.1 then evalCompiled p.2 kv.2 else true) &&
        (match add? with
         | none => true
         | some (propSet, addS) =>
           if propSet.contains kv.1 || pps.any (fun p => matchCompiledRegex p.1 kv.1) then true
           else evalCompiled addS kv.2) &&
        (match pn? with
         | none => true
         | some pnS => evalCompiled pnS (.str kv.1))) := by
    induction fs with
    | nil => rw [evalObjFields.eq_def]; rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, val⟩
      rw [evalObjFields.eq_def]
      dsimp only
      rw [evalPatPropsForField_empty_skip]
      simp only [List.all_cons, ih, evalPatPropsForField_spec, Bool.false_or]
      cases (match pn? with | none => true | some pnS => evalCompiled pnS (.str k)) <;>
        cases (pps.all fun p => if matchCompiledRegex p.1 k then evalCompiled p.2 val else true) <;>
        cases (pps.any fun p => matchCompiledRegex p.1 k) <;>
        cases add? with
        | none => simp; try ac_rfl
        | some p =>
          rcases p with ⟨propSet, addS⟩
          cases propSet.contains k <;> (simp; try ac_rfl)
  rw [hsingle, list_all_and, list_all_and, list_all_swap]
  have htrue : fs.all (fun _ => true) = true := by induction fs <;> simp [*]
  cases add? <;> cases pn? <;> simp [htrue]

private theorem evalLogicalObj_eq (allOf? anyOf? oneOf? : Option (List CompiledSchema))
    (not? : Option CompiledSchema)
    (ifThenElse? : Option (CompiledSchema × Option CompiledSchema × Option CompiledSchema)) (v : Value) :
    evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? v =
      ((optBool allOf? fun subs => subs.all (evalCompiled · v)) &&
       (optBool anyOf? fun subs => subs.any (evalCompiled · v)) &&
       (optBool oneOf? fun subs => subs.countP (evalCompiled · v) == 1) &&
       (optBool not? fun sub => !(evalCompiled sub v)) &&
       (optBool ifThenElse? fun p =>
         if evalCompiled p.1 v then optBool p.2.1 (evalCompiled · v)
         else optBool p.2.2 (evalCompiled · v))) := by
  rw [evalLogicalObj.eq_def]
  simp only [evalAllOf_eq, evalAnyOf_eq, evalOneOf_eq]
  cases allOf? <;> cases anyOf? <;> cases oneOf? <;> cases not? <;> cases ifThenElse? <;>
    simp [optBool, Bool.and_assoc]
  all_goals
    rename_i p
    rcases p with ⟨ifS, t?, e?⟩
    cases evalCompiled ifS v <;> simp
    all_goals (first | cases t? <;> rfl | cases e? <;> rfl)

/-! ### 8. Direct `Lean.Json` Evaluator (`evalCompiledJson`) & Well-Formedness (`JsonWF`) -/

private theorem sizeOf_snd_lt_of_mem_toListModel {α β : Type} [SizeOf α] [SizeOf β]
    {t : Std.DTreeMap.Internal.Impl α (fun _ => β)} {e : (_ : α) × β}
    (h : e ∈ t.toListModel) : sizeOf e.2 < sizeOf t := by
  induction t with
  | leaf => simp [Std.DTreeMap.Internal.Impl.toListModel] at h
  | inner sz k' v' l r ihl ihr =>
    rw [Std.DTreeMap.Internal.Impl.toListModel_inner] at h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with hl | rfl | hr
    · have := ihl hl; simp_wf; omega
    · simp_wf; omega
    · have := ihr hr; simp_wf; omega

/-- Structural well-formedness predicate on `Lean.Json`: every nested object's `Std.TreeMap.Raw`
is balanced and ordered (`Std.TreeMap.Raw.WF`). Holds automatically for every `Lean.Json`
constructed via `Lean.Json.parse`, `Lean.Json.mkObj`, `Value.toJson`, `Lean.ToJson`, or `json%`. -/
def JsonWF : Lean.Json → Prop
  | .null => True
  | .bool _ => True
  | .num _ => True
  | .str _ => True
  | .arr xs => ∀ x ∈ xs.toList, JsonWF x
  | .obj kvs => kvs.WF ∧ ∀ e ∈ kvs.inner.inner.toListModel, JsonWF e.2
termination_by j => sizeOf j
decreasing_by
  · rename_i hmem
    have h1 := List.sizeOf_lt_of_mem hmem
    cases xs
    dsimp only at h1
    simp only [Lean.Json.arr.sizeOf_spec, Array.mk.sizeOf_spec]
    omega
  · rename_i hmem
    have h1 := sizeOf_snd_lt_of_mem_toListModel hmem
    cases kvs with
    | mk inner =>
      cases inner with
      | mk t =>
        dsimp only at h1
        simp only [Lean.Json.obj.sizeOf_spec, Std.TreeMap.Raw.mk.sizeOf_spec,
          Std.DTreeMap.Raw.mk.sizeOf_spec]
        omega

theorem JsonWF_null : JsonWF .null := by simp [JsonWF]
theorem JsonWF_bool (b : Bool) : JsonWF (.bool b) := by simp [JsonWF]
theorem JsonWF_num (n : Lean.JsonNumber) : JsonWF (.num n) := by simp [JsonWF]
theorem JsonWF_str (s : String) : JsonWF (.str s) := by simp [JsonWF]

theorem JsonWF_arr {xs : Array Lean.Json} (h : ∀ x ∈ xs.toList, JsonWF x) : JsonWF (.arr xs) := by
  rw [JsonWF]; exact h

private theorem findSomeRev?_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSomeRev? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp [List.findSomeRev?] at h
  | cons a rest ih =>
    simp only [List.findSomeRev?] at h
    cases hr : rest.findSomeRev? f with
    | some b' =>
      rw [hr] at h
      injection h with heq; subst heq
      rcases ih hr with ⟨x, hm, hfx⟩
      exact ⟨x, List.mem_cons_of_mem _ hm, hfx⟩
    | none =>
      rw [hr] at h
      exact ⟨a, List.mem_cons_self, h⟩

theorem JsonWF_mkObj {kvs : List (String × Lean.Json)} (h : ∀ p ∈ kvs, JsonWF p.2) :
    JsonWF (Lean.Json.mkObj kvs) := by
  unfold Lean.Json.mkObj
  rw [JsonWF]
  have hwf : (Std.TreeMap.Raw.ofList kvs compare).WF := Std.TreeMap.Raw.WF.ofList
  refine ⟨hwf, fun e hm => ?_⟩
  have hmemToList : (e.1, e.2) ∈ (Std.TreeMap.Raw.ofList kvs compare).toList := by
    change (e.1, e.2) ∈ Std.DTreeMap.Internal.Impl.Const.toList (Std.TreeMap.Raw.ofList kvs compare).inner.inner
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
    exact List.mem_map.mpr ⟨e, hm, rfl⟩
  have hget : (Std.TreeMap.Raw.ofList kvs compare)[e.1]? = some e.2 :=
    (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hmemToList
  have hget2 : Std.DTreeMap.Internal.Impl.Const.get? (Std.TreeMap.Raw.ofList kvs compare).inner.inner e.1 = some e.2 := hget
  have himpl : (Std.TreeMap.Raw.ofList kvs compare).inner.inner =
      (Std.DTreeMap.Internal.Impl.Const.insertMany Std.DTreeMap.Internal.Impl.empty kvs
        (Std.DTreeMap.Internal.Impl.WF.balanced Std.DTreeMap.Internal.Impl.WF.empty)).val := rfl
  rw [himpl, Std.DTreeMap.Internal.Impl.Const.get?_insertMany_list Std.DTreeMap.Internal.Impl.WF.empty] at hget2
  have hempty : Std.DTreeMap.Internal.Impl.Const.get? (Std.DTreeMap.Internal.Impl.empty : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) e.1 = none := rfl
  rw [hempty] at hget2
  cases hf : kvs.findSomeRev? (fun x => if compare x.1 e.1 = Ordering.eq then some x.2 else none) with
  | none => rw [hf] at hget2; cases hget2
  | some v =>
    rw [hf] at hget2
    simp only [Option.or, Option.some.injEq] at hget2
    subst hget2
    rcases findSomeRev?_mem hf with ⟨⟨k', v'⟩, hmemKvs, hfv⟩
    dsimp only at hfv
    split at hfv
    · injection hfv with heqv; rw [← heqv]; exact h (k', v') hmemKvs
    · cases hfv

theorem JsonWF_toJson (v : Value) : JsonWF (Value.toJson v) := by
  match v with
  | .null => rw [Value.toJson]; exact JsonWF_null
  | .bool b => rw [Value.toJson]; exact JsonWF_bool b
  | .num n => rw [Value.toJson]; exact JsonWF_num _
  | .str s => rw [Value.toJson]; exact JsonWF_str s
  | .arr xs =>
    rw [Value.toJson]
    apply JsonWF_arr
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hlt : y.size < (Value.arr xs).size := Value.size_lt_arr hy
    exact JsonWF_toJson y
  | .obj fs =>
    rw [Value.toJson]
    apply JsonWF_mkObj
    intro p hp
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
    rcases hp with ⟨⟨k, val⟩, hmem, rfl⟩
    have hlt : val.size < (Value.obj fs).size := Value.size_lt_obj_val (List.mem_reverse.mp hmem)
    exact JsonWF_toJson val
termination_by v.size

private theorem uniqueKeys_of_ordered_toListModel
    (l : List ((_ : String) × Lean.Json))
    (hord : List.Pairwise (fun a b => compare a.1 b.1 = Ordering.lt) l) :
    Value.UniqueKeys (l.map fun e => (e.1, Value.ofJson e.2)) := by
  rw [Value.uniqueKeys_iff_nodup_keys]
  have hmap : (l.map fun e => (e.1, Value.ofJson e.2)).map Prod.fst = l.map Sigma.fst := by
    induction l with | nil => simp | cons _ _ _ => simp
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

private theorem tree_mem_val_sizeOf_lt
    (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    ∀ e ∈ t.toListModel, sizeOf e.2 < sizeOf t := by
  induction t with
  | leaf => intro _ hm; simp [Std.DTreeMap.Internal.Impl.toListModel] at hm
  | inner _ _ v l r ihl ihr =>
    intro e' hm'
    rw [Std.DTreeMap.Internal.Impl.toListModel_inner] at hm'
    simp only [List.mem_append, List.mem_cons] at hm'
    simp only [Std.DTreeMap.Internal.Impl.inner.sizeOf_spec]
    rcases hm' with hl | rfl | hr
    · have := ihl e' hl; omega
    · dsimp only; omega
    · have := ihr e' hr; omega

/-- Every well-formed `Lean.Json` (`JsonWF j`) converts to a duplicate-key-free `Value.WellFormed`. -/
theorem wellFormed_ofJson_of_jsonWF (j : Lean.Json) (hwf : JsonWF j) :
    (Value.ofJson j).WellFormed := by
  have hstrong : ∀ (n : Nat) (j : Lean.Json), sizeOf j ≤ n → JsonWF j → (Value.ofJson j).WellFormed := by
    intro n
    induction n with
    | zero => intro j hle; cases j <;> simp at hle
    | succ k ih =>
      intro j hle hj
      cases j with
      | null | bool _ | num _ | str _ => simp [Value.ofJson, Value.WellFormed]
      | arr xs =>
        rw [Value.ofJson_arr, Value.wellFormed_arr_iff]
        rw [JsonWF] at hj
        intro v hv
        rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
        have h1 := List.sizeOf_lt_of_mem hx
        have h2 : sizeOf xs.toList < sizeOf (Lean.Json.arr xs) := by cases xs; simp_wf; omega
        exact ih x (by omega) (hj x hx)
      | obj kvs =>
        rw [Value.ofJson, Value.wellFormed_obj_iff, Value.ofJsonTree_eq_map_toListModel]
        rw [JsonWF] at hj
        rcases hj with ⟨hwfRaw, hchildren⟩
        refine ⟨uniqueKeys_of_ordered_toListModel _ hwfRaw.out.out.ordered, fun kv hkv => ?_⟩
        rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
        have h1 := tree_mem_val_sizeOf_lt kvs.inner.inner e he
        have h2 : sizeOf kvs.inner.inner < sizeOf (Lean.Json.obj kvs) := by
          cases kvs with | mk inner => cases inner with | mk t => simp_wf; omega
        exact ih e.2 (by omega) (hchildren e he)
  exact hstrong (sizeOf j) j (Nat.le_refl _) hwf

-- Fused single-pass checker verifying balancedness, strict BST ordering, and recursive
-- child well-formedness of a `Lean.Json.obj` tree in one traversal (replacing 3 separate passes!).
mutual
/-- Decidable single-pass `O(|j|)` structural well-formedness checker for arbitrary `Lean.Json`
values (such as values returned by `Lean.Json.parse`). Sound via `checkJsonWF_sound`. -/
def checkJsonWF : Lean.Json → Bool
  | .null | .bool _ | .num _ | .str _ => true
  | .arr xs => checkJsonWFArr xs 0
  | .obj kvs => checkTreeWF none none kvs.inner.inner
termination_by j => (sizeOf j, 1)
decreasing_by
  · apply Prod.Lex.left; simp_wf
  · cases kvs with | mk inner => cases inner with | mk t => apply Prod.Lex.left; simp_wf; omega

def checkJsonWFArr (xs : @& Array Lean.Json) (i : Nat) : Bool :=
  if h : i < xs.size then
    checkJsonWF xs[i] && checkJsonWFArr xs (i + 1)
  else true
termination_by (sizeOf xs, xs.size - i)
decreasing_by
  · apply Prod.Lex.left
    have hmem : xs[i] ∈ xs.toList := List.getElem_mem (by simpa using h)
    have h1 := List.sizeOf_lt_of_mem hmem
    have h2 : sizeOf xs.toList < sizeOf xs := by cases xs; simp_wf
    omega
  · apply Prod.Lex.right; omega

def checkTreeWF (lo? hi? : Option String) :
    Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) → Bool
  | .leaf => true
  | .inner sz k v l r =>
    let ls := l.size
    let rs := r.size
    (decide (ls + rs ≤ 1) ||
      (decide (ls ≤ Std.DTreeMap.Internal.delta * rs) &&
       decide (rs ≤ Std.DTreeMap.Internal.delta * ls))) &&
    decide (sz = ls + 1 + rs) &&
    (match lo? with | none => true | some lo => compare lo k == .lt) &&
    (match hi? with | none => true | some hi => compare k hi == .lt) &&
    checkTreeWF lo? (some k) l &&
    checkJsonWF v &&
    checkTreeWF (some k) hi? r
termination_by t => (sizeOf t, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)
end

/-- Soundness of the single-pass decidable well-formedness checker `checkJsonWF`:
if `checkJsonWF j = true` then `JsonWF j` holds, unlocking `evalCompiledJson_eq` for any
runtime-parsed `Lean.Json`! -/
theorem checkJsonWF_sound (j : Lean.Json) (h : checkJsonWF j = true) : JsonWF j := by
  have hstrong : ∀ (n : Nat) (j : Lean.Json), sizeOf j ≤ n → checkJsonWF j = true → JsonWF j := by
    intro n
    induction n with
    | zero => intro j hle; cases j <;> simp at hle
    | succ k ih =>
      intro j hle hj
      cases j with
      | null => exact JsonWF_null
      | bool b => exact JsonWF_bool b
      | num d => exact JsonWF_num d
      | str s => exact JsonWF_str s
      | arr xs =>
        rw [checkJsonWF.eq_def] at hj
        apply JsonWF_arr
        have haux : ∀ (rem idx : Nat), xs.size - idx ≤ rem →
            checkJsonWFArr xs idx = true →
            ∀ (m : Nat) (hm : m < xs.size), idx ≤ m → JsonWF xs[m] := by
          intro rem
          induction rem with
          | zero => intro idx hrem _ m hm hge; omega
          | succ r ihr =>
            intro idx hrem hck m hm hge
            rw [checkJsonWFArr.eq_def] at hck
            have hidx : idx < xs.size := by omega
            simp only [hidx, ↓reduceDIte, Bool.and_eq_true] at hck
            by_cases heq : m = idx
            · subst heq
              have hmem : xs[m] ∈ xs.toList := List.getElem_mem (by simpa using hm)
              have h1 := List.sizeOf_lt_of_mem hmem
              have h2 : sizeOf xs.toList < sizeOf (Lean.Json.arr xs) := by cases xs; simp_wf; omega
              exact ih xs[m] (by omega) hck.1
            · exact ihr (idx + 1) (by omega) hck.2 m hm (by omega)
        intro x hx
        rcases List.getElem_of_mem hx with ⟨m, hm, rfl⟩
        exact haux xs.size 0 (Nat.le_refl _) hj m (by simpa using hm) (Nat.zero_le _)
      | obj kvs =>
        rw [checkJsonWF.eq_def] at hj
        rw [JsonWF]
        have htree : ∀ (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) (lo? hi? : Option String),
            sizeOf t < sizeOf (Lean.Json.obj kvs) →
            checkTreeWF lo? hi? t = true →
            t.Balanced ∧
            (∀ e ∈ t.toListModel,
              (∀ lo, lo? = some lo → compare lo e.1 = .lt) ∧
              (∀ hi, hi? = some hi → compare e.1 hi = .lt)) ∧
            t.Ordered ∧
            (∀ e ∈ t.toListModel, JsonWF e.2) := by
          intro t
          induction t with
          | leaf =>
            intro _ _ _ _
            exact ⟨Std.DTreeMap.Internal.Impl.Balanced.leaf,
              fun _ hm => by simp [Std.DTreeMap.Internal.Impl.toListModel] at hm,
              List.Pairwise.nil,
              fun _ hm => by simp [Std.DTreeMap.Internal.Impl.toListModel] at hm⟩
          | inner sz key val l r ihl ihr =>
            intro lo? hi? hsz hck
            rw [checkTreeWF.eq_def] at hck
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck
            rcases hck with ⟨⟨⟨⟨⟨⟨hbalCond, hszEq⟩, hloB⟩, hhiB⟩, hlCk⟩, hvalCk⟩, hrCk⟩
            simp only [Std.DTreeMap.Internal.Impl.inner.sizeOf_spec] at hsz
            rcases ihl lo? (some key) (by omega) hlCk with ⟨hlBal, hlB, hlOrd, hlWF⟩
            rcases ihr (some key) hi? (by omega) hrCk with ⟨hrBal, hrB, hrOrd, hrWF⟩
            have hloK : ∀ lo, lo? = some lo → compare lo key = .lt := by
              intro lo hlo; rw [hlo] at hloB; exact beq_iff_eq.mp hloB
            have hhiK : ∀ hi, hi? = some hi → compare key hi = .lt := by
              intro hi hhi; rw [hhi] at hhiB; exact beq_iff_eq.mp hhiB
            refine ⟨Std.DTreeMap.Internal.Impl.Balanced.inner hlBal hrBal hbalCond hszEq, ?_, ?_, ?_⟩
            · intro e hm
              rw [Std.DTreeMap.Internal.Impl.toListModel_inner] at hm
              simp only [List.mem_append, List.mem_cons] at hm
              rcases hm with hl | rfl | hr
              · exact ⟨(hlB e hl).1, fun hi hhi =>
                  Std.TransCmp.lt_trans ((hlB e hl).2 key rfl) (hhiK hi hhi)⟩
              · exact ⟨hloK, hhiK⟩
              · exact ⟨fun lo hlo =>
                  Std.TransCmp.lt_trans (hloK lo hlo) ((hrB e hr).1 key rfl), (hrB e hr).2⟩
            · unfold Std.DTreeMap.Internal.Impl.Ordered
              rw [Std.DTreeMap.Internal.Impl.toListModel_inner, List.pairwise_append]
              refine ⟨hlOrd, List.pairwise_cons.mpr ⟨fun b hb => (hrB b hb).1 key rfl, hrOrd⟩, ?_⟩
              intro a ha b hb
              simp only [List.mem_cons] at hb
              rcases hb with rfl | hbr
              · exact (hlB a ha).2 key rfl
              · exact Std.TransCmp.lt_trans ((hlB a ha).2 key rfl) ((hrB b hbr).1 key rfl)
            · intro e hm
              rw [Std.DTreeMap.Internal.Impl.toListModel_inner] at hm
              simp only [List.mem_append, List.mem_cons] at hm
              rcases hm with hl | rfl | hr
              · exact hlWF e hl
              · exact ih val (by omega) hvalCk
              · exact hrWF e hr
        have htsz : sizeOf kvs.inner.inner < sizeOf (Lean.Json.obj kvs) := by
          cases kvs with | mk inner => cases inner with | mk t => simp_wf; omega
        rcases htree kvs.inner.inner none none htsz hj with ⟨hbal, _, hord, hchildren⟩
        exact ⟨Std.TreeMap.Raw.WF.mk (Std.DTreeMap.Raw.WF.mk (Std.DTreeMap.Internal.Impl.WF.wf hbal (fun [_] => hord))),
               hchildren⟩
  exact hstrong (sizeOf j) j (Nat.le_refl _) h

mutual
/-- Normalize integral JSON numbers (`1.0`, `42.00`, `0.000`) to scale-0 integers (`1`, `42`, `0`)
recursively throughout a `Lean.Json` value, while preserving all non-integral numbers, strings,
booleans, arrays, object keys, and tree structure. Use this helper before `Lean.fromJson?` /
`decodeJsonAs` / `decodeChecked` when decoding JSON Schema `"type": "integer"` payloads containing
zero-fraction decimals like `1.0` into Lean `Int` or `Nat` (whose `Lean.FromJson` requires exponent 0). -/
def normalizeIntegralJson : Lean.Json → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n =>
    let d := Decimal.ofJsonNumber n
    if d.isIntegerB then .num d.normalize.toJsonNumber else .num n
  | .str s => .str s
  | .arr xs => .arr (xs.toList.attach.map fun ⟨x, _⟩ => normalizeIntegralJson x).toArray
  | .obj kvs => .obj ⟨⟨normalizeIntegralTree kvs.inner.inner⟩⟩
termination_by j => (sizeOf j, 1)
decreasing_by
  · apply Prod.Lex.left
    have h1 := List.sizeOf_lt_of_mem (by assumption)
    have h2 : sizeOf xs.toList < sizeOf (Lean.Json.arr xs) := by cases xs; simp_wf; omega
    omega
  · cases kvs with | mk inner => cases inner with | mk t => apply Prod.Lex.left; simp_wf; omega

def normalizeIntegralTree :
    Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) →
    Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)
  | .leaf => .leaf
  | .inner sz k v l r =>
    .inner sz k (normalizeIntegralJson v) (normalizeIntegralTree l) (normalizeIntegralTree r)
termination_by t => (sizeOf t, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)
end

private theorem normalizeIntegralTree_size (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    (normalizeIntegralTree t).size = t.size := by
  cases t <;> rw [normalizeIntegralTree.eq_def] <;> rfl

private theorem normalizeIntegralTree_toListModel (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    (normalizeIntegralTree t).toListModel =
      t.toListModel.map fun e => ⟨e.1, normalizeIntegralJson e.2⟩ := by
  induction t with
  | leaf => rw [normalizeIntegralTree.eq_def]; rfl
  | inner sz k v l r ihl ihr =>
    rw [normalizeIntegralTree.eq_def, Std.DTreeMap.Internal.Impl.toListModel_inner,
        Std.DTreeMap.Internal.Impl.toListModel_inner, ihl, ihr, List.map_append, List.map_cons]

/-- `normalizeIntegralJson` preserves `JsonWF` unconditionally! -/
theorem JsonWF_normalizeIntegralJson (j : Lean.Json) (hwf : JsonWF j) :
    JsonWF (normalizeIntegralJson j) := by
  have hstrong : ∀ (n : Nat) (j : Lean.Json), sizeOf j ≤ n → JsonWF j → JsonWF (normalizeIntegralJson j) := by
    intro n
    induction n with
    | zero => intro j hle; cases j <;> simp at hle
    | succ k ih =>
      intro j hle hj
      cases j with
      | null => rw [normalizeIntegralJson.eq_def]; exact JsonWF_null
      | bool b => rw [normalizeIntegralJson.eq_def]; exact JsonWF_bool b
      | num d => rw [normalizeIntegralJson.eq_def]; dsimp only; split <;> exact JsonWF_num _
      | str s => rw [normalizeIntegralJson.eq_def]; exact JsonWF_str s
      | arr xs =>
        rw [normalizeIntegralJson.eq_def]
        rw [JsonWF] at hj
        apply JsonWF_arr
        intro x hx
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have h1 := List.sizeOf_lt_of_mem hy
        have h2 : sizeOf xs.toList < sizeOf (Lean.Json.arr xs) := by cases xs; simp_wf; omega
        exact ih y (by omega) (hj y hy)
      | obj kvs =>
        rw [normalizeIntegralJson.eq_def, JsonWF]
        rw [JsonWF] at hj
        rcases hj with ⟨hwfRaw, hchildren⟩
        have hbal : ∀ (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)),
            t.Balanced → (normalizeIntegralTree t).Balanced := by
          intro t hb
          induction hb with
          | leaf => rw [normalizeIntegralTree.eq_def]; exact Std.DTreeMap.Internal.Impl.Balanced.leaf
          | inner hl hr hbc hsz ihl ihr =>
            rw [normalizeIntegralTree.eq_def]
            exact Std.DTreeMap.Internal.Impl.Balanced.inner ihl ihr
              (by simpa only [normalizeIntegralTree_size] using hbc)
              (by simpa only [normalizeIntegralTree_size] using hsz)
        have hord : (normalizeIntegralTree kvs.inner.inner).Ordered := by
          unfold Std.DTreeMap.Internal.Impl.Ordered
          rw [normalizeIntegralTree_toListModel]
          have ho : List.Pairwise (fun a b => compare a.1 b.1 = Ordering.lt) kvs.inner.inner.toListModel :=
            hwfRaw.out.out.ordered
          exact List.pairwise_map.mpr ho
        refine ⟨Std.TreeMap.Raw.WF.mk (Std.DTreeMap.Raw.WF.mk (Std.DTreeMap.Internal.Impl.WF.wf
            (hbal _ hwfRaw.out.out.balanced) (fun [_] => hord))), ?_⟩
        intro e he
        rw [normalizeIntegralTree_toListModel] at he
        rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        have h1 := tree_mem_val_sizeOf_lt kvs.inner.inner e' he'
        have h2 : sizeOf kvs.inner.inner < sizeOf (Lean.Json.obj kvs) := by
          cases kvs with | mk inner => cases inner with | mk t => simp_wf; omega
        exact ih e'.2 (by omega) (hchildren e' he')
  exact hstrong (sizeOf j) j (Nat.le_refl _) hwf

/-- `normalizeIntegralJson` preserves JSON semantic equivalence (`Value.eqv`) unconditionally,
so `Spec.Validates` is 100% invariant under `normalizeIntegralJson`! -/
theorem ofJson_normalizeIntegralJson_eqv (j : Lean.Json) :
    (Value.ofJson (normalizeIntegralJson j)).eqv (Value.ofJson j) := by
  have hstrong : ∀ (n : Nat) (j : Lean.Json), sizeOf j ≤ n →
      (Value.ofJson (normalizeIntegralJson j)).eqv (Value.ofJson j) := by
    intro n
    induction n with
    | zero => intro j hle; cases j <;> simp at hle
    | succ k ih =>
      intro j hle
      cases j with
      | null => rw [normalizeIntegralJson.eq_def]; exact Value.eqv_refl _
      | bool b => rw [normalizeIntegralJson.eq_def]; exact Value.eqv_refl _
      | str s => rw [normalizeIntegralJson.eq_def]; exact Value.eqv_refl _
      | num d =>
        rw [normalizeIntegralJson.eq_def]; dsimp only
        split
        · simp only [Value.ofJson_num, Value.eqv, Decimal.ofJsonNumber, Decimal.toJsonNumber]
          exact Decimal.normalize_eqv _
        · exact Value.eqv_refl _
      | arr xs =>
        rw [normalizeIntegralJson.eq_def, Value.ofJson_arr, Value.ofJson_arr, Value.eqv]
        simp only [List.length_map, List.length_attach, true_and]
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_attach]
        have hi : i < xs.toList.length := by simpa using h2
        have h1' := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have h2' : sizeOf xs.toList < sizeOf (Lean.Json.arr xs) := by cases xs; simp_wf; omega
        exact ih xs.toList[i] (by omega)
      | obj kvs =>
        rw [normalizeIntegralJson.eq_def, Value.ofJson, Value.ofJson,
            Value.ofJsonTree_eq_map_toListModel, Value.ofJsonTree_eq_map_toListModel,
            normalizeIntegralTree_toListModel, Value.eqv_obj_iff]
        intro key
        have h2 : sizeOf kvs.inner.inner < sizeOf (Lean.Json.obj kvs) := by
          cases kvs with | mk inner => cases inner with | mk t => simp_wf; omega
        have hlist : ∀ (l : List ((_ : String) × Lean.Json)),
            (∀ e ∈ l, sizeOf e.2 ≤ k) →
            match Value.lookupField ((l.map fun e => (⟨e.1, normalizeIntegralJson e.2⟩ : (_ : String) × Lean.Json)).map fun e => (e.1, Value.ofJson e.2)) key,
                  Value.lookupField (l.map fun e => (e.1, Value.ofJson e.2)) key with
            | none, none => True | some v1, some v2 => v1.eqv v2 | _, _ => False := by
          intro l hsz
          induction l with
          | nil => trivial
          | cons e rest ihr =>
            simp only [List.map_cons, Value.lookupField]
            by_cases hk : (e.1 == key) = true
            · simp only [hk, ↓reduceIte]
              exact ih e.2 (hsz e List.mem_cons_self)
            · simp only [hk, Bool.false_eq_true, ↓reduceIte]
              exact ihr (fun e' hm => hsz e' (List.mem_cons_of_mem _ hm))
        exact hlist kvs.inner.inner.toListModel (fun e he => by have := tree_mem_val_sizeOf_lt kvs.inner.inner e he; omega)
  exact hstrong (sizeOf j) j (Nat.le_refl _)

private theorem getValue?_map_ofJson (l : List ((_ : String) × Lean.Json)) (k : String) :
    (Std.Internal.List.getValue? k l).map Value.ofJson =
      Value.lookupField (l.map fun e => (e.1, Value.ofJson e.2)) k := by
  induction l with
  | nil => simp [Std.Internal.List.getValue?_nil, Value.lookupField]
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [Std.Internal.List.getValue?_cons, List.map_cons, Value.lookupField]
    cases (k' == k) <;> simp [ih]

private theorem treeMap_get?_eq_lookupField (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : kvs.WF) (k : String) :
    (kvs.get? k).map Value.ofJson = Value.lookupField (Value.ofJsonTree kvs.inner.inner []) k := by
  rw [Value.ofJsonTree_eq_map_toListModel, ← getValue?_map_ofJson]
  have hord : kvs.inner.inner.Ordered := Std.DTreeMap.Internal.Impl.WF.ordered hwf.out.out
  have hget : kvs.get? k = Std.DTreeMap.Internal.Impl.Const.get? kvs.inner.inner k := rfl
  rw [hget, Std.DTreeMap.Internal.Impl.Const.get?_eq_getValue? hord]

private theorem treeMap_size_eq_length (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : kvs.WF) :
    kvs.size = (Value.ofJsonTree kvs.inner.inner []).length := by
  rw [Value.ofJsonTree_eq_map_toListModel, List.length_map]
  have hbal : kvs.inner.inner.Balanced := Std.DTreeMap.Internal.Impl.WF.balanced hwf.out.out
  exact Std.DTreeMap.Internal.Impl.size_eq_length kvs.inner.inner hbal

private theorem treeMap_get?_wf (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : JsonWF (.obj kvs)) (k : String) (v : Lean.Json) (hget : kvs.get? k = some v) :
    JsonWF v := by
  rw [JsonWF] at hwf
  have hord : kvs.inner.inner.Ordered := Std.DTreeMap.Internal.Impl.WF.ordered hwf.1.out.out
  have hgv : Std.Internal.List.getValue? k kvs.inner.inner.toListModel = some v := by
    have h1 : kvs.get? k = Std.DTreeMap.Internal.Impl.Const.get? kvs.inner.inner k := rfl
    rw [← Std.DTreeMap.Internal.Impl.Const.get?_eq_getValue? hord, ← h1]
    exact hget
  have hmem : ∃ e ∈ kvs.inner.inner.toListModel, e.2 = v := by
    generalize kvs.inner.inner.toListModel = l at hgv
    induction l with
    | nil => simp [Std.Internal.List.getValue?_nil] at hgv
    | cons e rest ih =>
      rcases e with ⟨k', v'⟩
      rw [Std.Internal.List.getValue?_cons] at hgv
      split at hgv
      · injection hgv with hv; exact ⟨⟨k', v'⟩, List.mem_cons_self, hv⟩
      · rcases ih hgv with ⟨e', hm', he'⟩
        exact ⟨e', List.mem_cons_of_mem _ hm', he'⟩
  rcases hmem with ⟨e, hm, rfl⟩
  exact hwf.2 e hm

/-- Direct `O(n)` uniqueness check on `Array Lean.Json` (zero `Array.toList` copy, single hash per item). -/
def allUniqueJson (xs : @& Array Lean.Json) : Bool :=
  if xs.size ≤ 1 then true
  else
    let rec go (seen : Std.HashSet CanonValue) (i : Nat) : Bool :=
      if h : i < xs.size then
        let cx := (Value.ofJson xs[i]).canonicalize
        let (present, seen') := seen.containsThenInsert cx
        if present then false
        else go seen' (i + 1)
      else true
    termination_by xs.size - i
    go (Std.HashSet.emptyWithCapacity xs.size) 0

private theorem allUniqueJson_go_eq (xs : Array Lean.Json) (seen : Std.HashSet CanonValue) (i : Nat) :
    allUniqueJson.go xs seen i =
      Value.allUniqueFast.go seen ((xs.toList.drop i).map Value.ofJson) := by
  by_cases h : i < xs.size
  · have hlen : i < xs.toList.length := by simpa using h
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [allUniqueJson.go, hdrop, List.map_cons, Value.allUniqueFast.go]
    simp only [h, ↓reduceDIte, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]
    split
    · rfl
    · exact allUniqueJson_go_eq xs (seen.insert (Value.ofJson xs[i]).canonicalize) (i + 1)
  · have hge : xs.toList.length ≤ i := by simp only [Array.length_toList]; omega
    rw [allUniqueJson.go, List.drop_of_length_le hge, List.map_nil, Value.allUniqueFast.go]
    simp only [h, ↓reduceDIte]
termination_by xs.size - i

theorem allUniqueJson_eq (xs : Array Lean.Json) :
    allUniqueJson xs = Value.allUnique (xs.toList.map Value.ofJson) := by
  unfold allUniqueJson
  by_cases h1 : xs.size ≤ 1
  · simp only [h1, ↓reduceIte]
    cases hl : xs.toList with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [Value.allUnique]
      | cons b rest' =>
        have hsz : xs.size = xs.toList.length := rfl
        rw [hl] at hsz; simp at hsz; omega
  · simp only [h1, ↓reduceIte, allUniqueJson_go_eq, List.drop_zero, Value.allUniqueFast_go_eq]
    simp

private theorem treeMap_contains_eq_isSome_get? (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : kvs.WF) (k : String) :
    kvs.contains k = (kvs.get? k).isSome := by
  have h1 : kvs.contains k = Std.DTreeMap.Internal.Impl.contains k kvs.inner.inner := rfl
  have h2 : kvs.get? k = Std.DTreeMap.Internal.Impl.Const.get? kvs.inner.inner k := rfl
  have hord : kvs.inner.inner.Ordered := Std.DTreeMap.Internal.Impl.WF.ordered hwf.out.out
  rw [h1, h2, Std.DTreeMap.Internal.Impl.contains_eq_containsKey hord,
      Std.DTreeMap.Internal.Impl.Const.get?_eq_getValue? hord]
  induction kvs.inner.inner.toListModel with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [Std.Internal.List.containsKey_cons, Std.Internal.List.getValue?_cons]
    cases (k' == k) <;> simp [ih]

def checkReqListJson (kvs : @& Std.TreeMap.Raw String Lean.Json compare) : List String → Bool
  | [] => true
  | k :: rest => kvs.contains k && checkReqListJson kvs rest

private theorem checkReqListJson_eq (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : kvs.WF) (req : List String) :
    checkReqListJson kvs req =
      req.all fun k => (Value.lookupField (Value.ofJsonTree kvs.inner.inner []) k).isSome := by
  induction req with
  | nil => rfl
  | cons k rest ih =>
    simp only [checkReqListJson, List.all_cons, ih, treeMap_contains_eq_isSome_get? kvs hwf]
    rw [← treeMap_get?_eq_lookupField kvs hwf k, Option.isSome_map]

def checkDepReqListJson (kvs : @& Std.TreeMap.Raw String Lean.Json compare) :
    List (String × List String) → Bool
  | [] => true
  | (k, reqs) :: rest =>
    (if kvs.contains k then checkReqListJson kvs reqs else true) &&
    checkDepReqListJson kvs rest

private theorem checkDepReqListJson_eq (kvs : Std.TreeMap.Raw String Lean.Json compare)
    (hwf : kvs.WF) (deps : List (String × List String)) :
    checkDepReqListJson kvs deps =
      deps.all fun (k, reqs) =>
        if (Value.lookupField (Value.ofJsonTree kvs.inner.inner []) k).isSome then
          reqs.all fun r => (Value.lookupField (Value.ofJsonTree kvs.inner.inner []) r).isSome
        else true := by
  induction deps with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, reqs⟩
    simp only [checkDepReqListJson, List.all_cons, ih, checkReqListJson_eq kvs hwf,
      treeMap_contains_eq_isSome_get? kvs hwf]
    rw [← treeMap_get?_eq_lookupField kvs hwf k, Option.isSome_map]

mutual
/-- Direct `Lean.Json` evaluator for `CompiledSchema`: avoids `Value.ofJson` conversion
entirely, operating directly on `Array Lean.Json` (`O(1)` size, index loops),
`Std.TreeMap.Raw` (`O(1)` size, `O(log n)` lookups, single-pass in-order tree scan), and
unboxed `Lean.JsonNumber` fields (zero `Decimal` wrapper allocation). -/
def evalCompiledJson (cs : @& CompiledSchema) (j : @& Lean.Json) : Bool :=
  match cs with
  | .bool b => b
  | .typeOnly mask => checkTypeMaskJson mask j
  | .numCheck hasType mask mult? max? emax? min? emin? =>
    if hasType && !checkTypeMaskJson mask j then false
    else match j with
      | .num n => checkNumBoundsJson mult? max? emax? min? emin? n
      | _ => true
  | .strCheck hasType mask minL? maxL? pat? =>
    if hasType && !checkTypeMaskJson mask j then false
    else match j with
      | .str s => checkStrChecks minL? maxL? pat? s
      | _ => true
  | .obj ⟨checkValidation, checkApplicator, hasTypeCheck, typeMask, enum?, const?,
      multipleOf?, maximum?, exclusiveMaximum?, minimum?, exclusiveMinimum?,
      minLength?, maxLength?, pattern?, maxItems?, minItems?, uniqueItems,
      maxProperties?, minProperties?, required?, dependentRequired?,
      allOf?, anyOf?, oneOf?, not?, ifThenElse?,
      prefixItems?, items?, contains?,
      dependentSchemas?, properties?, patternProperties, additionalProperties?, propertyNames?,
      _needsFieldLookup, hasObjFieldScan⟩ =>
    let okUniv :=
      if !checkValidation then true
      else
        (if hasTypeCheck then checkTypeMaskJson typeMask j else true) &&
        optBool enum? (fun ce => checkCompiledEnumJson ce j) &&
        optBool const? (fun c => checkConstJson c j)
    if !okUniv then false else
    match j with
    | .obj kvs =>
      let okObjVal :=
        if !checkValidation then true
        else
          optBool maxProperties? (fun k => decide (kvs.size ≤ k)) &&
          optBool minProperties? (fun k => decide (kvs.size ≥ k)) &&
          optBool required? (fun req => checkReqListJson kvs req) &&
          optBool dependentRequired? (fun deps => checkDepReqListJson kvs deps)
      if !okObjVal then false
      else if !checkApplicator then true
      else
        evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j &&
        (match dependentSchemas? with
          | none => true
          | some deps => evalDepSchemasJson deps j kvs) &&
        (match properties? with
          | none => true
          | some props => evalPropsJson props kvs) &&
        (if hasObjFieldScan then
          evalObjFieldsTreeJson patternProperties additionalProperties? propertyNames? kvs.inner.inner
        else true)
    | .arr xs =>
      let okArrVal :=
        if !checkValidation then true
        else
          optBool maxItems? (fun k => decide (xs.size ≤ k)) &&
          optBool minItems? (fun k => decide (xs.size ≥ k)) &&
          (if uniqueItems then allUniqueJson xs else true)
      if !okArrVal then false
      else if !checkApplicator then true
      else
        evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j &&
        (match prefixItems? with
          | none => true
          | some ps => evalPrefixItemsJson ps xs 0) &&
        (match items? with
          | none => true
          | some (startIdx, itS) => evalAllItemsJson itS xs startIdx) &&
        (match contains? with
          | none => true
          | some (cS, minC, maxC?) => evalContainsJson cS minC maxC? 0 xs 0)
    | .num n =>
      let okNumVal :=
        if !checkValidation then true
        else checkNumBoundsJson multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum? n
      if !okNumVal then false
      else if !checkApplicator then true
      else evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j
    | .str s =>
      let okStrVal :=
        if !checkValidation then true
        else checkStrChecks minLength? maxLength? pattern? s
      if !okStrVal then false
      else if !checkApplicator then true
      else evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j
    | .null =>
      if !checkApplicator then true
      else evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j
    | .bool _ =>
      if !checkApplicator then true
      else evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j
termination_by (sizeOf cs, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)

def evalLogicalObjJson (allOf? anyOf? oneOf? : @& Option (List CompiledSchema))
    (not? : @& Option CompiledSchema)
    (ifThenElse? : @& Option (CompiledSchema × Option CompiledSchema × Option CompiledSchema))
    (j : @& Lean.Json) : Bool :=
  (match allOf? with
    | none => true
    | some subs => evalAllOfJson subs j) &&
  (match anyOf? with
    | none => true
    | some subs => evalAnyOfJson subs j) &&
  (match oneOf? with
    | none => true
    | some subs => evalOneOfJson subs j false) &&
  (match not? with
    | none => true
    | some sub => !(evalCompiledJson sub j)) &&
  (match ifThenElse? with
    | none => true
    | some (ifS, then?, else?) =>
      bif evalCompiledJson ifS j then
        match then? with | none => true | some t => evalCompiledJson t j
      else
        match else? with | none => true | some e => evalCompiledJson e j)
termination_by (sizeOf allOf? + sizeOf anyOf? + sizeOf oneOf? + sizeOf not? + sizeOf ifThenElse?, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)

def evalAllOfJson (ss : @& List CompiledSchema) (j : @& Lean.Json) : Bool :=
  match ss with
  | [] => true
  | s :: rest => evalCompiledJson s j && evalAllOfJson rest j
termination_by (sizeOf ss, 0)

def evalAnyOfJson (ss : @& List CompiledSchema) (j : @& Lean.Json) : Bool :=
  match ss with
  | [] => false
  | s :: rest => evalCompiledJson s j || evalAnyOfJson rest j
termination_by (sizeOf ss, 0)

def evalOneOfJson (ss : @& List CompiledSchema) (j : @& Lean.Json) (seen : Bool) : Bool :=
  match ss with
  | [] => seen
  | s :: rest =>
    bif evalCompiledJson s j then
      bif seen then false else evalOneOfJson rest j true
    else evalOneOfJson rest j seen
termination_by (sizeOf ss, 0)

def evalPrefixItemsJson (ps : @& List CompiledSchema) (xs : @& Array Lean.Json) (idx : Nat) : Bool :=
  match ps with
  | [] => true
  | s :: ss =>
    if h : idx < xs.size then
      evalCompiledJson s xs[idx] && evalPrefixItemsJson ss xs (idx + 1)
    else true
termination_by (sizeOf ps, 0)

def evalAllItemsJson (sub : @& CompiledSchema) (xs : @& Array Lean.Json) (idx : Nat) : Bool :=
  if h : idx < xs.size then
    evalCompiledJson sub xs[idx] && evalAllItemsJson sub xs (idx + 1)
  else true
termination_by (sizeOf sub + 1, xs.size - idx)

def evalContainsJson (sub : @& CompiledSchema) (minC : Nat) (maxC? : Option Nat)
    (cnt : Nat) (xs : @& Array Lean.Json) (idx : Nat) : Bool :=
  if h : idx < xs.size then
    let cnt' := bif evalCompiledJson sub xs[idx] then cnt + 1 else cnt
    match maxC? with
    | none =>
      bif decide (cnt' ≥ minC) then true
      else evalContainsJson sub minC none cnt' xs (idx + 1)
    | some maxC =>
      bif decide (cnt' > maxC) then false
      else evalContainsJson sub minC (some maxC) cnt' xs (idx + 1)
  else
    decide (cnt ≥ minC) &&
      match maxC? with | none => true | some maxC => decide (cnt ≤ maxC)
termination_by (sizeOf sub + 1, xs.size - idx)

def evalDepSchemasJson (deps : @& List (String × CompiledSchema)) (j : @& Lean.Json)
    (kvs : @& Std.TreeMap.Raw String Lean.Json compare) : Bool :=
  match deps with
  | [] => true
  | (k, sub) :: rest =>
    (bif kvs.contains k then evalCompiledJson sub j else true) &&
    evalDepSchemasJson rest j kvs
termination_by (sizeOf deps, 0)

def evalPropsJson (props : @& List (String × CompiledSchema))
    (kvs : @& Std.TreeMap.Raw String Lean.Json compare) : Bool :=
  match props with
  | [] => true
  | (k, sub) :: rest =>
    (match kvs.get? k with | none => true | some val => evalCompiledJson sub val) &&
    evalPropsJson rest kvs
termination_by (sizeOf props, 0)

def evalPatPropsForFieldJson (pps : @& List (Option Regex.Compiled × CompiledSchema))
    (k : @& String) (val : @& Lean.Json) (matched : Bool) : PatPropRes :=
  match pps with
  | [] => if matched then .matched else .noMatch
  | (r?, sub) :: rest =>
    bif matchCompiledRegex r? k then
      bif evalCompiledJson sub val then evalPatPropsForFieldJson rest k val true
      else .failed
    else evalPatPropsForFieldJson rest k val matched
termination_by (sizeOf pps, 0)

def evalObjFieldsTreeJson (pps : @& List (Option Regex.Compiled × CompiledSchema))
    (add? : @& Option (Std.HashSet String × CompiledSchema))
    (pn? : @& Option CompiledSchema)
    (t : @& Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) : Bool :=
  match t with
  | .leaf => true
  | .inner _ k val l r =>
    evalObjFieldsTreeJson pps add? pn? l &&
    (match pn? with
      | none => true
      | some pnS => evalCompiledJson pnS (.str k)) &&
    (let ppRes := if pps.isEmpty then PatPropRes.noMatch else evalPatPropsForFieldJson pps k val false
     match ppRes with
      | .failed => false
      | .noMatch =>
        (match add? with
          | none => true
          | some (propSet, addS) =>
            bif propSet.contains k then true
            else evalCompiledJson addS val) &&
        evalObjFieldsTreeJson pps add? pn? r
      | .matched =>
        evalObjFieldsTreeJson pps add? pn? r)
termination_by (sizeOf pps + sizeOf add? + sizeOf pn? + 1, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; simp_wf; first | done | omega)
    | (apply Prod.Lex.right; simp_wf; first | done | omega)
end

private theorem evalObjFields_append
    (pps : List (Option Regex.Compiled × CompiledSchema))
    (add? : Option (Std.HashSet String × CompiledSchema))
    (pn? : Option CompiledSchema)
    (fs1 fs2 : List (String × Value)) :
    evalObjFields pps add? pn? (fs1 ++ fs2) =
      (evalObjFields pps add? pn? fs1 && evalObjFields pps add? pn? fs2) := by
  induction fs1 with
  | nil =>
    have hnil : evalObjFields pps add? pn? [] = true := by rw [evalObjFields.eq_def]
    simp only [List.nil_append, hnil, Bool.true_and]
  | cons kv rest ih =>
    rcases kv with ⟨k, val⟩
    simp only [List.cons_append]
    rw [evalObjFields.eq_def, evalObjFields.eq_def]
    dsimp only
    rw [ih]
    cases (match pn? with | none => true | some pnS => evalCompiled pnS (.str k)) with
    | false => simp only [Bool.false_and]
    | true =>
      simp only [Bool.true_and, evalPatPropsForField_empty_skip]
      cases evalPatPropsForField pps k val false with
      | failed => simp only [Bool.false_and]
      | noMatch => exact (Bool.and_assoc _ _ _).symm
      | matched => rfl

/-- **Master Direct `Lean.Json` Evaluator Equivalence Theorem**:
For every compiled schema `cs` and every well-formed `Lean.Json` instance `j` (`JsonWF j`),
evaluating `cs` directly on `j` produces the **exact** same boolean as converting `j` to
`Value.ofJson j` and evaluating `evalCompiled`! -/
theorem evalCompiledJson_eq (cs : CompiledSchema) (j : Lean.Json) (hwf : JsonWF j) :
    evalCompiledJson cs j = evalCompiled cs (Value.ofJson j) := by
  have hstrong : ∀ (n : Nat) (cs : CompiledSchema) (j : Lean.Json),
      sizeOf cs ≤ n → JsonWF j → evalCompiledJson cs j = evalCompiled cs (Value.ofJson j) := by
    intro n
    induction n with
    | zero => intro cs; cases cs <;> (simp; try omega)
    | succ k ih =>
      intro cs j hle hjwf
      have hsub : ∀ (sub : CompiledSchema) (j' : Lean.Json),
          sizeOf sub < sizeOf cs → JsonWF j' →
          evalCompiledJson sub j' = evalCompiled sub (Value.ofJson j') :=
        fun sub j' hlt hwf' => ih sub j' (by omega) hwf'
      cases cs with
      | bool b => rw [evalCompiledJson.eq_def, evalCompiled.eq_def]
      | typeOnly mask =>
        rw [evalCompiledJson.eq_def, evalCompiled.eq_def]
        exact checkTypeMaskJson_eq mask j
      | numCheck hasType mask mult? max? emax? min? emin? =>
        rw [evalCompiledJson.eq_def, evalCompiled.eq_def]
        simp only [checkTypeMaskJson_eq]
        cases j <;> simp [checkNumBoundsJson_eq, Value.ofJson_null, Value.ofJson_bool, Value.ofJson_num,
          Value.ofJson_str, Value.ofJson_arr, Value.ofJson]
      | strCheck hasType mask minL? maxL? pat? =>
        rw [evalCompiledJson.eq_def, evalCompiled.eq_def]
        simp only [checkTypeMaskJson_eq]
        cases j <;> simp [Value.ofJson_null, Value.ofJson_bool, Value.ofJson_num,
          Value.ofJson_str, Value.ofJson_arr, Value.ofJson]
      | obj o =>
        cases o with
        | mk checkValidation checkApplicator hasTypeCheck typeMask enum? const?
             multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum?
             minLength? maxLength? pattern? maxItems? minItems? uniqueItems
             maxProperties? minProperties? required? dependentRequired?
             allOf? anyOf? oneOf? not? ifThenElse?
             prefixItems? items? contains?
             dependentSchemas? properties? patternProperties additionalProperties? propertyNames?
             needsFieldLookup hasObjFieldScan =>
        let o : CompiledObj CompiledSchema :=
          ⟨checkValidation, checkApplicator, hasTypeCheck, typeMask, enum?, const?,
           multipleOf?, maximum?, exclusiveMaximum?, minimum?, exclusiveMinimum?,
           minLength?, maxLength?, pattern?, maxItems?, minItems?, uniqueItems,
           maxProperties?, minProperties?, required?, dependentRequired?,
           allOf?, anyOf?, oneOf?, not?, ifThenElse?,
           prefixItems?, items?, contains?,
           dependentSchemas?, properties?, patternProperties, additionalProperties?, propertyNames?,
           needsFieldLookup, hasObjFieldScan⟩
        have hlt_allOf : ∀ {ss : List CompiledSchema} {s : CompiledSchema},
            allOf? = some ss → s ∈ ss → sizeOf s < sizeOf (CompiledSchema.obj o) := by
          intro ss s h hm; subst h; have := List.sizeOf_lt_of_mem hm; simp [o]; omega
        have hlt_anyOf : ∀ {ss : List CompiledSchema} {s : CompiledSchema},
            anyOf? = some ss → s ∈ ss → sizeOf s < sizeOf (CompiledSchema.obj o) := by
          intro ss s h hm; subst h; have := List.sizeOf_lt_of_mem hm; simp [o]; omega
        have hlt_oneOf : ∀ {ss : List CompiledSchema} {s : CompiledSchema},
            oneOf? = some ss → s ∈ ss → sizeOf s < sizeOf (CompiledSchema.obj o) := by
          intro ss s h hm; subst h; have := List.sizeOf_lt_of_mem hm; simp [o]; omega
        have hlt_not : ∀ {s : CompiledSchema},
            not? = some s → sizeOf s < sizeOf (CompiledSchema.obj o) := by
          intro s h; subst h; simp [o]; omega
        have hlt_if : ∀ {p}, ifThenElse? = some p → sizeOf p.1 < sizeOf (CompiledSchema.obj o) := by
          intro p h; subst h; rcases p with ⟨a, b, c⟩; simp [o]; omega
        have hlt_then : ∀ {p} {t : CompiledSchema},
            ifThenElse? = some p → p.2.1 = some t → sizeOf t < sizeOf (CompiledSchema.obj o) := by
          intro p t h ht; subst h; rcases p with ⟨a, b, c⟩; simp only at ht; subst ht; simp [o]; omega
        have hlt_else : ∀ {p} {e : CompiledSchema},
            ifThenElse? = some p → p.2.2 = some e → sizeOf e < sizeOf (CompiledSchema.obj o) := by
          intro p e h he; subst h; rcases p with ⟨a, b, c⟩; simp only at he; subst he; simp [o]; omega
        have hlogic : evalLogicalObjJson allOf? anyOf? oneOf? not? ifThenElse? j =
            evalLogicalObj allOf? anyOf? oneOf? not? ifThenElse? (Value.ofJson j) := by
          rw [evalLogicalObjJson.eq_def, evalLogicalObj.eq_def]
          congr 1
          · congr 1
            · congr 1
              · congr 1
                · cases h : allOf? with
                  | none => rfl
                  | some ss =>
                    have haux : ∀ (l : List CompiledSchema), (∀ s ∈ l, sizeOf s < sizeOf (CompiledSchema.obj o)) →
                        evalAllOfJson l j = evalAllOf l (Value.ofJson j) := by
                      intro l hl
                      induction l with
                      | nil => simp [evalAllOfJson, evalAllOf]
                      | cons s rest ihr =>
                        simp only [evalAllOfJson, evalAllOf,
                          hsub s j (hl s List.mem_cons_self) hjwf,
                          ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                    exact haux ss (fun s hm => hlt_allOf h hm)
                · cases h : anyOf? with
                  | none => rfl
                  | some ss =>
                    have haux : ∀ (l : List CompiledSchema), (∀ s ∈ l, sizeOf s < sizeOf (CompiledSchema.obj o)) →
                        evalAnyOfJson l j = evalAnyOf l (Value.ofJson j) := by
                      intro l hl
                      induction l with
                      | nil => simp [evalAnyOfJson, evalAnyOf]
                      | cons s rest ihr =>
                        simp only [evalAnyOfJson, evalAnyOf,
                          hsub s j (hl s List.mem_cons_self) hjwf,
                          ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                    exact haux ss (fun s hm => hlt_anyOf h hm)
              · cases h : oneOf? with
                | none => rfl
                | some ss =>
                  have haux : ∀ (l : List CompiledSchema) (seen : Bool),
                      (∀ s ∈ l, sizeOf s < sizeOf (CompiledSchema.obj o)) →
                      evalOneOfJson l j seen = evalOneOf l (Value.ofJson j) seen := by
                    intro l seen hl
                    induction l generalizing seen with
                    | nil => simp [evalOneOfJson, evalOneOf]
                    | cons s rest ihr =>
                      simp only [evalOneOfJson, evalOneOf,
                        hsub s j (hl s List.mem_cons_self) hjwf]
                      cases evalCompiled s (Value.ofJson j) with
                      | true =>
                        cases seen with
                        | true => rfl
                        | false => exact ihr true (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                      | false => exact ihr seen (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                  exact haux ss false (fun s hm => hlt_oneOf h hm)
            · cases h : not? with
              | none => rfl
              | some sub => simp only [hsub sub j (hlt_not h) hjwf]
          · cases h : ifThenElse? with
            | none => rfl
            | some p =>
              rcases p with ⟨ifS, then?, else?⟩
              dsimp only
              rw [hsub ifS j (hlt_if h) hjwf]
              cases evalCompiled ifS (Value.ofJson j) with
              | true =>
                simp only [Bool.cond_true]
                cases ht : then? with
                | none => rfl
                | some t => exact hsub t j (hlt_then h ht) hjwf
              | false =>
                simp only [Bool.cond_false]
                cases he : else? with
                | none => rfl
                | some e => exact hsub e j (hlt_else h he) hjwf
        have huniv :
            (if !checkValidation then true
             else (if hasTypeCheck then checkTypeMaskJson typeMask j else true) &&
                  optBool enum? (fun ce => checkCompiledEnumJson ce j) &&
                  optBool const? (fun c => checkConstJson c j)) =
            (if !checkValidation then true
             else (if hasTypeCheck then checkTypeMask typeMask (Value.ofJson j) else true) &&
                  optBool enum? (fun ce => checkCompiledEnum ce (Value.ofJson j)) &&
                  optBool const? (fun c => checkConstB c (Value.ofJson j))) := by
          cases checkValidation with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, checkTypeMaskJson_eq]
            congr 1
            · congr 1
              cases enum? with
              | none => rfl
              | some ce => exact checkCompiledEnumJson_eq ce j
            · cases const? with
              | none => rfl
              | some c => exact checkConstJson_eq c j
        rw [evalCompiledJson.eq_def, evalCompiled.eq_def]
        dsimp only
        change (if !(if !checkValidation then true
             else (if hasTypeCheck then checkTypeMaskJson typeMask j else true) &&
                  optBool enum? (fun ce => checkCompiledEnumJson ce j) &&
                  optBool const? (fun c => checkConstJson c j)) then false else _) =
          (if !(if !checkValidation then true
             else (if hasTypeCheck then checkTypeMask typeMask (Value.ofJson j) else true) &&
                  optBool enum? (fun ce => checkCompiledEnum ce (Value.ofJson j)) &&
                  optBool const? (fun c => checkConstB c (Value.ofJson j))) then false else _)
        rw [huniv]
        cases (if !checkValidation then true
               else (if hasTypeCheck then checkTypeMask typeMask (Value.ofJson j) else true) &&
                    optBool enum? (fun ce => checkCompiledEnum ce (Value.ofJson j)) &&
                    optBool const? (fun c => checkConstB c (Value.ofJson j))) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases j with
          | null =>
            rw [Value.ofJson_null] at hlogic ⊢
            simp only [hlogic]
          | bool b =>
            rw [Value.ofJson_bool] at hlogic ⊢
            simp only [hlogic]
          | num n =>
            rw [Value.ofJson_num] at hlogic ⊢
            simp only [checkNumBoundsJson_eq, hlogic]
          | str s =>
            rw [Value.ofJson_str] at hlogic ⊢
            simp only [hlogic]
          | arr xs =>
            have hwfArr : ∀ x ∈ xs.toList, JsonWF x := by rw [JsonWF] at hjwf; exact hjwf
            have hlenEq : xs.size = (xs.toList.map Value.ofJson).length := by simp
            rw [Value.ofJson_arr] at hlogic ⊢
            dsimp only
            rw [hlenEq, allUniqueJson_eq, Value.allUniqueFast_eq_allUnique, hlogic]
            have hPref : ∀ ps, prefixItems? = some ps →
                evalPrefixItemsJson ps xs 0 = evalPrefixItems ps (xs.toList.map Value.ofJson) := by
              intro ps h
              have hlt : ∀ s ∈ ps, sizeOf s < sizeOf (CompiledSchema.obj o) := by
                intro s hm; subst h; have := List.sizeOf_lt_of_mem hm; simp [o]; omega
              have haux : ∀ (l : List CompiledSchema) (idx : Nat),
                  (∀ s ∈ l, sizeOf s < sizeOf (CompiledSchema.obj o)) →
                  evalPrefixItemsJson l xs idx = evalPrefixItems l ((xs.toList.drop idx).map Value.ofJson) := by
                intro l idx hl
                induction l generalizing idx with
                | nil => simp [evalPrefixItemsJson, evalPrefixItems]
                | cons s rest ihr =>
                  by_cases hi : idx < xs.size
                  · have hli : idx < xs.toList.length := by simpa using hi
                    have hdrop : xs.toList.drop idx = xs[idx] :: xs.toList.drop (idx + 1) := by
                      rw [List.drop_eq_getElem_cons hli]; rfl
                    have hmem : xs[idx] ∈ xs.toList := List.getElem_mem hli
                    rw [evalPrefixItemsJson, hdrop, List.map_cons, evalPrefixItems]
                    simp only [hi, ↓reduceDIte,
                      hsub s xs[idx] (hl s List.mem_cons_self) (hwfArr _ hmem),
                      ihr (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                  · have hge : xs.toList.length ≤ idx := by simp only [Array.length_toList]; omega
                    rw [evalPrefixItemsJson.eq_def, List.drop_of_length_le hge, List.map_nil, evalPrefixItems.eq_def]
                    simp [hi]
              simpa using haux ps 0 hlt
            have hItems : ∀ p, items? = some p →
                evalAllItemsJson p.2 xs p.1 = evalAllItems p.2 ((xs.toList.map Value.ofJson).drop p.1) := by
              intro ⟨startIdx, itS⟩ h
              have hlt : sizeOf itS < sizeOf (CompiledSchema.obj o) := by
                subst h; simp [o]; omega
              have haux : ∀ (rem idx : Nat), xs.size - idx ≤ rem →
                  evalAllItemsJson itS xs idx = evalAllItems itS ((xs.toList.drop idx).map Value.ofJson) := by
                intro rem
                induction rem with
                | zero =>
                  intro idx hle'
                  have hge : ¬(idx < xs.size) := by omega
                  have hgeL : xs.toList.length ≤ idx := by simp only [Array.length_toList]; omega
                  rw [evalAllItemsJson, List.drop_of_length_le hgeL, List.map_nil, evalAllItems]
                  simp only [hge, ↓reduceDIte]
                | succ r ihr =>
                  intro idx hle'
                  by_cases hi : idx < xs.size
                  · have hli : idx < xs.toList.length := by simpa using hi
                    have hdrop : xs.toList.drop idx = xs[idx] :: xs.toList.drop (idx + 1) := by
                      rw [List.drop_eq_getElem_cons hli]; rfl
                    have hmem : xs[idx] ∈ xs.toList := List.getElem_mem hli
                    rw [evalAllItemsJson, hdrop, List.map_cons, evalAllItems]
                    simp only [hi, ↓reduceDIte, hsub itS xs[idx] hlt (hwfArr _ hmem),
                      ihr (idx + 1) (by omega)]
                  · have hge : xs.toList.length ≤ idx := by simp only [Array.length_toList]; omega
                    rw [evalAllItemsJson, List.drop_of_length_le hge, List.map_nil, evalAllItems]
                    simp only [hi, ↓reduceDIte]
              rw [← List.map_drop, haux (xs.size - startIdx) startIdx (Nat.le_refl _)]
            have hCont : ∀ t, contains? = some t →
                evalContainsJson t.1 t.2.1 t.2.2 0 xs 0 =
                  evalContains t.1 t.2.1 t.2.2 0 (xs.toList.map Value.ofJson) := by
              intro ⟨cS, minC, maxC?⟩ h
              have hlt : sizeOf cS < sizeOf (CompiledSchema.obj o) := by
                subst h; simp [o]; omega
              have haux : ∀ (rem idx cnt : Nat), xs.size - idx ≤ rem →
                  evalContainsJson cS minC maxC? cnt xs idx =
                    evalContains cS minC maxC? cnt ((xs.toList.drop idx).map Value.ofJson) := by
                intro rem
                induction rem with
                | zero =>
                  intro idx cnt hle'
                  have hge : ¬(idx < xs.size) := by omega
                  have hgeL : xs.toList.length ≤ idx := by simp only [Array.length_toList]; omega
                  rw [evalContainsJson.eq_def, List.drop_of_length_le hgeL, List.map_nil, evalContains.eq_def]
                  simp only [hge, ↓reduceDIte]
                | succ r ihr =>
                  intro idx cnt hle'
                  by_cases hi : idx < xs.size
                  · have hli : idx < xs.toList.length := by simpa using hi
                    have hdrop : xs.toList.drop idx = xs[idx] :: xs.toList.drop (idx + 1) := by
                      rw [List.drop_eq_getElem_cons hli]; rfl
                    have hmem : xs[idx] ∈ xs.toList := List.getElem_mem hli
                    rw [evalContainsJson.eq_def, hdrop, List.map_cons, evalContains.eq_def]
                    dsimp only
                    simp only [hi, ↓reduceDIte, hsub cS xs[idx] hlt (hwfArr _ hmem)]
                    cases maxC? with
                    | none =>
                      dsimp only
                      cases decide ((bif evalCompiled cS (Value.ofJson xs[idx]) then cnt + 1 else cnt) ≥ minC) with
                      | true => rfl
                      | false => exact ihr (idx + 1) _ (by omega)
                    | some maxC =>
                      dsimp only
                      cases decide ((bif evalCompiled cS (Value.ofJson xs[idx]) then cnt + 1 else cnt) > maxC) with
                      | true => rfl
                      | false => exact ihr (idx + 1) _ (by omega)
                  · have hge : xs.toList.length ≤ idx := by simp only [Array.length_toList]; omega
                    rw [evalContainsJson.eq_def, List.drop_of_length_le hge, List.map_nil, evalContains.eq_def]
                    simp only [hi, ↓reduceDIte]
              simpa using haux xs.size 0 0 (Nat.le_refl _)
            clear o hsub hlt_allOf hlt_anyOf hlt_oneOf hlt_not hlt_if hlt_then hlt_else
            cases checkValidation <;> cases checkApplicator
            · simp
            · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              congr 1
              · congr 1
                · congr 1
                  cases prefixItems? with | none => rfl | some ps => exact hPref ps rfl
                · cases items? with | none => rfl | some p => exact hItems p rfl
              · cases contains? with | none => rfl | some t => exact hCont t rfl
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases (optBool maxItems? (fun k => decide ((xs.toList.map Value.ofJson).length ≤ k)) &&
                     optBool minItems? (fun k => decide ((xs.toList.map Value.ofJson).length ≥ k)) &&
                     (if uniqueItems then Value.allUnique (xs.toList.map Value.ofJson) else true)) with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                congr 1
                · congr 1
                  · congr 1
                    cases prefixItems? with | none => rfl | some ps => exact hPref ps rfl
                  · cases items? with | none => rfl | some p => exact hItems p rfl
                · cases contains? with | none => rfl | some t => exact hCont t rfl
          | obj kvs =>
            have hwfObj : kvs.WF ∧ ∀ e ∈ kvs.inner.inner.toListModel, JsonWF e.2 := by
              rw [JsonWF] at hjwf; exact hjwf
            have hofObj : Value.ofJson (.obj kvs) = .obj (Value.ofJsonTree kvs.inner.inner []) := by
              rw [Value.ofJson]
            rw [hofObj] at hlogic ⊢
            dsimp only
            have hszEq : kvs.size = (Value.ofJsonTree kvs.inner.inner []).length := treeMap_size_eq_length kvs hwfObj.1
            have hreqEq : optBool required? (fun req => checkReqListJson kvs req) =
                optBool required? (fun req => checkReqList (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) req) := by
              cases required? with
              | none => rfl
              | some req =>
                simp only [optBool, checkReqListJson_eq kvs hwfObj.1, checkReqList_eq]
                congr 1; funext rk; rw [lookupFieldAdaptive_eq]
            have hdreqEq : optBool dependentRequired? (fun deps => checkDepReqListJson kvs deps) =
                optBool dependentRequired? (fun deps => checkDepReqList (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) deps) := by
              cases dependentRequired? with
              | none => rfl
              | some deps =>
                simp only [optBool, checkDepReqListJson_eq kvs hwfObj.1, checkDepReqList_eq]
                congr 1; funext ⟨dk, reqs⟩
                rw [lookupFieldAdaptive_eq]
                split
                · congr 1; funext r; rw [lookupFieldAdaptive_eq]
                · rfl
            have hScan :
                evalObjFieldsTreeJson patternProperties additionalProperties? propertyNames? kvs.inner.inner =
                  evalObjFields patternProperties additionalProperties? propertyNames? (Value.ofJsonTree kvs.inner.inner []) := by
              have hltPP : ∀ p ∈ patternProperties, sizeOf p.2 < sizeOf (CompiledSchema.obj o) := by
                intro p hm; rcases p with ⟨r?, ps⟩; have := List.sizeOf_lt_of_mem hm; simp only [Prod.mk.sizeOf_spec] at this; simp [o]; omega
              have hltAdd : ∀ t, additionalProperties? = some t → sizeOf t.2 < sizeOf (CompiledSchema.obj o) := by
                intro t h; subst h; rcases t with ⟨ks, addS⟩; simp [o]; omega
              have hltPn : ∀ pnS, propertyNames? = some pnS → sizeOf pnS < sizeOf (CompiledSchema.obj o) := by
                intro pnS h; subst h; simp [o]; omega
              have hPP : ∀ (l : List (Option Regex.Compiled × CompiledSchema)) (pk : String) (jval : Lean.Json) (m : Bool),
                  (∀ p ∈ l, sizeOf p.2 < sizeOf (CompiledSchema.obj o)) → JsonWF jval →
                  evalPatPropsForFieldJson l pk jval m = evalPatPropsForField l pk (Value.ofJson jval) m := by
                intro l pk jval m hl hjv
                induction l generalizing m with
                | nil => simp [evalPatPropsForFieldJson, evalPatPropsForField]
                | cons p rest ihr =>
                  rcases p with ⟨r?, ps⟩
                  simp only [evalPatPropsForFieldJson, evalPatPropsForField]
                  cases matchCompiledRegex r? pk with
                  | false => exact ihr m (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                  | true =>
                    simp only [Bool.cond_true]
                    rw [hsub ps jval (hl (r?, ps) List.mem_cons_self) hjv]
                    cases evalCompiled ps (Value.ofJson jval) with
                    | false => rfl
                    | true => exact ihr true (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              have htree : ∀ (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)),
                  (∀ e ∈ t.toListModel, JsonWF e.2) →
                  evalObjFieldsTreeJson patternProperties additionalProperties? propertyNames? t =
                    evalObjFields patternProperties additionalProperties? propertyNames?
                      (t.toListModel.map fun e => (e.1, Value.ofJson e.2)) := by
                intro t htwf
                induction t with
                | leaf =>
                  rw [evalObjFieldsTreeJson.eq_def, evalObjFields.eq_def]
                  rfl
                | inner sz pk jval l r ihl ihr =>
                  rw [Std.DTreeMap.Internal.Impl.toListModel_inner] at htwf ⊢
                  simp only [List.map_append, List.map_cons]
                  rw [evalObjFieldsTreeJson.eq_def, evalObjFields_append]
                  dsimp only
                  rw [ihl (fun e hm => htwf e (List.mem_append_left _ hm)),
                      ihr (fun e hm => htwf e (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))]
                  have hjv : JsonWF jval := htwf ⟨pk, jval⟩ (List.mem_append_right _ List.mem_cons_self)
                  have hpnEq : (match propertyNames? with | none => true | some pnS => evalCompiledJson pnS (.str pk)) =
                               (match propertyNames? with | none => true | some pnS => evalCompiled pnS (.str pk)) := by
                    cases hp : propertyNames? with
                    | none => rfl
                    | some pnS =>
                      have := hsub pnS (.str pk) (hltPn pnS hp) (JsonWF_str pk)
                      rwa [Value.ofJson_str] at this
                  have haddEq :
                      (match additionalProperties? with | none => true | some (ps, addS) => bif ps.contains pk then true else evalCompiledJson addS jval) =
                      (match additionalProperties? with | none => true | some (ps, addS) => bif ps.contains pk then true else evalCompiled addS (Value.ofJson jval)) := by
                    cases ha : additionalProperties? with
                    | none => rfl
                    | some p =>
                      rcases p with ⟨ps, addS⟩
                      dsimp only
                      cases ps.contains pk with
                      | true => rfl
                      | false => exact hsub addS jval (hltAdd (ps, addS) ha) hjv
                  have hppSkipJ : (if patternProperties.isEmpty then PatPropRes.noMatch else evalPatPropsForFieldJson patternProperties pk jval false) =
                      evalPatPropsForField patternProperties pk (Value.ofJson jval) false := by
                    cases patternProperties with
                    | nil => rw [evalPatPropsForField.eq_def]; rfl
                    | cons _ _ => exact hPP _ pk jval false hltPP hjv
                  rw [hppSkipJ]
                  cases evalObjFields patternProperties additionalProperties? propertyNames? (l.toListModel.map fun e => (e.1, Value.ofJson e.2)) with
                  | false => simp only [Bool.false_and]
                  | true =>
                    simp only [Bool.true_and]
                    conv => rhs; rw [evalObjFields.eq_def]
                    simp only [evalPatPropsForField_empty_skip]
                    cases hpn : propertyNames? with
                    | none =>
                      dsimp only
                      simp only [Bool.true_and]
                      cases evalPatPropsForField patternProperties pk (Value.ofJson jval) false with
                      | failed => rfl
                      | noMatch =>
                        cases hadd : additionalProperties? with
                        | none => rfl
                        | some pa =>
                          dsimp only
                          simp only [hadd] at haddEq
                          simp only [haddEq]
                      | matched => rfl
                    | some pnS =>
                      dsimp only
                      simp only [hpn] at hpnEq
                      rw [hpnEq]
                      cases evalCompiled pnS (.str pk) with
                      | false => simp only [Bool.false_and]
                      | true =>
                        simp only [Bool.true_and]
                        cases evalPatPropsForField patternProperties pk (Value.ofJson jval) false with
                        | failed => rfl
                        | noMatch =>
                          cases hadd : additionalProperties? with
                          | none => rfl
                          | some pa =>
                            dsimp only
                            simp only [hadd] at haddEq
                            simp only [haddEq]
                        | matched => rfl
              simpa [Value.ofJsonTree_eq_map_toListModel] using htree kvs.inner.inner hwfObj.2
            have hDep : ∀ deps, dependentSchemas? = some deps →
                evalDepSchemasJson deps (.obj kvs) kvs =
                  evalDepSchemas deps (.obj (Value.ofJsonTree kvs.inner.inner [])) (Value.ofJsonTree kvs.inner.inner [])
                    (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) := by
              intro deps h
              have hlt : ∀ p ∈ deps, sizeOf p.2 < sizeOf (CompiledSchema.obj o) := by
                intro p hm; subst h; rcases p with ⟨dk, ds⟩; have := List.sizeOf_lt_of_mem hm; simp only [Prod.mk.sizeOf_spec] at this; simp [o]; omega
              have haux : ∀ (l : List (String × CompiledSchema)),
                  (∀ p ∈ l, sizeOf p.2 < sizeOf (CompiledSchema.obj o)) →
                  evalDepSchemasJson l (.obj kvs) kvs =
                    evalDepSchemas l (.obj (Value.ofJsonTree kvs.inner.inner [])) (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) := by
                intro l hl
                induction l with
                | nil => simp [evalDepSchemasJson, evalDepSchemas]
                | cons p rest ihr =>
                  rcases p with ⟨dk, ds⟩
                  simp only [evalDepSchemasJson, evalDepSchemas, hasFieldAdaptive_eq,
                    treeMap_contains_eq_isSome_get? kvs hwfObj.1]
                  rw [← treeMap_get?_eq_lookupField kvs hwfObj.1 dk, Option.isSome_map]
                  have hds : evalCompiledJson ds (.obj kvs) = evalCompiled ds (.obj (Value.ofJsonTree kvs.inner.inner [])) := by
                    have := hsub ds (.obj kvs) (hl (dk, ds) List.mem_cons_self) hjwf
                    rwa [hofObj] at this
                  rw [hds, ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
              exact haux deps hlt
            have hProp : ∀ props, properties? = some props →
                evalPropsJson props kvs =
                  evalProps props (Value.ofJsonTree kvs.inner.inner [])
                    (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) := by
              intro props h
              have hlt : ∀ p ∈ props, sizeOf p.2 < sizeOf (CompiledSchema.obj o) := by
                intro p hm; subst h; rcases p with ⟨pk, ps⟩; have := List.sizeOf_lt_of_mem hm; simp only [Prod.mk.sizeOf_spec] at this; simp [o]; omega
              have haux : ∀ (l : List (String × CompiledSchema)),
                  (∀ p ∈ l, sizeOf p.2 < sizeOf (CompiledSchema.obj o)) →
                  evalPropsJson l kvs =
                    evalProps l (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) := by
                intro l hl
                induction l with
                | nil => simp [evalPropsJson, evalProps]
                | cons p rest ihr =>
                  rcases p with ⟨pk, ps⟩
                  simp only [evalPropsJson, evalProps, lookupFieldAdaptive_eq]
                  rw [← treeMap_get?_eq_lookupField kvs hwfObj.1 pk]
                  rw [ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                  congr 1
                  cases hg : kvs.get? pk with
                  | none => rfl
                  | some jval =>
                    simp only [Option.map_some]
                    exact hsub ps jval (hl (pk, ps) List.mem_cons_self) (treeMap_get?_wf kvs hjwf pk jval hg)
              exact haux props hlt
            clear o hsub hlt_allOf hlt_anyOf hlt_oneOf hlt_not hlt_if hlt_then hlt_else
            cases checkValidation with
            | false =>
              simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
              cases checkApplicator with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hlogic, hScan]
                congr 1
                congr 1
                · congr 1
                  cases dependentSchemas? with | none => rfl | some deps => exact hDep deps rfl
                · cases properties? with | none => rfl | some props => exact hProp props rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hszEq, hreqEq, hdreqEq]
              cases (optBool maxProperties? (fun k => decide ((Value.ofJsonTree kvs.inner.inner []).length ≤ k)) &&
                     optBool minProperties? (fun k => decide ((Value.ofJsonTree kvs.inner.inner []).length ≥ k))) with
              | false => rfl
              | true =>
                simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases (optBool required? (fun req => checkReqList (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) req) &&
                       optBool dependentRequired? (fun deps => checkDepReqList (Value.ofJsonTree kvs.inner.inner []) (if needsFieldLookup && (Value.ofJsonTree kvs.inner.inner []).length > 4 then some (Value.buildFirstFieldMap (Value.ofJsonTree kvs.inner.inner [])) else none) deps)) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases checkApplicator with
                  | false => rfl
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hlogic, hScan]
                    congr 1
                    congr 1
                    · congr 1
                      cases dependentSchemas? with | none => rfl | some deps => exact hDep deps rfl
                    · cases properties? with | none => rfl | some props => exact hProp props rfl
  exact hstrong (sizeOf cs) cs j (Nat.le_refl _) hwf

/-! ### 9. Compiler (`compileNode`, Compact Leaf Specialization & `compilePure`) -/

/-- Emit a specialized compact leaf (`typeOnly`, `numCheck`, `strCheck`) whenever an object schema
has no applicators, no `enum`/`const`, and only type/numeric/string constraints; otherwise `.obj`. -/
def specializeCompiledObj (co : CompiledObj CompiledSchema) : CompiledSchema :=
  let noApplicators :=
    !co.checkApplicator ||
    (co.allOf?.isNone && co.anyOf?.isNone && co.oneOf?.isNone && co.not?.isNone &&
     co.ifThenElse?.isNone && co.prefixItems?.isNone && co.items?.isNone && co.contains?.isNone &&
     co.dependentSchemas?.isNone && co.properties?.isNone && !co.hasObjFieldScan)
  let noArrObjVal :=
    co.maxItems?.isNone && co.minItems?.isNone && !co.uniqueItems &&
    co.maxProperties?.isNone && co.minProperties?.isNone &&
    co.required?.isNone && co.dependentRequired?.isNone
  let noNumVal :=
    co.multipleOf?.isNone && co.maximum?.isNone && co.exclusiveMaximum?.isNone &&
    co.minimum?.isNone && co.exclusiveMinimum?.isNone
  let noStrVal :=
    co.minLength?.isNone && co.maxLength?.isNone && co.pattern?.isNone
  if !co.checkValidation && noApplicators then
    .bool true
  else if co.checkValidation && noApplicators && co.enum?.isNone && co.const?.isNone && noArrObjVal then
    if noNumVal && noStrVal then
      if co.hasTypeCheck then .typeOnly co.typeMask else .bool true
    else if noStrVal then
      .numCheck co.hasTypeCheck co.typeMask co.multipleOf? co.maximum? co.exclusiveMaximum? co.minimum? co.exclusiveMinimum?
    else if noNumVal then
      .strCheck co.hasTypeCheck co.typeMask co.minLength? co.maxLength? co.pattern?
    else
      .obj co
  else
    .obj co

private theorem specializeCompiledObj_eval_eq (co : CompiledObj CompiledSchema) (v : Value) :
    evalCompiled (specializeCompiledObj co) v = evalCompiled (.obj co) v := by
  cases co with
  | mk checkValidation checkApplicator hasTypeCheck typeMask enum? const?
       multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum?
       minLength? maxLength? pattern? maxItems? minItems? uniqueItems
       maxProperties? minProperties? required? dependentRequired?
       allOf? anyOf? oneOf? not? ifThenElse?
       prefixItems? items? contains?
       dependentSchemas? properties? patternProperties additionalProperties? propertyNames?
       needsFieldLookup hasObjFieldScan =>
  unfold specializeCompiledObj
  dsimp only
  split
  · rename_i hnv
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hnv
    rcases hnv with ⟨hcv, hca⟩
    rw [evalCompiled.eq_def, evalCompiled.eq_def]
    rcases hca with hca | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    · cases v <;> simp [hcv, hca]
    · cases checkApplicator with
      | false => cases v <;> simp [hcv]
      | true =>
        cases v <;>
          simp [hcv, evalLogicalObj_eq, optBool, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · split
    · rename_i hcv
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hcv
      rcases hcv with ⟨⟨⟨⟨hv, hna⟩, henum⟩, hconst⟩, ⟨⟨⟨⟨⟨⟨hmi, hmn⟩, hu⟩, hmp⟩, hmnp⟩, hreq⟩, hdreq⟩⟩
      have hbody : ∀ (w : Value),
          evalCompiled (.obj ⟨checkValidation, checkApplicator, hasTypeCheck, typeMask, enum?, const?,
            multipleOf?, maximum?, exclusiveMaximum?, minimum?, exclusiveMinimum?,
            minLength?, maxLength?, pattern?, maxItems?, minItems?, uniqueItems,
            maxProperties?, minProperties?, required?, dependentRequired?,
            allOf?, anyOf?, oneOf?, not?, ifThenElse?,
            prefixItems?, items?, contains?,
            dependentSchemas?, properties?, patternProperties, additionalProperties?, propertyNames?,
            needsFieldLookup, hasObjFieldScan⟩) w =
            ((if hasTypeCheck then checkTypeMask typeMask w else true) &&
             match w with
             | .num n => checkNumBounds multipleOf? maximum? exclusiveMaximum? minimum? exclusiveMinimum? n
             | .str s => checkStrChecks minLength? maxLength? pattern? s
             | _ => true) := by
        intro w
        rw [evalCompiled.eq_def]
        rcases hna with hca | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
        · cases w <;>
            simp [hv, hca, henum, hconst, hmi, hmn, hu, hmp, hmnp, hreq, hdreq, optBool]
        · cases checkApplicator with
          | false =>
            cases w <;>
              simp [hv, henum, hconst, hmi, hmn, hu, hmp, hmnp, hreq, hdreq, optBool]
          | true =>
            cases w <;>
              simp [hv, henum, hconst, hmi, hmn, hu, hmp, hmnp, hreq, hdreq, optBool,
                evalLogicalObj_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      split
      · rename_i hns
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hns
        rcases hns with ⟨⟨⟨⟨⟨hmul, hmax⟩, hemax⟩, hmin⟩, hemin⟩, ⟨⟨hminL, hmaxL⟩, hpat⟩⟩
        rw [hbody]
        cases v <;>
          simp [checkNumBounds, checkStrChecks, checkStrLenBounds, optBool,
            hmul, hmax, hemax, hmin, hemin, hminL, hmaxL, hpat] <;>
          cases hasTypeCheck <;> simp [evalCompiled.eq_def]
      · split
        · rename_i hstr
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hstr
          rcases hstr with ⟨⟨hminL, hmaxL⟩, hpat⟩
          rw [hbody, evalCompiled.eq_def]
          cases v <;>
            simp [checkStrChecks, checkStrLenBounds, optBool, hminL, hmaxL, hpat] <;>
            cases hasTypeCheck <;> cases checkTypeMask typeMask _ <;> simp
        · split
          · rename_i hnum
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hnum
            rcases hnum with ⟨⟨⟨⟨hmul, hmax⟩, hemax⟩, hmin⟩, hemin⟩
            rw [hbody, evalCompiled.eq_def]
            cases v <;>
              simp [checkNumBounds, optBool, hmul, hmax, hemax, hmin, hemin] <;>
              cases hasTypeCheck <;> cases checkTypeMask typeMask _ <;> simp
          · rfl
    · rfl

private theorem opt_map_getD_nil {α β : Type} (o : Option (List α)) (f : α → β) :
    (o.map (List.map f)).getD [] = (o.getD []).map f := by
  cases o <;> rfl

/-- Compile a `Schema` into `CompiledSchema` (pre-compiling regexes, bitmasks, tag-partitioned
enums, HashSets, start indices, and specialized compact leaf nodes). -/
def compileNode (vocabs : Vocabularies) : Schema → CompiledSchema
  | .bool b => .bool b
  | .obj o =>
    let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
    let patProps :=
      (optMapH o.patternProperties fun ps h =>
        listMapH ps fun p hm => have := obj_size_patProps_lt h hm; (compileRegex p.1, compileNode vocabs p.2)).getD []
    let addProps? :=
      optMapH o.additionalProperties fun addS h =>
        have := obj_size_addProps_lt h
        (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS)
    let propNames? :=
      optMapH o.propertyNames fun pnS h =>
        have := obj_size_propNames_lt h; compileNode vocabs pnS
    let co : CompiledObj CompiledSchema := {
      checkValidation := vocabs.validation
      checkApplicator := vocabs.applicator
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
      allOf? := optMapH o.allOf fun ss h =>
        listMapH ss fun sub hm => have := obj_size_allOf_lt h hm; compileNode vocabs sub
      anyOf? := optMapH o.anyOf fun ss h =>
        listMapH ss fun sub hm => have := obj_size_anyOf_lt h hm; compileNode vocabs sub
      oneOf? := optMapH o.oneOf fun ss h =>
        listMapH ss fun sub hm => have := obj_size_oneOf_lt h hm; compileNode vocabs sub
      not? := optMapH o.«not» fun sub h => have := obj_size_not_lt h; compileNode vocabs sub
      ifThenElse? := optMapH o.«if» fun ifS h =>
        have := obj_size_if_lt h
        (compileNode vocabs ifS,
         optMapH o.«then» (fun t ht => have := obj_size_then_lt ht; compileNode vocabs t),
         optMapH o.«else» (fun e he => have := obj_size_else_lt he; compileNode vocabs e))
      prefixItems? := optMapH o.prefixItems fun ss h =>
        listMapH ss fun sub hm => have := obj_size_prefix_lt h hm; compileNode vocabs sub
      items? := optMapH o.items fun itS h =>
        have := obj_size_items_lt h; (startIdx, compileNode vocabs itS)
      contains? := optMapH o.contains fun cS h =>
        have := obj_size_contains_lt h
        (compileNode vocabs cS,
          if vocabs.validation then o.minContains.getD 1 else 1,
          if vocabs.validation then o.maxContains else none)
      dependentSchemas? := optMapH o.dependentSchemas fun ps h =>
        listMapH ps fun p hm => have := obj_size_dep_lt h hm; (p.1, compileNode vocabs p.2)
      properties? := optMapH o.properties fun ps h =>
        listMapH ps fun p hm => have := obj_size_props_lt h hm; (p.1, compileNode vocabs p.2)
      patternProperties := patProps
      additionalProperties? := addProps?
      propertyNames? := propNames?
      needsFieldLookup :=
        o.required.isSome || o.dependentRequired.isSome ||
        o.dependentSchemas.isSome || o.properties.isSome
      hasObjFieldScan := !patProps.isEmpty || addProps?.isSome || propNames?.isSome
    }
    specializeCompiledObj co
termination_by s => s.size

/-- Apply `simplifyForCompile` when both `validation` and `applicator` vocabularies are active. -/
def maybeSimplifyForCompile (vocabs : Vocabularies) (s : Schema) : Schema :=
  if vocabs.validation && vocabs.applicator then simplifyForCompile s else s

/-- Full verified pure compiler: simplifies via `simplifyForCompile` when `validation && applicator`
are active, then compiles to `CompiledSchema`. -/
def compilePure (vocabs : Vocabularies) (s : Schema) : CompiledSchema :=
  compileNode vocabs (maybeSimplifyForCompile vocabs s)

/-! ### 10. Master Compiler Equivalence Proofs -/

private theorem prefixItemsCompiled_map {g : Schema → CompiledSchema}
    {evalC : CompiledSchema → Value → Bool} {evalS : Schema → Value → Bool}
    (ps : List Schema) (xs : List Value)
    (heq : ∀ s ∈ ps, ∀ x, evalC (g s) x = evalS s x) :
    prefixItemsCompiled evalC (ps.map g) xs = prefixItemsFast evalS ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    cases xs with
    | nil => rfl
    | cons x rxs =>
      simp only [List.map_cons, prefixItemsCompiled, prefixItemsFast]
      rw [heq p List.mem_cons_self x, ih rxs (fun s hs => heq s (List.mem_cons_of_mem _ hs))]

private theorem list_all_map_eq' {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.all_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem list_any_map_eq' {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.any_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem list_countP_map_eq' {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.countP_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem patProps_any_eq (vocabs : Vocabularies) (patProps : List (String × Schema)) (k : String) :
    (patProps.map fun p => (compileRegex p.1, compileNode vocabs p.2)).any
      (fun p => matchCompiledRegex p.1 k) = patProps.any (fun p => Regex.test p.1 k) := by
  induction patProps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.any_cons, matchCompiledRegex_eq_test, ih]

private theorem evalFastNoAnnot_obj_unfold_opt (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v =
      (evalValidationFast vocabs o v &&
       if !vocabs.applicator then true
       else
         optBool o.allOf (fun subs => subs.all (evalFastNoAnnot vocabs · v)) &&
         optBool o.anyOf (fun subs => subs.any (evalFastNoAnnot vocabs · v)) &&
         optBool o.oneOf (fun subs => subs.countP (evalFastNoAnnot vocabs · v) == 1) &&
         optBool o.«not» (fun sub => !(evalFastNoAnnot vocabs sub v)) &&
         optBool o.«if» (fun ifS =>
           if evalFastNoAnnot vocabs ifS v then optBool o.«then» (evalFastNoAnnot vocabs · v)
           else optBool o.«else» (evalFastNoAnnot vocabs · v)) &&
         match v with
         | .arr xs =>
           optBool o.prefixItems (prefixItemsFast (evalFastNoAnnot vocabs) · xs) &&
           optBool o.items (fun itS => (xs.drop (match o.prefixItems with | some ps => ps.length | none => 0)).all (evalFastNoAnnot vocabs itS)) &&
           optBool o.contains (fun cS =>
             let c := xs.countP (evalFastNoAnnot vocabs cS)
             decide (c ≥ if vocabs.validation then o.minContains.getD 1 else 1) &&
             optBool (if vocabs.validation then o.maxContains else none) (fun maxC => decide (c ≤ maxC)))
         | .obj fs =>
           optBool o.dependentSchemas (fun deps => deps.all fun (p, sub) => if (Value.lookupField fs p).isSome then evalFastNoAnnot vocabs sub (.obj fs) else true) &&
           optBool o.properties (fun props => props.all fun (k, sub) => match Value.lookupField fs k with | none => true | some val => evalFastNoAnnot vocabs sub val) &&
           optBool o.patternProperties (fun patProps => patProps.all fun (pat, sub) => fs.all fun (k, val) => if Regex.test pat k then evalFastNoAnnot vocabs sub val else true) &&
           optBool o.additionalProperties (fun addS =>
             fs.all fun (k, val) =>
               if (o.properties.getD []).any (fun (pk, _) => pk == k) ||
                  (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) then true
               else evalFastNoAnnot vocabs addS val) &&
           optBool o.propertyNames (fun pnS => fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k))
         | _ => true) := by
  rw [evalFastNoAnnot_obj_unfold]
  have hand : ∀ {a b c d : Bool}, a = b → c = d → (a && c) = (b && d) := fun h1 h2 => by rw [h1, h2]
  apply hand rfl
  cases ha : vocabs.applicator with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply hand
    · apply hand
      · apply hand
        · apply hand
          · apply hand
            · cases o.allOf <;> rfl
            · cases o.anyOf <;> rfl
          · cases o.oneOf <;> rfl
        · cases o.«not» <;> rfl
      · cases o.«if» with
        | none => rfl
        | some ifS =>
          simp only [optBool]
          cases evalFastNoAnnot vocabs ifS v with
          | true => cases o.«then» <;> rfl
          | false => cases o.«else» <;> rfl
    · cases v with
      | null | bool _ | num _ | str _ => rfl
      | arr xs =>
        apply hand
        · apply hand
          · cases o.prefixItems <;> rfl
          · cases o.items <;> rfl
        · cases o.contains with
          | none => rfl
          | some cS =>
            simp only [optBool]
            cases vocabs.validation with
            | false => rfl
            | true => cases o.maxContains <;> rfl
      | obj fs =>
        apply hand
        · apply hand
          · apply hand
            · apply hand
              · cases o.dependentSchemas <;> rfl
              · cases o.properties <;> rfl
            · cases o.patternProperties <;> rfl
          · cases o.additionalProperties <;> rfl
        · cases o.propertyNames <;> rfl

theorem evalCompiled_compileNode_eq (vocabs : Vocabularies) (s : Schema) (v : Value) :
    evalCompiled (compileNode vocabs s) v = evalFastNoAnnot vocabs s v := by
  have hstrong : ∀ (n : Nat) (s : Schema) (v : Value), s.size ≤ n →
      evalCompiled (compileNode vocabs s) v = evalFastNoAnnot vocabs s v := by
    intro n
    induction n with
    | zero => intro s _ hle; have := Schema.size_pos s; omega
    | succ k ih =>
      intro s v hle
      cases s with
      | bool b =>
        rw [compileNode.eq_def, evalCompiled.eq_def, evalFastNoAnnot.eq_def]
      | obj o =>
        have hsub : ∀ (sub : Schema) (w : Value), sub.size < (Schema.obj o).size →
            evalCompiled (compileNode vocabs sub) w = evalFastNoAnnot vocabs sub w :=
          fun sub w hlt => ih sub w (by omega)
        rw [compileNode.eq_def, specializeCompiledObj_eval_eq, evalCompiled.eq_def, evalFastNoAnnot_obj_unfold_opt]
        dsimp only
        simp only [optMapH_eq, listMapH_eq, opt_map_getD_nil]
        have hif : ∀ (a b : Bool), (if !a then false else b) = (a && b) := fun a b => by cases a <;> simp
        have hand : ∀ {a b c d : Bool}, a = b → c = d → (a && c) = (b && d) := fun h1 h2 => by rw [h1, h2]
        -- Universal validation equality
        have huniv :
            ((if o.«type».isSome then checkTypeMask (match o.«type» with | none => allTypesMask | some ts => compileTypeMask ts) v else true) &&
             optBool (o.«enum».map compileEnum) (fun ce => checkCompiledEnum ce v) &&
             optBool o.«const» (fun c => checkConstB c v)) =
            (optBool o.«type» (checkTypeB · v) &&
             optBool o.«enum» (checkEnumB · v) &&
             optBool o.«const» (checkConstB · v)) := by
          apply hand
          · apply hand
            · cases o.«type» with
              | none => rfl
              | some ts => simp [optBool, checkTypeMask_compileTypeMask]
            · cases o.«enum» with
              | none => rfl
              | some es => simp [optBool, checkCompiledEnum_compileEnum]
          · rfl
        -- Logical applicators equality (using `optBool` everywhere — zero matcher mismatch)
        have hlogic :
            evalLogicalObj
              (o.allOf.map (List.map (compileNode vocabs)))
              (o.anyOf.map (List.map (compileNode vocabs)))
              (o.oneOf.map (List.map (compileNode vocabs)))
              (o.«not».map (compileNode vocabs))
              (o.«if».map fun ifS =>
                (compileNode vocabs ifS, o.«then».map (compileNode vocabs), o.«else».map (compileNode vocabs)))
              v =
            (optBool o.allOf (fun subs => subs.all (evalFastNoAnnot vocabs · v)) &&
             optBool o.anyOf (fun subs => subs.any (evalFastNoAnnot vocabs · v)) &&
             optBool o.oneOf (fun subs => subs.countP (evalFastNoAnnot vocabs · v) == 1) &&
             optBool o.«not» (fun sub => !(evalFastNoAnnot vocabs sub v)) &&
             optBool o.«if» (fun ifS =>
               if evalFastNoAnnot vocabs ifS v then optBool o.«then» (evalFastNoAnnot vocabs · v)
               else optBool o.«else» (evalFastNoAnnot vocabs · v))) := by
          rw [evalLogicalObj_eq]
          apply hand
          · apply hand
            · apply hand
              · apply hand
                · cases h : o.allOf with
                  | none => rfl
                  | some subs =>
                    exact list_all_map_eq' subs (compileNode vocabs) _ _ fun sub hm => hsub sub v (obj_size_allOf_lt h hm)
                · cases h : o.anyOf with
                  | none => rfl
                  | some subs =>
                    exact list_any_map_eq' subs (compileNode vocabs) _ _ fun sub hm => hsub sub v (obj_size_anyOf_lt h hm)
              · cases h : o.oneOf with
                | none => rfl
                | some subs =>
                  simp only [Option.map, optBool]
                  rw [list_countP_map_eq' subs (compileNode vocabs) _ _ fun sub hm => hsub sub v (obj_size_oneOf_lt h hm)]
            · cases h : o.«not» with
              | none => rfl
              | some sub =>
                simp only [Option.map, optBool]; rw [hsub sub v (obj_size_not_lt h)]
          · cases hi : o.«if» with
            | none => rfl
            | some ifS =>
              simp only [Option.map, optBool]
              rw [hsub ifS v (obj_size_if_lt hi)]
              cases evalFastNoAnnot vocabs ifS v with
              | true =>
                simp only [↓reduceIte]
                cases ht : o.«then» with
                | none => rfl
                | some s => exact hsub s v (obj_size_then_lt ht)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases he : o.«else» with
                | none => rfl
                | some s => exact hsub s v (obj_size_else_lt he)
        have hArrApp : ∀ (xs : List Value),
            ((match o.prefixItems.map (List.map (compileNode vocabs)) with | none => true | some ps => evalPrefixItems ps xs) &&
             (match o.items.map fun itS => (match o.prefixItems with | some ps => ps.length | none => 0, compileNode vocabs itS) with
                | none => true
                | some (startIdx, itS) => evalAllItems itS (xs.drop startIdx)) &&
             (match o.contains.map fun cS => (compileNode vocabs cS, if vocabs.validation then o.minContains.getD 1 else 1, if vocabs.validation then o.maxContains else none) with
                | none => true
                | some (cS, minC, maxC?) => evalContains cS minC maxC? 0 xs)) =
            (optBool o.prefixItems (prefixItemsFast (evalFastNoAnnot vocabs) · xs) &&
             optBool o.items (fun itS => (xs.drop (match o.prefixItems with | some ps => ps.length | none => 0)).all (evalFastNoAnnot vocabs itS)) &&
             optBool o.contains (fun cS =>
               let c := xs.countP (evalFastNoAnnot vocabs cS)
               decide (c ≥ if vocabs.validation then o.minContains.getD 1 else 1) &&
               optBool (if vocabs.validation then o.maxContains else none) (fun maxC => decide (c ≤ maxC)))) := by
          intro xs
          apply hand
          · apply hand
            · cases h : o.prefixItems with
              | none => rfl
              | some ps =>
                simp only [Option.map_some, optBool, evalPrefixItems_eq]
                exact prefixItemsCompiled_map ps xs fun sub hm x => hsub sub x (obj_size_prefix_lt h hm)
            · cases h : o.items with
              | none => rfl
              | some itS =>
                simp only [Option.map_some, optBool, evalAllItems_eq]
                congr 1; funext x; exact hsub itS x (obj_size_items_lt h)
          · cases h : o.contains with
            | none => rfl
            | some cS =>
              simp only [Option.map_some, optBool, evalContains_eq, Nat.zero_add]
              have hfn : evalCompiled (compileNode vocabs cS) = evalFastNoAnnot vocabs cS :=
                funext fun x => hsub cS x (obj_size_contains_lt h)
              rw [hfn]
              cases vocabs.validation with
              | false => rfl
              | true => cases o.maxContains <;> rfl
        have hObjApp : ∀ (fs : List (String × Value)),
            ((match o.dependentSchemas.map (List.map fun p => (p.1, compileNode vocabs p.2)) with
                | none => true
                | some deps => evalDepSchemas deps (.obj fs) fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none)) &&
             (match o.properties.map (List.map fun p => (p.1, compileNode vocabs p.2)) with
                | none => true
                | some props => evalProps props fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none)) &&
             (if !((o.patternProperties.getD []).map fun p => (compileRegex p.1, compileNode vocabs p.2)).isEmpty ||
                  (o.additionalProperties.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS)).isSome ||
                  (o.propertyNames.map (compileNode vocabs)).isSome then
                evalObjFields
                  ((o.patternProperties.getD []).map fun p => (compileRegex p.1, compileNode vocabs p.2))
                  (o.additionalProperties.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS))
                  (o.propertyNames.map (compileNode vocabs)) fs
              else true)) =
            (optBool o.dependentSchemas (fun deps => deps.all fun (p, sub) => if (Value.lookupField fs p).isSome then evalFastNoAnnot vocabs sub (.obj fs) else true) &&
             optBool o.properties (fun props => props.all fun (k, sub) => match Value.lookupField fs k with | none => true | some val => evalFastNoAnnot vocabs sub val) &&
             optBool o.patternProperties (fun patProps => patProps.all fun (pat, sub) => fs.all fun (k, val) => if Regex.test pat k then evalFastNoAnnot vocabs sub val else true) &&
             optBool o.additionalProperties (fun addS =>
               fs.all fun (k, val) =>
                 if (o.properties.getD []).any (fun (pk, _) => pk == k) ||
                    (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) then true
                 else evalFastNoAnnot vocabs addS val) &&
             optBool o.propertyNames (fun pnS => fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k))) := by
          intro fs
          have hDep :
              (match o.dependentSchemas.map (List.map fun p => (p.1, compileNode vocabs p.2)) with
                | none => true
                | some deps => evalDepSchemas deps (.obj fs) fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none)) =
              optBool o.dependentSchemas (fun deps => deps.all fun (p, sub) => if (Value.lookupField fs p).isSome then evalFastNoAnnot vocabs sub (.obj fs) else true) := by
            cases h : o.dependentSchemas with
            | none => rfl
            | some deps =>
              simp only [Option.map_some, optBool, evalDepSchemas_eq, lookupFieldAdaptive_eq]
              exact list_all_map_eq' deps (fun p => (p.1, compileNode vocabs p.2)) _ _ fun ⟨p, sub⟩ hm => by
                dsimp only; split
                · exact hsub sub (.obj fs) (obj_size_dep_lt h hm)
                · rfl
          have hProp :
              (match o.properties.map (List.map fun p => (p.1, compileNode vocabs p.2)) with
                | none => true
                | some props => evalProps props fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none)) =
              optBool o.properties (fun props => props.all fun (k, sub) => match Value.lookupField fs k with | none => true | some val => evalFastNoAnnot vocabs sub val) := by
            cases h : o.properties with
            | none => rfl
            | some props =>
              simp only [Option.map_some, optBool, evalProps_eq, lookupFieldAdaptive_eq]
              exact list_all_map_eq' props (fun p => (p.1, compileNode vocabs p.2)) _ _ fun ⟨pk, sub⟩ hm => by
                dsimp only
                cases Value.lookupField fs pk with
                | none => rfl
                | some val => exact hsub sub val (obj_size_props_lt h hm)
          have hScan :
              (if !((o.patternProperties.getD []).map fun p => (compileRegex p.1, compileNode vocabs p.2)).isEmpty ||
                  (o.additionalProperties.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS)).isSome ||
                  (o.propertyNames.map (compileNode vocabs)).isSome then
                evalObjFields
                  ((o.patternProperties.getD []).map fun p => (compileRegex p.1, compileNode vocabs p.2))
                  (o.additionalProperties.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS))
                  (o.propertyNames.map (compileNode vocabs)) fs
              else true) =
              (optBool o.patternProperties (fun patProps => patProps.all fun (pat, sub) => fs.all fun (k, val) => if Regex.test pat k then evalFastNoAnnot vocabs sub val else true) &&
               optBool o.additionalProperties (fun addS =>
                 fs.all fun (k, val) =>
                   if (o.properties.getD []).any (fun (pk, _) => pk == k) ||
                      (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) then true
                   else evalFastNoAnnot vocabs addS val) &&
               optBool o.propertyNames (fun pnS => fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k))) := by
            have hbody :
                evalObjFields
                  ((o.patternProperties.getD []).map fun p => (compileRegex p.1, compileNode vocabs p.2))
                  (o.additionalProperties.map fun addS => (buildKeySet ((o.properties.getD []).map Prod.fst), compileNode vocabs addS))
                  (o.propertyNames.map (compileNode vocabs)) fs =
                (optBool o.patternProperties (fun patProps => patProps.all fun (pat, sub) => fs.all fun (k, val) => if Regex.test pat k then evalFastNoAnnot vocabs sub val else true) &&
                 optBool o.additionalProperties (fun addS =>
                   fs.all fun (k, val) =>
                     if (o.properties.getD []).any (fun (pk, _) => pk == k) ||
                        (o.patternProperties.getD []).any (fun (pat, _) => Regex.test pat k) then true
                     else evalFastNoAnnot vocabs addS val) &&
                 optBool o.propertyNames (fun pnS => fs.all fun (k, _) => evalFastNoAnnot vocabs pnS (.str k))) := by
              rw [evalObjFields_eq]
              apply hand
              · apply hand
                · cases h : o.patternProperties with
                  | none => rfl
                  | some patProps =>
                    simp only [Option.getD_some, optBool]
                    exact list_all_map_eq' patProps (fun p => (compileRegex p.1, compileNode vocabs p.2)) _ _ fun ⟨pat, sub⟩ hm => by
                      dsimp only; congr 1; funext ⟨pk, val⟩
                      rw [matchCompiledRegex_eq_test]
                      split
                      · exact hsub sub val (obj_size_patProps_lt h hm)
                      · rfl
                · cases h : o.additionalProperties with
                  | none => rfl
                  | some addS =>
                    simp only [Option.map_some, optBool]
                    congr 1; funext ⟨pk, val⟩
                    rw [buildKeySet_map_fst_eq, patProps_any_eq]
                    split
                    · rfl
                    · exact hsub addS val (obj_size_addProps_lt h)
              · cases h : o.propertyNames with
                | none => rfl
                | some pnS =>
                  simp only [Option.map_some, optBool]
                  congr 1; funext ⟨pk, _⟩; exact hsub pnS (.str pk) (obj_size_propNames_lt h)
            split
            · exact hbody
            · rename_i hno
              have hppNil : o.patternProperties.getD [] = [] := by
                cases h1 : (o.patternProperties.getD []).map (fun p => (compileRegex p.1, compileNode vocabs p.2)) with
                | nil => exact List.map_eq_nil_iff.mp h1
                | cons _ _ => simp [h1] at hno
              have haddN : o.additionalProperties = none := by
                cases ha' : o.additionalProperties with
                | none => rfl
                | some _ => simp [ha'] at hno
              have hpnN : o.propertyNames = none := by
                cases hp' : o.propertyNames with
                | none => rfl
                | some _ => simp [hp'] at hno
              rw [← hbody, evalObjFields_eq, hppNil, haddN, hpnN]
              rfl
          rw [hDep, hProp, hScan]
          simp only [Bool.and_assoc]
        rw [huniv]
        unfold evalValidationFast
        cases hv : vocabs.validation <;> cases ha : vocabs.applicator
        · cases v <;> simp
        · cases v with
          | null | bool _ | num _ | str _ =>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
              Bool.and_true, hlogic]
          | arr xs =>
            have hA := hArrApp xs
            simp only [hv, Bool.false_eq_true, ↓reduceIte] at hA
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hlogic]
            simp only [Bool.and_assoc] at hA ⊢
            rw [hA]
          | obj fs =>
            have hO := hObjApp fs
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hlogic]
            simp only [Bool.and_assoc] at hO ⊢
            rw [hO]
        · -- validation = true, applicator = false
          simp only [Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte, Bool.and_true, hif]
          cases v with
          | null | bool _ => simp
          | num n => simp [checkNumBounds, Bool.and_assoc]
          | str s =>
            dsimp only
            simp only [checkStrChecks, checkStrLenBounds_eq]
            congr 1; congr 1
            cases o.pattern with
            | none => rfl
            | some pat => simp [optBool, matchCompiledRegex_eq_test]
          | arr xs =>
            dsimp only
            congr 1; congr 1
            cases o.uniqueItems with
            | none => rfl
            | some u => cases u <;> simp [optBool, Value.allUniqueFast_eq_allUnique]
          | obj fs =>
            dsimp only
            have hReqEq :
                optBool o.required (fun req => checkReqList fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none) req) =
                optBool o.required (fun req => req.all fun k => (Value.lookupField fs k).isSome) := by
              cases o.required with
              | none => rfl
              | some req =>
                simp only [optBool, checkReqList_eq]
                congr 1; funext rk; rw [lookupFieldAdaptive_eq]
            have hDReqEq :
                optBool o.dependentRequired (fun deps => checkDepReqList fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none) deps) =
                optBool o.dependentRequired (fun deps => deps.all fun (k, reqs) => if (Value.lookupField fs k).isSome then reqs.all fun r => (Value.lookupField fs r).isSome else true) := by
              cases o.dependentRequired with
              | none => rfl
              | some deps =>
                simp only [optBool, checkDepReqList_eq]
                congr 1; funext ⟨dk, reqs⟩
                rw [lookupFieldAdaptive_eq]
                split
                · congr 1; funext r; rw [lookupFieldAdaptive_eq]
                · rfl
            rw [hReqEq, hDReqEq]
            simp only [Bool.and_assoc]
        · -- validation = true, applicator = true
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hif]
          cases v with
          | null | bool _ =>
            dsimp only
            simp only [Bool.and_true, hlogic]
          | num n =>
            dsimp only
            simp only [checkNumBounds, hlogic, Bool.and_true, Bool.and_assoc]
          | str s =>
            dsimp only
            simp only [checkStrChecks, checkStrLenBounds_eq, hlogic, Bool.and_true]
            have hPat : optBool (o.pattern.map compileRegex) (fun r? => matchCompiledRegex r? s) =
                optBool o.pattern (fun p => Regex.test p s) := by
              cases o.pattern with
              | none => rfl
              | some pat => simp [optBool, matchCompiledRegex_eq_test]
            rw [hPat]
            simp only [Bool.and_assoc]
          | arr xs =>
            dsimp only
            have hUniq : (if (o.uniqueItems == some true) = true then Value.allUniqueFast xs else true) =
                optBool o.uniqueItems (fun u => if u then Value.allUnique xs else true) := by
              cases o.uniqueItems with
              | none => rfl
              | some u => cases u <;> simp [optBool, Value.allUniqueFast_eq_allUnique]
            have hA := hArrApp xs
            simp only [hv, ↓reduceIte] at hA
            rw [hUniq, hlogic]
            simp only [Bool.and_assoc] at hA ⊢
            rw [hA]
          | obj fs =>
            dsimp only
            have hReqEq :
                optBool o.required (fun req => checkReqList fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none) req) =
                optBool o.required (fun req => req.all fun k => (Value.lookupField fs k).isSome) := by
              cases o.required with
              | none => rfl
              | some req =>
                simp only [optBool, checkReqList_eq]
                congr 1; funext rk; rw [lookupFieldAdaptive_eq]
            have hDReqEq :
                optBool o.dependentRequired (fun deps => checkDepReqList fs (if (o.required.isSome || o.dependentRequired.isSome || o.dependentSchemas.isSome || o.properties.isSome) && fs.length > 4 then some (Value.buildFirstFieldMap fs) else none) deps) =
                optBool o.dependentRequired (fun deps => deps.all fun (k, reqs) => if (Value.lookupField fs k).isSome then reqs.all fun r => (Value.lookupField fs r).isSome else true) := by
              cases o.dependentRequired with
              | none => rfl
              | some deps =>
                simp only [optBool, checkDepReqList_eq]
                congr 1; funext ⟨dk, reqs⟩
                rw [lookupFieldAdaptive_eq]
                split
                · congr 1; funext r; rw [lookupFieldAdaptive_eq]
                · rfl
            have hO := hObjApp fs
            rw [hReqEq, hDReqEq, hlogic]
            simp only [Bool.and_assoc] at hO ⊢
            rw [hO]
  exact hstrong s.size s v (Nat.le_refl _)

theorem evalCompiled_compilePure_eq (vocabs : Vocabularies) (s : Schema) (v : Value) :
    evalCompiled (compilePure vocabs s) v = evalFastNoAnnot vocabs s v := by
  unfold compilePure maybeSimplifyForCompile
  cases hv : vocabs.validation <;> cases ha : vocabs.applicator
  · simp [evalCompiled_compileNode_eq]
  · simp [evalCompiled_compileNode_eq]
  · simp [evalCompiled_compileNode_eq]
  · simp only [Bool.and_self, ↓reduceIte]
    rw [evalCompiled_compileNode_eq, simplifyForCompile_evalFast_eq hv ha]

/--
**Master Verified Compiler Theorem**:
For any schema `s` with `s.mayNeedAnnotations = false` and `noSubVocabSwitch s = true`,
evaluating the compiled IR `compilePure ctx.spec.vocabularies s` agrees 100% with the
full declarative JSON Schema specification `Spec.Validates`!
-/
theorem evalCompiled_iff_validates (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    evalCompiled (compilePure ctx.spec.vocabularies s) v = true ↔ Validates reg ctx s v := by
  rw [evalCompiled_compilePure_eq, evalFastNoAnnot_iff_validates reg ctx s v hno hns]

/-- Direct `Lean.Json` corollary of `evalCompiled_iff_validates` for any well-formed `Lean.Json`. -/
theorem evalCompiledJson_iff_validates (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (j : Lean.Json) (hwf : JsonWF j)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    evalCompiledJson (compilePure ctx.spec.vocabularies s) j = true ↔
      Validates reg ctx s (Value.ofJson j) := by
  rw [evalCompiledJson_eq _ j hwf, evalCompiled_iff_validates reg ctx s (Value.ofJson j) hno hns]

/-- Closed-schema corollary: `evalCompiled (compilePure spec.vocabularies s) v = true ↔ ValidatesClosed spec s v`. -/
theorem evalCompiled_iff_validatesClosed (spec : Specification) (s : Schema) (v : Value)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    evalCompiled (compilePure spec.vocabularies s) v = true ↔ ValidatesClosed spec s v :=
  evalCompiled_iff_validates Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v hno hns

/--
**Master Verified `$ref`-Inlined Compilation Theorem**:
If `inlineLocalDefs root maxRefDepth = some inlined` succeeds for a registered root schema `root`,
then compiling `inlined` (via `simplifyForCompile` + `compileNode`) is **sound and complete** with
respect to the full declarative specification `Spec.Validates` on `root`!
-/
theorem evalCompiled_inlineLocalDefs_iff_validates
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
    evalCompiled (compilePure ctx.spec.vocabularies inlined) v = true ↔
      Validates reg ctx root v := by
  rw [evalCompiled_compilePure_eq,
      inlineLocalDefs_iff_validates hget hbase hschema hspec hcb hcore happ hinl]

end Jsonschema.Optimize
