module

public import Jsonschema.Data.Regex

@[expose] public section

namespace Jsonschema.Regex

/-!
# Formally Verified Thompson NFA Compiler & Lockstep Simulator (`RegexProofs`)

Proves end-to-end soundness and completeness of the production `Jsonschema.Regex.runNfa`
engine (both `runNfaSmall` with its 128-bit bitmask + single-state fast path, and `runNfaLarge`
with its generation-stamped `seen` array) directly against a declarative ECMA-262 NFA-fragment
semantics `RegexMatches`:

1. **Character Class Compiler Exactness (`matchCompiledCharClass_compileCharClass`)**:
   Proves the 128-bit ASCII bitset + pre-resolved non-ASCII Unicode property compiler matches
   `matchCharClass` on every Unicode scalar value `c : Char`.
2. **Thompson NFA Compiler Correctness (`compileNfa_reaches_iff`)**:
   Proves `compilePatToNfa` / `compileNfa` preserves exact reachability for `.empty`, `.char`,
   `.any`, `.charClass`, `.anchorStart` (`^`), `.anchorEnd` (`$`), `.wordBoundary` (`\b`/`\B`),
   `.group`, `.seq`, `.alt`, and `.repeat` (both bounded `{m,n}` and unbounded `{m,}` including
   zero-state bodies and `min > max`).
3. **Epsilon-Closure & Lockstep Simulator Correctness (`epsCloseSmall_spec`, `epsCloseLarge_spec`,
   `runNfaSmall_iff`, `runNfaLarge_iff`)**:
   Proves that the fuel budget `stack.size + instrs.size * 2 + 2` is always sufficient (zero
   spurious fuel exhaustion!) and that lockstep UTF-8 byte-offset scanning over `s : String`
   computes exact NFA acceptance across all substrings.
4. **Headline Theorem (`runNfa_iff_regexMatches` & `isMatch_nfa_iff_regexMatches`)**:
   For every pattern compiled to a Thompson NFA and every string `s : String`:
   ```
   runNfa nfa s = true ↔ ∃ i j, i ≤ j ∧ j ≤ s.toList.length ∧ RegexMatches s.toList.toArray pat i j
   ```
-/

/-! ### 1. Declarative ECMA-262 NFA-Fragment Semantics (`RegexMatches`) -/

mutual
/-- Declarative big-step ECMA-262 matching relation for the NFA-supported fragment of
`Jsonschema.Regex.Pattern` (covering all constructs without backreferences or lookarounds:
literals, `.`, full character classes including `[^...]`, `\d`/`\w`/`\s`, `\p{...}`, `^`, `$`,
`\b`/`\B`, groups, sequences, alternations, and bounded/unbounded quantifiers). -/
inductive RegexMatches (chars : Array Char) : Pattern → Nat → Nat → Prop where
  | empty {i : Nat} (hi : i ≤ chars.size) :
      RegexMatches chars .empty i i
  | char {i : Nat} {c : Char} (hi : i < chars.size) (hch : chars[i] = c) :
      RegexMatches chars (.char c) i (i + 1)
  | any {i : Nat} (hi : i < chars.size) (hnl : isLineTerminator chars[i] = false) :
      RegexMatches chars .any i (i + 1)
  | charClass {i : Nat} {neg : Bool} {atoms : List CharAtom}
      (hi : i < chars.size) (hm : matchCharClass neg atoms chars[i] = true) :
      RegexMatches chars (.charClass neg atoms) i (i + 1)
  | anchorStart :
      RegexMatches chars .anchorStart 0 0
  | anchorEnd :
      RegexMatches chars .anchorEnd chars.size chars.size
  | wordBoundary {i : Nat} {neg : Bool}
      (hi : i ≤ chars.size) (hwb : xor (isWordBoundaryAt chars i) neg = true) :
      RegexMatches chars (.wordBoundary neg) i i
  | group {idx : Option Nat} {body : Pattern} {i j : Nat}
      (hb : RegexMatches chars body i j) :
      RegexMatches chars (.group idx body) i j
  | seq_nil {i : Nat} (hi : i ≤ chars.size) :
      RegexMatches chars (.seq []) i i
  | seq_cons {p : Pattern} {ps : List Pattern} {i m j : Nat}
      (hp : RegexMatches chars p i m) (hps : RegexMatches chars (.seq ps) m j) :
      RegexMatches chars (.seq (p :: ps)) i j
  | alt_left {l r : Pattern} {i j : Nat} (hl : RegexMatches chars l i j) :
      RegexMatches chars (.alt l r) i j
  | alt_right {l r : Pattern} {i j : Nat} (hr : RegexMatches chars r i j) :
      RegexMatches chars (.alt l r) i j
  | «repeat» {body : Pattern} {min : Nat} {max : Option Nat} {greedy : Bool} {k i j : Nat}
      (hmin : min ≤ k) (hmax : ∀ m, max = some m → k ≤ m)
      (hrep : RepeatMatches chars body k i j) :
      RegexMatches chars (.repeat body min max greedy) i j

/-- `k`-fold sequential repetition of `RegexMatches chars body`. -/
inductive RepeatMatches (chars : Array Char) : Pattern → Nat → Nat → Nat → Prop where
  | zero {body : Pattern} {i : Nat} (hi : i ≤ chars.size) :
      RepeatMatches chars body 0 i i
  | succ {body : Pattern} {k i m j : Nat}
      (h1 : RegexMatches chars body i m)
      (hrest : RepeatMatches chars body k m j) :
      RepeatMatches chars body (k + 1) i j
end

mutual
theorem regexMatches_bounds {chars : Array Char} {p : Pattern} {i j : Nat} :
    RegexMatches chars p i j → i ≤ j ∧ j ≤ chars.size
  | .empty hi => ⟨Nat.le_refl _, hi⟩
  | .char hi _ => ⟨Nat.le_succ _, hi⟩
  | .any hi _ => ⟨Nat.le_succ _, hi⟩
  | .charClass hi _ => ⟨Nat.le_succ _, hi⟩
  | .anchorStart => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | .anchorEnd => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | .wordBoundary hi _ => ⟨Nat.le_refl _, hi⟩
  | .group hb => regexMatches_bounds hb
  | .seq_nil hi => ⟨Nat.le_refl _, hi⟩
  | .seq_cons hp hps =>
    let b1 := regexMatches_bounds hp
    let b2 := regexMatches_bounds hps
    ⟨Nat.le_trans b1.1 b2.1, b2.2⟩
  | .alt_left hl => regexMatches_bounds hl
  | .alt_right hr => regexMatches_bounds hr
  | .repeat _ _ hrep => repeatMatches_bounds hrep

theorem repeatMatches_bounds {chars : Array Char} {body : Pattern} {k i j : Nat} :
    RepeatMatches chars body k i j → i ≤ j ∧ j ≤ chars.size
  | .zero hi => ⟨Nat.le_refl _, hi⟩
  | .succ h1 hrest =>
    let b1 := regexMatches_bounds h1
    let b2 := repeatMatches_bounds hrest
    ⟨Nat.le_trans b1.1 b2.1, b2.2⟩
end

theorem repeatMatches_add {chars : Array Char} {body : Pattern} {k1 k2 i m j : Nat}
    (h1 : RepeatMatches chars body k1 i m) (h2 : RepeatMatches chars body k2 m j) :
    RepeatMatches chars body (k1 + k2) i j :=
  match h1 with
  | .zero _ => by simpa using h2
  | .succ ha hrest => by
    rw [Nat.succ_add]
    exact .succ ha (repeatMatches_add hrest h2)

theorem repeatMatches_split {chars : Array Char} {body : Pattern} :
    ∀ {k1 k2 i j : Nat}, RepeatMatches chars body (k1 + k2) i j →
      ∃ m, RepeatMatches chars body k1 i m ∧ RepeatMatches chars body k2 m j := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 i j h
    simp only [Nat.zero_add] at h
    exact ⟨i, .zero (Nat.le_trans (repeatMatches_bounds h).1 (repeatMatches_bounds h).2), h⟩
  | succ k1' ih =>
    intro k2 i j h
    rw [Nat.succ_add] at h
    cases h with
    | succ h1 hrest =>
      rcases ih hrest with ⟨m, hm1, hm2⟩
      exact ⟨m, .succ h1 hm1, hm2⟩

theorem regexMatches_seq_append {chars : Array Char} {ps1 ps2 : List Pattern} {i j : Nat} :
    RegexMatches chars (.seq (ps1 ++ ps2)) i j ↔
      ∃ m, RegexMatches chars (.seq ps1) i m ∧ RegexMatches chars (.seq ps2) m j := by
  induction ps1 generalizing i with
  | nil =>
    constructor
    · intro h
      have hb := regexMatches_bounds h
      exact ⟨i, .seq_nil (Nat.le_trans hb.1 hb.2), h⟩
    · rintro ⟨m, h1, h2⟩
      cases h1; exact h2
  | cons p rest ih =>
    constructor
    · intro h
      cases h with
      | seq_cons hp hrest =>
        rcases ih.mp hrest with ⟨m, hm1, hm2⟩
        exact ⟨m, .seq_cons hp hm1, hm2⟩
    · rintro ⟨m, h1, h2⟩
      cases h1 with
      | seq_cons hp hrest =>
        exact .seq_cons hp (ih.mpr ⟨m, hrest, h2⟩)

/-- Soundness of `patIsZeroState`: any zero-state pattern matches iff `i = j ≤ chars.size`. -/
theorem patIsZeroState_iff {chars : Array Char} {p : Pattern} (hz : patIsZeroState p = true)
    (i j : Nat) :
    RegexMatches chars p i j ↔ i = j ∧ j ≤ chars.size := by
  have hstrong : ∀ (n : Nat) (p : Pattern), sizeOf p ≤ n → patIsZeroState p = true →
      ∀ i j, RegexMatches chars p i j ↔ i = j ∧ j ≤ chars.size := by
    intro n
    induction n with
    | zero => intro p hle; cases p <;> simp at hle
    | succ n' ih =>
      intro p hle hz i j
      cases p with
      | empty =>
        constructor
        · intro h; cases h with | empty hi => exact ⟨rfl, hi⟩
        · rintro ⟨rfl, hj⟩; exact .empty hj
      | group idx body =>
        simp only [patIsZeroState] at hz
        simp only [Pattern.group.sizeOf_spec] at hle
        constructor
        · intro h; cases h with | group hb => exact (ih body (by omega) hz i j).mp hb
        · intro hij; exact .group ((ih body (by omega) hz i j).mpr hij)
      | seq ps =>
        simp only [patIsZeroState] at hz
        simp only [Pattern.seq.sizeOf_spec] at hle
        have hlist : ∀ (qs : List Pattern), sizeOf qs ≤ n' → qs.all patIsZeroState = true →
            ∀ a b, RegexMatches chars (.seq qs) a b ↔ a = b ∧ b ≤ chars.size := by
          intro qs
          induction qs with
          | nil =>
            intro _ _ a b
            constructor
            · intro h; cases h with | seq_nil hi => exact ⟨rfl, hi⟩
            · rintro ⟨rfl, hb⟩; exact .seq_nil hb
          | cons q rest ihq =>
            intro hqsz hqall a b
            simp only [List.all_cons, Bool.and_eq_true] at hqall
            simp only [List.cons.sizeOf_spec] at hqsz
            constructor
            · intro h
              cases h with
              | seq_cons hq hr =>
                rcases (ih q (by omega) hqall.1 a _).mp hq with ⟨rfl, _⟩
                exact (ihq (by omega) hqall.2 a b).mp hr
            · rintro ⟨rfl, hb⟩
              exact .seq_cons ((ih q (by omega) hqall.1 a a).mpr ⟨rfl, hb⟩)
                ((ihq (by omega) hqall.2 a a).mpr ⟨rfl, hb⟩)
        exact hlist ps (by omega) hz i j
      | «repeat» body min max greedy =>
        unfold patIsZeroState at hz
        simp only [Bool.and_eq_true] at hz
        rcases hz with ⟨hminmax, hzb⟩
        simp only [Pattern.repeat.sizeOf_spec] at hle
        have hrep : ∀ k a b, RepeatMatches chars body k a b ↔ a = b ∧ b ≤ chars.size := by
          intro k
          induction k with
          | zero =>
            intro a b
            constructor
            · intro h; cases h with | zero hi => exact ⟨rfl, hi⟩
            · rintro ⟨rfl, hb⟩; exact .zero hb
          | succ k' ihk =>
            intro a b
            constructor
            · intro h
              cases h with
              | succ h1 hrest =>
                rcases (ih body (by omega) hzb a _).mp h1 with ⟨rfl, _⟩
                exact (ihk a b).mp hrest
            · rintro ⟨rfl, hb⟩
              exact .succ ((ih body (by omega) hzb a a).mpr ⟨rfl, hb⟩)
                ((ihk a a).mpr ⟨rfl, hb⟩)
        constructor
        · intro h
          cases h with
          | «repeat» _ _ hr => exact (hrep _ i j).mp hr
        · rintro ⟨rfl, hj⟩
          refine .repeat (k := min) (Nat.le_refl min) ?_ ((hrep min i i).mpr ⟨rfl, hj⟩)
          intro m hm
          rw [hm] at hminmax
          exact of_decide_eq_true hminmax
      | char _ | any | charClass _ _ | anchorStart | anchorEnd | wordBoundary _
      | alt _ _ | backref _ | lookahead _ _ | lookbehind _ _ =>
        simp [patIsZeroState] at hz
  exact hstrong (sizeOf p) p (Nat.le_refl _) hz i j

/-- Soundness of `mustStartAtZero`: if `mustStartAtZero p = true`, every match starts at index 0. -/
theorem mustStartAtZero_sound {chars : Array Char} {p : Pattern} (h0 : mustStartAtZero p = true)
    {i j : Nat} (hm : RegexMatches chars p i j) : i = 0 := by
  have hstrong : ∀ (n : Nat) (p : Pattern), sizeOf p ≤ n → mustStartAtZero p = true →
      ∀ {i j}, RegexMatches chars p i j → i = 0 := by
    intro n
    induction n with
    | zero => intro p hle; cases p <;> simp at hle
    | succ n' ih =>
      intro p hle h0 i j hm
      cases p with
      | anchorStart => cases hm; rfl
      | group idx body =>
        simp only [mustStartAtZero] at h0
        simp only [Pattern.group.sizeOf_spec] at hle
        cases hm with | group hb => exact ih body (by omega) h0 hb
      | alt l r =>
        simp only [mustStartAtZero, Bool.and_eq_true] at h0
        simp only [Pattern.alt.sizeOf_spec] at hle
        cases hm with
        | alt_left hl => exact ih l (by omega) h0.1 hl
        | alt_right hr => exact ih r (by omega) h0.2 hr
      | «repeat» body min max greedy =>
        simp only [mustStartAtZero, Bool.and_eq_true, decide_eq_true_eq] at h0
        simp only [Pattern.repeat.sizeOf_spec] at hle
        cases hm with
        | «repeat» hmin _ hrep =>
          cases hrep with
          | zero _ => omega
          | succ h1 _ => exact ih body (by omega) h0.2 h1
      | seq ps =>
        simp only [mustStartAtZero] at h0
        simp only [Pattern.seq.sizeOf_spec] at hle
        have hgo : ∀ (qs : List Pattern), sizeOf qs ≤ n' → mustStartAtZero.goSeq qs = true →
            ∀ {a b}, RegexMatches chars (.seq qs) a b → a = 0 := by
          intro qs
          induction qs with
          | nil => intro _ hg; simp [mustStartAtZero.goSeq] at hg
          | cons q rest ihq =>
            intro hqsz hg a b hms
            simp only [List.cons.sizeOf_spec] at hqsz
            cases hms with
            | seq_cons hq hr =>
              cases q with
              | empty =>
                simp only [mustStartAtZero.goSeq] at hg
                cases hq
                exact ihq (by omega) hg hr
              | char _ | any | charClass _ _ | anchorStart | anchorEnd | wordBoundary _
              | seq _ | alt _ _ | «repeat» _ _ _ _ | group _ _ | backref _ | lookahead _ _ | lookbehind _ _ =>
                simp only [mustStartAtZero.goSeq] at hg
                exact ih _ (by omega) hg hq
        exact hgo ps (by omega) h0 hm
      | empty | char _ | any | charClass _ _ | anchorEnd | wordBoundary _
      | backref _ | lookahead _ _ | lookbehind _ _ =>
        simp [mustStartAtZero] at h0
  exact hstrong (sizeOf p) p (Nat.le_refl _) h0 hm

/-! ### 2. Pure Kernel `UInt64` Bitmask Lemmas & Character Class Compiler Exactness -/

theorem u32_toUInt64_eq_nat (u : UInt32) : u.toUInt64 = u.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hu : u.toNat < UInt64.size := Nat.lt_trans u.toBitVec.isLt (by decide)
  rw [UInt32.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hu]

theorem u64_mod64_toNat (v : Nat) (hv : v < 64) : (v.toUInt64.toBitVec % 64).toNat = v := by
  have hv1 : v < UInt64.size := Nat.lt_trans hv (by decide)
  simp [Nat.toUInt64, BitVec.toNat_umod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv]

theorem u64_testBit_eq_getLsbD (a : UInt64) (v : Nat) (hv : v < 64) :
    (((a >>> v.toUInt64) &&& 1) == 1) = a.toBitVec.getLsbD v := by
  have hmod : (v.toUInt64.toBitVec % 64).toNat = v := u64_mod64_toNat v hv
  have hbv : (a >>> v.toUInt64 &&& 1).toBitVec = (a.toBitVec >>> v) &&& 1#64 := by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight]
    change (a.toBitVec >>> (v.toUInt64.toBitVec % 64).toNat) &&& 1#64 = _
    rw [hmod]
  have h0 : ((a >>> v.toUInt64 &&& 1) == 1) = ((a >>> v.toUInt64 &&& 1).toBitVec == 1#64) := by
    cases h1 : ((a >>> v.toUInt64 &&& 1) == 1) with
    | true => simp [eq_of_beq h1]
    | false =>
      symm; apply beq_false_of_ne
      intro heq
      have h' : (a >>> v.toUInt64 &&& 1) = 1 := UInt64.toBitVec_inj.mp heq
      simp [h'] at h1
  rw [h0, hbv]
  cases hb : a.toBitVec.getLsbD v with
  | true =>
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
    cases i with
    | zero => simp [hb]
    | succ k =>
      have h0bit : Nat.testBit 1 (k + 1) = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
      simp [h0bit]
  | false =>
    apply beq_false_of_ne
    intro heq
    have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 0) heq
    simp [hb] at hbit

theorem u64_zero_testBit (v : Nat) (hv : v < 64) :
    (((0 : UInt64) >>> v.toUInt64) &&& 1 == 1) = false := by
  rw [u64_testBit_eq_getLsbD _ _ hv]
  simp

theorem u64_getLsbD_shiftOne (i v : Nat) (hi : i < 64) (hv : v < 64) :
    ((1 : UInt64) <<< i.toUInt64).toBitVec.getLsbD v = decide (v = i) := by
  have hmod : (i.toUInt64.toBitVec % 64).toNat = i := u64_mod64_toNat i hi
  rw [UInt64.toBitVec_shiftLeft]
  change (1#64 <<< (i.toUInt64.toBitVec % 64).toNat).getLsbD v = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  simp only [hv, decide_true, Bool.true_and]
  by_cases hvi : v = i
  · subst hvi
    simp
  · by_cases hlt : v < i
    · simp [hlt, hvi]
    · have hpos : v - i ≠ 0 := by omega
      have h0bit : Nat.testBit 1 (v - i) = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; exact hpos h
      have hbit : (1#64).getLsbD (v - i) = false := by
        simp [BitVec.getLsbD_ofNat, h0bit]
      simp [hlt, hvi, hbit]

theorem ui64_bit_test_shift_or (mask : UInt64) (i v : Nat) (hi : i < 64) (hv : v < 64) :
    (((mask ||| (1 <<< i.toUInt64)) >>> v.toUInt64) &&& 1 == 1) =
      (((mask >>> v.toUInt64) &&& 1 == 1) || decide (v = i)) := by
  rw [u64_testBit_eq_getLsbD _ v hv, u64_testBit_eq_getLsbD _ v hv,
      UInt64.toBitVec_or, BitVec.getLsbD_or, u64_getLsbD_shiftOne i v hi hv]

theorem ui64_bit_test_or (a b : UInt64) (v : Nat) (hv : v < 64) :
    (((a ||| b) >>> v.toUInt64) &&& 1 == 1) =
      (((a >>> v.toUInt64) &&& 1 == 1) || ((b >>> v.toUInt64) &&& 1 == 1)) := by
  rw [u64_testBit_eq_getLsbD _ v hv, u64_testBit_eq_getLsbD _ v hv,
      u64_testBit_eq_getLsbD _ v hv, UInt64.toBitVec_or, BitVec.getLsbD_or]

theorem ui64_bit_test_compl (a : UInt64) (v : Nat) (hv : v < 64) :
    (((~~~a) >>> v.toUInt64) &&& 1 == 1) = !(((a >>> v.toUInt64) &&& 1 == 1)) := by
  rw [u64_testBit_eq_getLsbD _ v hv, u64_testBit_eq_getLsbD _ v hv,
      UInt64.toBitVec_not, BitVec.getLsbD_not]
  simp [hv]

private theorem forIn_id_eq_foldl {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (hfg : ∀ a s, f a s = ForInStep.yield (g s a)) :
    forIn (m := Id) xs init f = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    change (match f x init with | .done b => b | .yield b => forIn (m := Id) rest b f) = _
    rw [hfg x init]
    exact ih (g init x)

private theorem foldl_list_setBit (xs : List Nat) (p : Nat → Bool) (init : UInt64)
    (hxs : ∀ i ∈ xs, i < 64) (v : Nat) (hv : v < 64) :
    (((xs.foldl (fun acc i => if p i = true then acc ||| 1 <<< i.toUInt64 else acc) init >>> v.toUInt64) &&& 1) == 1) =
      ((((init >>> v.toUInt64) &&& 1) == 1) || (xs.any fun i => decide (v = i) && p i)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    have hx : x < 64 := hxs x List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < 64 := fun i hi => hxs i (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons, List.any_cons]
    cases hpx : p x with
    | true =>
      simp only [↓reduceIte, Bool.and_true]
      rw [ih (init ||| 1 <<< x.toUInt64) hrest, ui64_bit_test_shift_or init x v hx hv, Bool.or_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
      exact ih init hrest

private theorem testBit_asciiMask_eq (p : Char → Bool) (c : Char) (hc : c.val < 0x80) :
    (if c.val < 64 then (((mkAsciiMask p).1 >>> c.val.toUInt64) &&& 1) == 1
     else (((mkAsciiMask p).2 >>> (c.val - 64).toUInt64) &&& 1) == 1) = p c := by
  have hnat : c.val.toNat < 128 := hc
  have hchar : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
  have hrange : ∀ (n : Nat), (List.range' 0 64 1).any (fun i => decide (n = i) && p (Char.ofNat i)) =
      if n < 64 then p (Char.ofNat n) else false := by
    intro n
    by_cases hn : n < 64
    · simp only [hn, ↓reduceIte]
      cases hpn : p (Char.ofNat n) with
      | true =>
        exact List.any_eq_true.mpr ⟨n, List.mem_range'.mpr ⟨n, hn, by omega⟩, by simp [hpn]⟩
      | false =>
        exact List.any_eq_false.mpr fun i _ => by
          by_cases hni : n = i
          · subst hni; simp [hpn]
          · simp [hni]
    · simp only [hn, ↓reduceIte]
      exact List.any_eq_false.mpr fun i hi => by
        rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩
        have hne : n ≠ k := by omega
        simp [hne]
  have hrange64 : ∀ (n : Nat), (List.range' 0 64 1).any (fun i => decide (n = i) && p (Char.ofNat (i + 64))) =
      if n < 64 then p (Char.ofNat (n + 64)) else false := by
    intro n
    by_cases hn : n < 64
    · simp only [hn, ↓reduceIte]
      cases hpn : p (Char.ofNat (n + 64)) with
      | true =>
        exact List.any_eq_true.mpr ⟨n, List.mem_range'.mpr ⟨n, hn, by omega⟩, by simp [hpn]⟩
      | false =>
        exact List.any_eq_false.mpr fun i _ => by
          by_cases hni : n = i
          · subst hni; simp [hpn]
          · simp [hni]
    · simp only [hn, ↓reduceIte]
      exact List.any_eq_false.mpr fun i hi => by
        rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩
        have hne : n ≠ k := by omega
        simp [hne]
  have hmk : mkAsciiMask p =
      ((List.range' 0 64 1).foldl (fun acc i => if p (Char.ofNat i) = true then acc ||| 1 <<< i.toUInt64 else acc) 0,
       (List.range' 0 64 1).foldl (fun acc i => if p (Char.ofNat (i + 64)) = true then acc ||| 1 <<< i.toUInt64 else acc) 0) := by
    unfold mkAsciiMask
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    have hsize64 : [:64].size = 64 := rfl
    rw [hsize64]
    have h1 := forIn_id_eq_foldl (List.range' 0 64 1) (0 : UInt64)
      (fun i acc => if p (Char.ofNat i) = true then ForInStep.yield (acc ||| 1 <<< i.toUInt64) else ForInStep.yield acc)
      (fun acc i => if p (Char.ofNat i) = true then acc ||| 1 <<< i.toUInt64 else acc)
      (fun i acc => by split <;> rfl)
    have h2 := forIn_id_eq_foldl (List.range' 0 64 1) (0 : UInt64)
      (fun i acc => if p (Char.ofNat (i + 64)) = true then ForInStep.yield (acc ||| 1 <<< i.toUInt64) else ForInStep.yield acc)
      (fun acc i => if p (Char.ofNat (i + 64)) = true then acc ||| 1 <<< i.toUInt64 else acc)
      (fun i acc => by split <;> rfl)
    exact Prod.ext h1 h2
  rw [hmk]
  by_cases h64 : c.val < 64
  · have hv : c.val.toNat < 64 := h64
    have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
    simp only [h64, ↓reduceIte, hto]
    rw [foldl_list_setBit (List.range' 0 64 1) (fun i => p (Char.ofNat i)) 0
        (fun i hi => by rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩; omega) c.val.toNat hv,
        u64_zero_testBit _ hv, Bool.false_or, hrange c.val.toNat]
    simp only [hv, ↓reduceIte, hchar]
  · have hge : 64 ≤ c.val.toNat := by
      change ¬(c.val.toNat < 64) at h64; omega
    have hv : c.val.toNat - 64 < 64 := by omega
    have hgeU : (64 : UInt32) ≤ c.val := by
      change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
    have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
    have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
      rw [u32_toUInt64_eq_nat, hsub]
    simp only [h64, ↓reduceIte, hto]
    rw [foldl_list_setBit (List.range' 0 64 1) (fun i => p (Char.ofNat (i + 64))) 0
        (fun i hi => by rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩; omega) (c.val.toNat - 64) hv,
        u64_zero_testBit _ hv, Bool.false_or, hrange64 (c.val.toNat - 64)]
    have hadd : c.val.toNat - 64 + 64 = c.val.toNat := by omega
    simp only [hv, ↓reduceIte, hadd, hchar]

private theorem matchNonAsciiAtoms_iff (atoms : Array CompiledCharAtom) (c : Char) :
    ∀ i, matchNonAsciiAtoms atoms c i = true ↔
      ∃ (j : Nat) (hj : j < atoms.size), i ≤ j ∧ matchCompiledAtom atoms[j] c = true := by
  intro i
  induction hn : atoms.size - i generalizing i with
  | zero =>
    have hge : ¬(i < atoms.size) := by omega
    rw [matchNonAsciiAtoms]
    simp only [hge, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
    intro j hj hij; omega
  | succ k ih =>
    have hlt : i < atoms.size := by omega
    rw [matchNonAsciiAtoms]
    simp only [hlt, ↓reduceDIte]
    cases hm : matchCompiledAtom atoms[i] c with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, hlt, Nat.le_refl _, hm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hij, hmj⟩; exact ⟨j, hj, by omega, hmj⟩
      · rintro ⟨j, hj, hij, hmj⟩
        by_cases heq : j = i
        · subst heq; rw [hm] at hmj; cases hmj
        · exact ⟨j, hj, by omega, hmj⟩

private theorem matchNonAsciiAtoms_zero_iff (atoms : Array CompiledCharAtom) (c : Char) :
    matchNonAsciiAtoms atoms c 0 = true ↔ ∃ a ∈ atoms.toList, matchCompiledAtom a c = true := by
  rw [matchNonAsciiAtoms_iff]
  constructor
  · rintro ⟨j, hj, _, hm⟩
    exact ⟨atoms[j], Array.getElem_mem_toList hj, hm⟩
  · rintro ⟨a, ha, hm⟩
    rcases List.getElem_of_mem ha with ⟨j, hj, hget⟩
    have hj' : j < atoms.size := by simpa using hj
    refine ⟨j, hj', Nat.zero_le _, ?_⟩
    have : atoms[j] = a := by simpa using hget
    rwa [this]

private theorem foldl_range_loHi (xs : List Nat) (initLo initHi : UInt64)
    (hxs : ∀ x ∈ xs, x < 128) (c : Char) (hc : c.val < 0x80) :
    let res := xs.foldl (fun (lo, hi) v =>
      if v < 64 then (lo ||| 1 <<< v.toUInt64, hi) else (lo, hi ||| 1 <<< (v - 64).toUInt64))
      (initLo, initHi)
    (if c.val < 64 then ((res.1 >>> c.val.toUInt64) &&& 1 == 1)
     else ((res.2 >>> (c.val - 64).toUInt64) &&& 1 == 1)) =
    ((if c.val < 64 then ((initLo >>> c.val.toUInt64) &&& 1 == 1)
      else ((initHi >>> (c.val - 64).toUInt64) &&& 1 == 1)) ||
     xs.any (· == c.val.toNat)) := by
  dsimp only
  induction xs generalizing initLo initHi with
  | nil => simp
  | cons x rest ih =>
    have hx : x < 128 := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < 128 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, List.any_cons]
    by_cases hx64 : x < 64
    · simp only [hx64, ↓reduceIte]
      rw [ih (initLo ||| 1 <<< x.toUInt64) initHi hrest]
      by_cases hc64 : c.val < 64
      · have hcv : c.val.toNat < 64 := hc64
        have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
        simp only [hc64, ↓reduceIte, hto]
        rw [ui64_bit_test_shift_or initLo x c.val.toNat hx64 hcv]
        have hbeq : (x == c.val.toNat) = decide (c.val.toNat = x) := by
          by_cases h : c.val.toNat = x
          · rw [h, beq_self_eq_true, decide_eq_true rfl]
          · rw [beq_false_of_ne (Ne.symm h), decide_eq_false h]
        rw [hbeq, Bool.or_assoc]
      · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
        have hne : (x == c.val.toNat) = false := beq_false_of_ne (by omega)
        simp only [hc64, ↓reduceIte, hne, Bool.false_or]
    · simp only [hx64, ↓reduceIte]
      rw [ih initLo (initHi ||| 1 <<< (x - 64).toUInt64) hrest]
      by_cases hc64 : c.val < 64
      · have hcv : c.val.toNat < 64 := hc64
        have hne : (x == c.val.toNat) = false := beq_false_of_ne (by omega)
        simp only [hc64, ↓reduceIte, hne, Bool.false_or]
      · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
        have hcv : c.val.toNat - 64 < 64 := by
          have : c.val.toNat < 128 := hc; omega
        have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
        have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
        have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
          rw [u32_toUInt64_eq_nat, hsub]
        simp only [hc64, ↓reduceIte, hto]
        rw [ui64_bit_test_shift_or initHi (x - 64) (c.val.toNat - 64) (by omega) hcv]
        have hbeq : (x == c.val.toNat) = decide (c.val.toNat - 64 = x - 64) := by
          by_cases h : x = c.val.toNat
          · rw [h, beq_self_eq_true, decide_eq_true rfl]
          · have hne2 : c.val.toNat - 64 ≠ x - 64 := by omega
            rw [beq_false_of_ne h, decide_eq_false hne2]
        rw [hbeq, Bool.or_assoc]

private theorem testBit_or_mask_eq (lo hi : UInt64) (p : Char → Bool) (negMask : Bool)
    (c : Char) (hc : c.val < 0x80) :
    let m := mkAsciiMask p
    let lo' := lo ||| (if negMask then ~~~m.1 else m.1)
    let hi' := hi ||| (if negMask then ~~~m.2 else m.2)
    (if c.val < 64 then ((lo' >>> c.val.toUInt64) &&& 1 == 1)
     else ((hi' >>> (c.val - 64).toUInt64) &&& 1 == 1)) =
    ((if c.val < 64 then ((lo >>> c.val.toUInt64) &&& 1 == 1)
      else ((hi >>> (c.val - 64).toUInt64) &&& 1 == 1)) || xor (p c) negMask) := by
  have hmask := testBit_asciiMask_eq p c hc
  by_cases hc64 : c.val < 64
  · have hcv : c.val.toNat < 64 := hc64
    have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
    simp only [hc64, ↓reduceIte] at hmask ⊢
    cases negMask with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hto, Bool.xor_false]
      rw [ui64_bit_test_or _ _ _ hcv, ← hto, hmask]
    | true =>
      simp only [↓reduceIte, hto, Bool.xor_true]
      rw [ui64_bit_test_or _ _ _ hcv, ui64_bit_test_compl _ _ hcv, ← hto, hmask]
  · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
    have hcv : c.val.toNat - 64 < 64 := by
      have : c.val.toNat < 128 := hc; omega
    have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
    have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
    have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
      rw [u32_toUInt64_eq_nat, hsub]
    simp only [hc64, ↓reduceIte] at hmask ⊢
    cases negMask with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hto, Bool.xor_false]
      rw [ui64_bit_test_or _ _ _ hcv, ← hto, hmask]
    | true =>
      simp only [↓reduceIte, hto, Bool.xor_true]
      rw [ui64_bit_test_or _ _ _ hcv, ui64_bit_test_compl _ _ hcv, ← hto, hmask]

/-- **Character Class Compiler Exactness Theorem**:
For every negation flag `neg`, every list of `CharAtom`s, and every Unicode character `c : Char`,
`matchCompiledCharClass (compileCharClass neg atoms) c = matchCharClass neg atoms c`. -/
theorem matchCompiledCharClass_compileCharClass (neg : Bool) (atoms : List CharAtom) (c : Char) :
    matchCompiledCharClass (compileCharClass neg atoms) c = matchCharClass neg atoms c := by
  let stepAtom (a : CharAtom) (st : UInt64 × UInt64 × Array CompiledCharAtom) :
      UInt64 × UInt64 × Array CompiledCharAtom :=
    let lo := st.1
    let hi := st.2.1
    let out := st.2.2
    match a with
    | .single ch =>
      let v := ch.val.toNat
      if v < 64 then (lo ||| 1 <<< v.toUInt64, hi, out)
      else if v < 128 then (lo, hi ||| 1 <<< (v - 64).toUInt64, out)
      else (lo, hi, out.push (.single ch))
    | .range l h =>
      let lv := l.val.toNat
      let hv := h.val.toNat
      let (lo', hi') :=
        if lv < 128 then
          let hiEnd := min hv 127
          (List.range' lv (hiEnd + 1 - lv) 1).foldl (fun (lo0, hi0) v =>
            if v < 64 then (lo0 ||| 1 <<< v.toUInt64, hi0)
            else (lo0, hi0 ||| 1 <<< (v - 64).toUInt64)) (lo, hi)
        else (lo, hi)
      let out' := if hv ≥ 128 then out.push (.range l.val h.val) else out
      (lo', hi', out')
    | .digit false => (lo ||| asciiDigitMask.1, hi ||| asciiDigitMask.2, out)
    | .digit true => (lo ||| ~~~asciiDigitMask.1, hi ||| ~~~asciiDigitMask.2, out.push .alwaysNonAscii)
    | .word false => (lo ||| asciiWordMask.1, hi ||| asciiWordMask.2, out)
    | .word true => (lo ||| ~~~asciiWordMask.1, hi ||| ~~~asciiWordMask.2, out.push .alwaysNonAscii)
    | .space false => (lo ||| asciiSpaceMask.1, hi ||| asciiSpaceMask.2, out.push (.space false))
    | .space true => (lo ||| ~~~asciiSpaceMask.1, hi ||| ~~~asciiSpaceMask.2, out.push (.space true))
    | .unicodeProp name n =>
      let resolved := Unicode.resolveProperty name
      let (lo', hi') :=
        match resolved with
        | some p =>
          let lo1 := (List.range' 0 64 1).foldl (fun lo0 i =>
            if xor (Unicode.matchResolvedProperty p (Char.ofNat i)) n = true then
              lo0 ||| 1 <<< i.toUInt64
            else lo0) lo
          let hi1 := (List.range' 0 64 1).foldl (fun hi0 i =>
            if xor (Unicode.matchResolvedProperty p (Char.ofNat (i + 64))) n = true then
              hi0 ||| 1 <<< i.toUInt64
            else hi0) hi
          (lo1, hi1)
        | none => (lo, hi)
      (lo', hi', out.push (.unicodeProp resolved n))
  have hstep_ascii : ∀ (a : CharAtom) (lo hi : UInt64) (out : Array CompiledCharAtom),
      c.val < 0x80 →
      let r := stepAtom a (lo, hi, out)
      (if c.val < 64 then ((r.1 >>> c.val.toUInt64) &&& 1 == 1)
       else ((r.2.1 >>> (c.val - 64).toUInt64) &&& 1 == 1)) =
      ((if c.val < 64 then ((lo >>> c.val.toUInt64) &&& 1 == 1)
        else ((hi >>> (c.val - 64).toUInt64) &&& 1 == 1)) || matchAtom a c) := by
    intro a lo hi out hc
    have hnat : c.val.toNat < 128 := hc
    have hchar : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
    cases a with
    | single ch =>
      dsimp only [stepAtom, matchAtom]
      by_cases h1 : ch.val.toNat < 64
      · simp only [h1, ↓reduceIte]
        by_cases hc64 : c.val < 64
        · have hcv : c.val.toNat < 64 := hc64
          have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
          simp only [hc64, ↓reduceIte, hto]
          rw [ui64_bit_test_shift_or lo ch.val.toNat c.val.toNat h1 hcv]
          have heq : decide (c.val.toNat = ch.val.toNat) = (c == ch) := by
            by_cases h : c = ch
            · subst h; simp
            · have hne : c.val.toNat ≠ ch.val.toNat := fun hn => h (Char.ext (UInt32.toNat_inj.mp hn))
              rw [decide_eq_false hne, beq_false_of_ne h]
          rw [heq]
        · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
          have hne : (c == ch) = false := beq_false_of_ne (fun h => by subst h; omega)
          simp [hc64, hne]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ch.val.toNat < 128
        · simp only [h2, ↓reduceIte]
          by_cases hc64 : c.val < 64
          · have hcv : c.val.toNat < 64 := hc64
            have hne : (c == ch) = false := beq_false_of_ne (fun h => by subst h; omega)
            simp [hc64, hne]
          · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
            have hcv : c.val.toNat - 64 < 64 := by omega
            have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
            have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
            have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
              rw [u32_toUInt64_eq_nat, hsub]
            simp only [hc64, ↓reduceIte, hto]
            rw [ui64_bit_test_shift_or hi (ch.val.toNat - 64) (c.val.toNat - 64) (by omega) hcv]
            have heq : decide (c.val.toNat - 64 = ch.val.toNat - 64) = (c == ch) := by
              by_cases h : c = ch
              · subst h; simp
              · have hne : c.val.toNat ≠ ch.val.toNat := fun hn => h (Char.ext (UInt32.toNat_inj.mp hn))
                have hne2 : c.val.toNat - 64 ≠ ch.val.toNat - 64 := by omega
                rw [decide_eq_false hne2, beq_false_of_ne h]
            rw [heq]
        · have hne : (c == ch) = false := beq_false_of_ne (fun h => by subst h; omega)
          simp only [h2, ↓reduceIte, hne, Bool.or_false]
    | range l h =>
      dsimp only [stepAtom, matchAtom]
      by_cases hlv : l.val.toNat < 128
      · simp only [hlv, ↓reduceIte]
        have hbound : ∀ x ∈ List.range' l.val.toNat (min h.val.toNat 127 + 1 - l.val.toNat) 1, x < 128 := by
          intro x hx
          rcases List.mem_range'.mp hx with ⟨k, hk, rfl⟩
          omega
        rw [foldl_range_loHi _ lo hi hbound c hc]
        congr 1
        cases hcond : (l.val ≤ c.val && c.val ≤ h.val) with
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hle1 : l.val.toNat ≤ c.val.toNat := hcond.1
          have hle2 : c.val.toNat ≤ h.val.toNat := hcond.2
          exact List.any_eq_true.mpr ⟨c.val.toNat,
            List.mem_range'.mpr ⟨c.val.toNat - l.val.toNat, by omega, by omega⟩, beq_self_eq_true _⟩
        | false =>
          apply List.any_eq_false.mpr
          intro x hx
          rcases List.mem_range'.mp hx with ⟨k, hk, rfl⟩
          by_cases hxc : l.val.toNat + 1 * k = c.val.toNat
          · have hle1 : l.val ≤ c.val := by change l.val.toNat ≤ c.val.toNat; omega
            have hle2 : c.val ≤ h.val := by change c.val.toNat ≤ h.val.toNat; omega
            simp [hle1, hle2] at hcond
          · rw [beq_false_of_ne hxc]; decide
      · have hf : (l.val ≤ c.val && c.val ≤ h.val) = false := by
          have hgt : ¬(l.val ≤ c.val) := by
            change ¬(l.val.toNat ≤ c.val.toNat); omega
          simp [hgt]
        simp only [hlv, ↓reduceIte, hf, Bool.or_false]
    | digit b =>
      cases b with
      | false =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isAsciiDigit false c hc
        dsimp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      | true =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isAsciiDigit true c hc
        dsimp only [↓reduceIte] at h
        exact h
    | word b =>
      cases b with
      | false =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isAsciiWord false c hc
        dsimp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      | true =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isAsciiWord true c hc
        dsimp only [↓reduceIte] at h
        exact h
    | space b =>
      cases b with
      | false =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isEcmaSpace false c hc
        dsimp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      | true =>
        dsimp only [stepAtom, matchAtom]
        have h := testBit_or_mask_eq lo hi isEcmaSpace true c hc
        dsimp only [↓reduceIte] at h
        exact h
    | unicodeProp name n =>
      dsimp only [stepAtom, matchAtom]
      unfold Unicode.matchProperty
      cases hres : Unicode.resolveProperty name with
      | none => simp
      | some p =>
        simp only [Option.map_some]
        by_cases hc64 : c.val < 64
        · have hcv : c.val.toNat < 64 := hc64
          have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
          simp only [hc64, ↓reduceIte, hto]
          rw [foldl_list_setBit (List.range' 0 64 1) (fun i => xor (Unicode.matchResolvedProperty p (Char.ofNat i)) n)
              lo (fun i hi => by rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩; omega) c.val.toNat hcv]
          congr 1
          cases hpv : xor (Unicode.matchResolvedProperty p c) n with
          | true =>
            exact List.any_eq_true.mpr ⟨c.val.toNat,
              List.mem_range'.mpr ⟨c.val.toNat, hcv, by omega⟩, by simp only [decide_true, Bool.true_and, hchar, hpv]⟩
          | false =>
            exact List.any_eq_false.mpr fun i _ => by
              by_cases hci : c.val.toNat = i
              · subst hci; simp only [decide_true, Bool.true_and, hchar, hpv]; decide
              · simp only [decide_eq_false hci, Bool.false_and]; decide
        · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
          have hcv : c.val.toNat - 64 < 64 := by omega
          have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
          have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
          have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
            rw [u32_toUInt64_eq_nat, hsub]
          simp only [hc64, ↓reduceIte, hto]
          rw [foldl_list_setBit (List.range' 0 64 1) (fun i => xor (Unicode.matchResolvedProperty p (Char.ofNat (i + 64))) n)
              hi (fun i hi => by rcases List.mem_range'.mp hi with ⟨k, hk, rfl⟩; omega) (c.val.toNat - 64) hcv]
          congr 1
          have hadd : c.val.toNat - 64 + 64 = c.val.toNat := by omega
          cases hpv : xor (Unicode.matchResolvedProperty p c) n with
          | true =>
            exact List.any_eq_true.mpr ⟨c.val.toNat - 64,
              List.mem_range'.mpr ⟨c.val.toNat - 64, hcv, by omega⟩,
              by simp only [decide_true, Bool.true_and, hadd, hchar, hpv]⟩
          | false =>
            exact List.any_eq_false.mpr fun i _ => by
              by_cases hci : c.val.toNat - 64 = i
              · rw [← hci]; simp only [decide_true, Bool.true_and, hadd, hchar, hpv]; decide
              · simp only [decide_eq_false hci, Bool.false_and]; decide
  have hstep_nonAscii : ∀ (a : CharAtom) (lo hi : UInt64) (out : Array CompiledCharAtom),
      ¬(c.val < 0x80) →
      let r := stepAtom a (lo, hi, out)
      matchNonAsciiAtoms r.2.2 c 0 = (matchNonAsciiAtoms out c 0 || matchAtom a c) := by
    intro a lo hi out hna
    have hge128 : 128 ≤ c.val.toNat := by
      change ¬(c.val.toNat < 128) at hna; omega
    have hnotDigit : isAsciiDigit c = false := by
      unfold isAsciiDigit
      have : ¬(c ≤ '9') := by change ¬(c.val.toNat ≤ 57); omega
      simp [this]
    have hnotWord : isAsciiWord c = false := by
      unfold isAsciiWord
      have h1 : ¬(c ≤ 'z') := by change ¬(c.val.toNat ≤ 122); omega
      have h2 : ¬(c ≤ 'Z') := by change ¬(c.val.toNat ≤ 90); omega
      have h3 : ¬(c ≤ '9') := by change ¬(c.val.toNat ≤ 57); omega
      have h_ : '_'.val.toNat = 95 := rfl
      have h4 : (c == '_') = false := beq_false_of_ne (fun h => by subst h; omega)
      simp [h1, h2, h3, h4]
    have hpush : ∀ (x : CompiledCharAtom),
        matchNonAsciiAtoms (out.push x) c 0 = (matchNonAsciiAtoms out c 0 || matchCompiledAtom x c) := by
      intro x
      cases h : (matchNonAsciiAtoms out c 0 || matchCompiledAtom x c) with
      | true =>
        rw [matchNonAsciiAtoms_zero_iff]
        rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
        · rcases (matchNonAsciiAtoms_zero_iff out c).mp h1 with ⟨y, hy, hmy⟩
          exact ⟨y, by simp [hy], hmy⟩
        · exact ⟨x, by simp, h2⟩
      | false =>
        rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
        cases hres : matchNonAsciiAtoms (out.push x) c 0 with
        | false => rfl
        | true =>
          rcases (matchNonAsciiAtoms_zero_iff (out.push x) c).mp hres with ⟨y, hy, hmy⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · have := (matchNonAsciiAtoms_zero_iff out c).mpr ⟨y, hy, hmy⟩
            rw [this] at h1; cases h1
          · rw [h2] at hmy; cases hmy
    cases a with
    | single ch =>
      dsimp only [stepAtom, matchAtom]
      by_cases h1 : ch.val.toNat < 64
      · have hne : (c == ch) = false := beq_false_of_ne (fun h => by subst h; omega)
        simp only [h1, ↓reduceIte, hne, Bool.or_false]
      · by_cases h2 : ch.val.toNat < 128
        · have hne : (c == ch) = false := beq_false_of_ne (fun h => by subst h; omega)
          simp only [h1, h2, ↓reduceIte, hne, Bool.or_false]
        · simp only [h1, h2, ↓reduceIte]
          rw [hpush]; rfl
    | range l h =>
      have hout : (stepAtom (.range l h) (lo, hi, out)).2.2 =
          if h.val.toNat ≥ 128 then out.push (.range l.val h.val) else out := rfl
      dsimp only
      rw [hout]
      dsimp only [matchAtom]
      by_cases hhv : h.val.toNat ≥ 128
      · simp only [hhv, ↓reduceIte]
        rw [hpush]; rfl
      · have hf : (l.val ≤ c.val && c.val ≤ h.val) = false := by
          have : ¬(c.val ≤ h.val) := by change ¬(c.val.toNat ≤ h.val.toNat); omega
          simp [this]
        simp only [hhv, ↓reduceIte, hf, Bool.or_false]
    | digit b =>
      cases b with
      | false => simp [stepAtom, matchAtom, hnotDigit]
      | true => simp [stepAtom, matchAtom, hnotDigit, hpush, matchCompiledAtom]
    | word b =>
      cases b with
      | false => simp [stepAtom, matchAtom, hnotWord]
      | true => simp [stepAtom, matchAtom, hnotWord, hpush, matchCompiledAtom]
    | space b =>
      cases b <;> simp [stepAtom, matchAtom, hpush, matchCompiledAtom]
    | unicodeProp name n =>
      dsimp only [stepAtom, matchAtom]
      have hout : (stepAtom (.unicodeProp name n) (lo, hi, out)).2.2 =
          out.push (.unicodeProp (Unicode.resolveProperty name) n) := rfl
      change matchNonAsciiAtoms (stepAtom (.unicodeProp name n) (lo, hi, out)).2.2 c 0 = _
      rw [hout, hpush]
      simp only [matchCompiledAtom, Unicode.matchProperty]
      cases Unicode.resolveProperty name <;> rfl
  have hfold_eval : ∀ (xs : List CharAtom) (lo hi : UInt64) (out : Array CompiledCharAtom),
      let r := xs.foldl (fun st a => stepAtom a st) (lo, hi, out)
      (c.val < 0x80 →
        (if c.val < 64 then ((r.1 >>> c.val.toUInt64) &&& 1 == 1)
         else ((r.2.1 >>> (c.val - 64).toUInt64) &&& 1 == 1)) =
        ((if c.val < 64 then ((lo >>> c.val.toUInt64) &&& 1 == 1)
          else ((hi >>> (c.val - 64).toUInt64) &&& 1 == 1)) || xs.any (matchAtom · c))) ∧
      (¬(c.val < 0x80) →
        matchNonAsciiAtoms r.2.2 c 0 = (matchNonAsciiAtoms out c 0 || xs.any (matchAtom · c))) := by
    intro xs
    induction xs with
    | nil => intro lo hi out; exact ⟨fun _ => by simp, fun _ => by simp⟩
    | cons a rest ih =>
      intro lo hi out
      simp only [List.foldl_cons, List.any_cons]
      have ⟨ihA, ihN⟩ := ih (stepAtom a (lo, hi, out)).1 (stepAtom a (lo, hi, out)).2.1 (stepAtom a (lo, hi, out)).2.2
      refine ⟨fun hc => ?_, fun hna => ?_⟩
      · rw [ihA hc, hstep_ascii a lo hi out hc, Bool.or_assoc]
      · rw [ihN hna, hstep_nonAscii a lo hi out hna, Bool.or_assoc]
  have hcc_eq : compileCharClass neg atoms =
      let r := atoms.foldl (fun st a => stepAtom a st) (0, 0, #[])
      { asciiLo := if neg then ~~~r.1 else r.1
        asciiHi := if neg then ~~~r.2.1 else r.2.1
        neg := neg
        nonAsciiAtoms := r.2.2 } := by
    unfold compileCharClass
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [forIn_id_eq_foldl (g := fun st a => stepAtom a st)]
    · cases neg <;> rfl
    · intro a s
      cases a with
      | single ch =>
        dsimp only [stepAtom]
        split <;> try rfl
        split <;> rfl
      | range l h =>
        dsimp only [stepAtom]
        by_cases hlv : l.val.toNat < 128
        · simp only [hlv, ↓reduceIte]
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          have hlen : [l.val.toNat : min h.val.toNat 127 + 1].size = min h.val.toNat 127 + 1 - l.val.toNat := by
            simp [Std.Legacy.Range.size]
          rw [hlen]
          rw [forIn_id_eq_foldl (g := fun (p : UInt64 × UInt64) v =>
              if v < 64 then (p.1 ||| 1 <<< v.toUInt64, p.2) else (p.1, p.2 ||| 1 <<< (v - 64).toUInt64))]
          · split <;> rfl
          · intro v p; split <;> rfl
        · simp only [hlv, ↓reduceIte]
          split <;> rfl
      | digit b => cases b <;> rfl
      | word b => cases b <;> rfl
      | space b => cases b <;> rfl
      | unicodeProp name n =>
        dsimp only [stepAtom]
        cases hres : Unicode.resolveProperty name with
        | none => rfl
        | some p =>
          dsimp only
          rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
          have hsize64 : [:64].size = 64 := rfl
          rw [hsize64]
          rw [forIn_id_eq_foldl (g := fun lo0 i =>
                if xor (Unicode.matchResolvedProperty p (Char.ofNat i)) n = true then
                  lo0 ||| 1 <<< i.toUInt64 else lo0)]
          · rw [forIn_id_eq_foldl (g := fun hi0 i =>
                  if xor (Unicode.matchResolvedProperty p (Char.ofNat (i + 64))) n = true then
                    hi0 ||| 1 <<< i.toUInt64 else hi0)]
            intro i hi0; split <;> rfl
          · intro i lo0; split <;> rfl
  rw [hcc_eq]
  unfold matchCompiledCharClass matchCharClass
  dsimp only
  have ⟨hA, hN⟩ := hfold_eval atoms 0 0 #[]
  by_cases hc : c.val < 0x80
  · simp only [hc, ↓reduceIte]
    have hA' := hA hc
    have hzero : (if c.val < 64 then (((0 : UInt64) >>> c.val.toUInt64) &&& 1 == 1)
        else (((0 : UInt64) >>> (c.val - 64).toUInt64) &&& 1 == 1)) = false := by
      by_cases hc64 : c.val < 64
      · have hcv : c.val.toNat < 64 := hc64
        have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
        simp only [hc64, ↓reduceIte, hto, u64_zero_testBit _ hcv]
      · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
        have hcv : c.val.toNat - 64 < 64 := by
          have : c.val.toNat < 128 := hc; omega
        have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
        have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
        have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
          rw [u32_toUInt64_eq_nat, hsub]
        simp only [hc64, ↓reduceIte, hto, u64_zero_testBit _ hcv]
    rw [hzero, Bool.false_or] at hA'
    cases neg with
    | false => simpa using hA'
    | true =>
      simp only [↓reduceIte]
      by_cases hc64 : c.val < 64
      · have hcv : c.val.toNat < 64 := hc64
        have hto : c.val.toUInt64 = c.val.toNat.toUInt64 := u32_toUInt64_eq_nat c.val
        simp only [hc64, ↓reduceIte] at hA' ⊢
        rw [hto, ui64_bit_test_compl _ _ hcv, ← hto, hA']
      · have hge : 64 ≤ c.val.toNat := by change ¬(c.val.toNat < 64) at hc64; omega
        have hcv : c.val.toNat - 64 < 64 := by
          have : c.val.toNat < 128 := hc; omega
        have hgeU : (64 : UInt32) ≤ c.val := by change (64 : UInt32).toNat ≤ c.val.toNat; exact hge
        have hsub : (c.val - 64).toNat = c.val.toNat - 64 := UInt32.toNat_sub_of_le c.val 64 hgeU
        have hto : (c.val - 64).toUInt64 = (c.val.toNat - 64).toUInt64 := by
          rw [u32_toUInt64_eq_nat, hsub]
        simp only [hc64, ↓reduceIte] at hA' ⊢
        rw [hto, ui64_bit_test_compl _ _ hcv, ← hto, hA']
  · simp only [hc, ↓reduceIte]
    have hN' := hN hc
    have hempty : matchNonAsciiAtoms #[] c 0 = false := by rw [matchNonAsciiAtoms]; simp
    rw [hempty, Bool.false_or] at hN'
    rw [hN']

/-! ### 3. NFA Transition Semantics & Thompson Compiler Correctness -/

/-- Single epsilon (non-consuming) NFA transition at character offset `pos`. -/
def NfaEpsStep (instrs : Array NfaInstr) (chars : Array Char) (pos u v : Nat) : Prop :=
  ∃ hu : u < instrs.size,
    match instrs[u] with
    | .jump nxt => v = nxt
    | .split a b => v = a ∨ v = b
    | .assertStart nxt => pos = 0 ∧ v = nxt
    | .assertEnd nxt => pos = chars.size ∧ v = nxt
    | .assertWordBoundary neg nxt => xor (isWordBoundaryAt chars pos) neg = true ∧ v = nxt
    | .accept | .char _ _ | .any _ | .charClass _ _ => False

/-- Single character-consuming NFA transition on character `ch`. -/
def NfaCharStep (instrs : Array NfaInstr) (ch : Char) (u v : Nat) : Prop :=
  ∃ hu : u < instrs.size,
    match instrs[u] with
    | .char c nxt => ch = c ∧ v = nxt
    | .any nxt => isLineTerminator ch = false ∧ v = nxt
    | .charClass cc nxt => matchCompiledCharClass cc ch = true ∧ v = nxt
    | .accept | .jump _ | .split _ _ | .assertStart _ | .assertEnd _ | .assertWordBoundary _ _ => False

/-- Reflexive-transitive closure of `NfaEpsStep` at a fixed character position `pos`. -/
inductive NfaEpsReach (instrs : Array NfaInstr) (chars : Array Char) (pos : Nat) :
    Nat → Nat → Prop where
  | refl (u : Nat) : NfaEpsReach instrs chars pos u u
  | step {u v w : Nat} (he : NfaEpsStep instrs chars pos u v)
      (hrest : NfaEpsReach instrs chars pos v w) :
      NfaEpsReach instrs chars pos u w

theorem nfaEpsReach_trans {instrs : Array NfaInstr} {chars : Array Char} {pos u v w : Nat}
    (h1 : NfaEpsReach instrs chars pos u v) (h2 : NfaEpsReach instrs chars pos v w) :
    NfaEpsReach instrs chars pos u w := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact .step he (ih h2)

/-- Full NFA execution path from `(u, i)` to `(v, j)`. -/
inductive NfaPath (instrs : Array NfaInstr) (chars : Array Char) :
    Nat → Nat → Nat → Nat → Prop where
  | refl (u i : Nat) (hi : i ≤ chars.size) :
      NfaPath instrs chars u i u i
  | eps {u v w i j : Nat} (he : NfaEpsStep instrs chars i u v)
      (hrest : NfaPath instrs chars v i w j) :
      NfaPath instrs chars u i w j
  | step {u v w i j : Nat} (hi : i < chars.size) (hc : NfaCharStep instrs chars[i] u v)
      (hrest : NfaPath instrs chars v (i + 1) w j) :
      NfaPath instrs chars u i w j

theorem nfaPath_bounds {instrs : Array NfaInstr} {chars : Array Char} {u i v j : Nat}
    (hp : NfaPath instrs chars u i v j) : i ≤ j ∧ j ≤ chars.size := by
  induction hp with
  | refl _ _ hi => exact ⟨Nat.le_refl _, hi⟩
  | eps _ _ ih => exact ih
  | step _ _ _ ih => exact ⟨Nat.le_trans (Nat.le_succ _) ih.1, ih.2⟩

theorem nfaPath_trans {instrs : Array NfaInstr} {chars : Array Char} {u i v m w j : Nat}
    (h1 : NfaPath instrs chars u i v m) (h2 : NfaPath instrs chars v m w j) :
    NfaPath instrs chars u i w j := by
  induction h1 with
  | refl _ _ _ => exact h2
  | eps he _ ih => exact .eps he (ih h2)
  | step hi hc _ ih => exact .step hi hc (ih h2)

theorem nfaPath_of_epsReach {instrs : Array NfaInstr} {chars : Array Char} {u v i : Nat}
    (he : NfaEpsReach instrs chars i u v) (hi : i ≤ chars.size) :
    NfaPath instrs chars u i v i := by
  induction he with
  | refl _ => exact .refl _ _ hi
  | step hstep _ ih => exact .eps hstep ih

/-- Fragment-local NFA path of exact length `len`, where every transition originates from
a state inside `[lo, hi)`. -/
inductive InFragPathLen (G : Array NfaInstr) (chars : Array Char) (lo hi : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | refl (u i : Nat) (hi_le : i ≤ chars.size) :
      InFragPathLen G chars lo hi 0 u i u i
  | eps {n u v w i j : Nat} (hu : lo ≤ u ∧ u < hi)
      (he : NfaEpsStep G chars i u v)
      (hrest : InFragPathLen G chars lo hi n v i w j) :
      InFragPathLen G chars lo hi (n + 1) u i w j
  | step {n u v w i j : Nat} (hu : lo ≤ u ∧ u < hi)
      (hi_lt : i < chars.size) (hc : NfaCharStep G chars[i] u v)
      (hrest : InFragPathLen G chars lo hi n v (i + 1) w j) :
      InFragPathLen G chars lo hi (n + 1) u i w j

/-- Fragment-local NFA path (existentially quantified over step count). -/
abbrev InFragPath (G : Array NfaInstr) (chars : Array Char) (lo hi u i v j : Nat) : Prop :=
  ∃ len, InFragPathLen G chars lo hi len u i v j

theorem inFragPathLen_bounds {G : Array NfaInstr} {chars : Array Char} {lo hi n u i v j : Nat}
    (hp : InFragPathLen G chars lo hi n u i v j) : i ≤ j ∧ j ≤ chars.size := by
  induction hp with
  | refl _ _ hi_le => exact ⟨Nat.le_refl _, hi_le⟩
  | eps _ _ _ ih => exact ih
  | step _ _ _ _ ih => exact ⟨Nat.le_trans (Nat.le_succ _) ih.1, ih.2⟩

theorem inFragPathLen_mono {G : Array NfaInstr} {chars : Array Char}
    {lo hi lo' hi' n u i v j : Nat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hp : InFragPathLen G chars lo hi n u i v j) :
    InFragPathLen G chars lo' hi' n u i v j := by
  induction hp with
  | refl _ _ hi_le => exact .refl _ _ hi_le
  | eps hu he _ ih => exact .eps ⟨Nat.le_trans hlo hu.1, Nat.lt_of_lt_of_le hu.2 hhi⟩ he ih
  | step hu hlt hc _ ih => exact .step ⟨Nat.le_trans hlo hu.1, Nat.lt_of_lt_of_le hu.2 hhi⟩ hlt hc ih

theorem inFragPath_mono {G : Array NfaInstr} {chars : Array Char}
    {lo hi lo' hi' u i v j : Nat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hp : InFragPath G chars lo hi u i v j) :
    InFragPath G chars lo' hi' u i v j :=
  let ⟨n, hn⟩ := hp; ⟨n, inFragPathLen_mono hlo hhi hn⟩

theorem inFragPathLen_trans {G : Array NfaInstr} {chars : Array Char}
    {lo hi n1 n2 u i v m w j : Nat}
    (h1 : InFragPathLen G chars lo hi n1 u i v m)
    (h2 : InFragPathLen G chars lo hi n2 v m w j) :
    InFragPathLen G chars lo hi (n1 + n2) u i w j := by
  induction h1 with
  | refl _ _ _ => simpa using h2
  | eps hu he _ ih =>
    rw [Nat.succ_add]
    exact .eps hu he (ih h2)
  | step hu hlt hc _ ih =>
    rw [Nat.succ_add]
    exact .step hu hlt hc (ih h2)

theorem inFragPath_trans {G : Array NfaInstr} {chars : Array Char}
    {lo hi u i v m w j : Nat}
    (h1 : InFragPath G chars lo hi u i v m)
    (h2 : InFragPath G chars lo hi v m w j) :
    InFragPath G chars lo hi u i w j :=
  let ⟨n1, h1⟩ := h1; let ⟨n2, h2⟩ := h2; ⟨n1 + n2, inFragPathLen_trans h1 h2⟩

theorem inFragPathLen_to_nfaPath {G : Array NfaInstr} {chars : Array Char}
    {lo hi n u i v j : Nat}
    (hp : InFragPathLen G chars lo hi n u i v j) :
    NfaPath G chars u i v j := by
  induction hp with
  | refl _ _ hi_le => exact .refl _ _ hi_le
  | eps _ he _ ih => exact .eps he ih
  | step _ hlt hc _ ih => exact .step hlt hc ih

theorem inFragPathLen_out_eq_refl {G : Array NfaInstr} {chars : Array Char}
    {lo hi n u i w j : Nat}
    (hout : ¬(lo ≤ u ∧ u < hi))
    (hp : InFragPathLen G chars lo hi n u i w j) :
    n = 0 ∧ u = w ∧ i = j ∧ j ≤ chars.size := by
  cases hp with
  | refl _ _ hi_le => exact ⟨rfl, rfl, rfl, hi_le⟩
  | eps hu _ _ => exact absurd hu hout
  | step hu _ _ _ => exact absurd hu hout

/-- Two instruction arrays agree on the half-open slice `[lo, hi)`. -/
def ArraySliceEq (G1 G2 : Array NfaInstr) (lo hi : Nat) : Prop :=
  hi ≤ G1.size ∧ hi ≤ G2.size ∧
    ∀ k, lo ≤ k → k < hi → ∀ (h1 : k < G1.size) (h2 : k < G2.size), G1[k] = G2[k]

theorem arraySliceEq_symm {G1 G2 : Array NfaInstr} {lo hi : Nat}
    (h : ArraySliceEq G1 G2 lo hi) : ArraySliceEq G2 G1 lo hi :=
  ⟨h.2.1, h.1, fun k hlo hhi h2 h1 => (h.2.2 k hlo hhi h1 h2).symm⟩

theorem arraySliceEq_trans {G1 G2 G3 : Array NfaInstr} {lo hi : Nat}
    (h12 : ArraySliceEq G1 G2 lo hi) (h23 : ArraySliceEq G2 G3 lo hi) :
    ArraySliceEq G1 G3 lo hi :=
  ⟨h12.1, h23.2.1, fun k hlo hhi h1 h3 =>
    have h2 : k < G2.size := Nat.lt_of_lt_of_le hhi h12.2.1
    (h12.2.2 k hlo hhi h1 h2).trans (h23.2.2 k hlo hhi h2 h3)⟩

theorem arraySliceEq_sub {G1 G2 : Array NfaInstr} {lo hi lo' hi' : Nat}
    (h : ArraySliceEq G1 G2 lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    ArraySliceEq G1 G2 lo' hi' :=
  ⟨Nat.le_trans hhi h.1, Nat.le_trans hhi h.2.1,
   fun k hk1 hk2 h1 h2 => h.2.2 k (Nat.le_trans hlo hk1) (Nat.lt_of_lt_of_le hk2 hhi) h1 h2⟩

theorem arraySliceEq_push {arr : Array NfaInstr} {ins : NfaInstr} {lo hi : Nat}
    (hhi : hi ≤ arr.size) : ArraySliceEq arr (arr.push ins) lo hi :=
  ⟨hhi, by simp; omega, fun k _ hlt h1 h2 => by
    rw [Array.getElem_push_lt h1]⟩

theorem arraySliceEq_set_out {arr : Array NfaInstr} {idx : Nat} {ins : NfaInstr} {lo hi : Nat}
    (hhi : hi ≤ arr.size) (hout : idx < lo ∨ hi ≤ idx) :
    ArraySliceEq arr (arr.set! idx ins) lo hi := by
  refine ⟨hhi, by rw [Array.size_set!]; exact hhi, fun k hlo hlt h1 h2 => ?_⟩
  have hne : idx ≠ k := by omega
  by_cases hidx : idx < arr.size
  · simp [Array.set!, Array.setIfInBounds, hidx]
    exact (Array.getElem_set_ne (xs := arr) (i := idx) (j := k) (v := ins) hidx h1 hne).symm
  · simp [Array.set!, Array.setIfInBounds, hidx]

theorem inFragPathLen_congr {G1 G2 : Array NfaInstr} {chars : Array Char}
    {lo hi n u i v j : Nat}
    (heq : ArraySliceEq G1 G2 lo hi)
    (hp : InFragPathLen G1 chars lo hi n u i v j) :
    InFragPathLen G2 chars lo hi n u i v j := by
  induction hp with
  | refl _ _ hi_le => exact .refl _ _ hi_le
  | @eps _ u v _ _ _ hu he _ ih =>
    rcases he with ⟨h1, hstep⟩
    have h2 : u < G2.size := Nat.lt_of_lt_of_le hu.2 heq.2.1
    have hget : G1[u] = G2[u] := heq.2.2 u hu.1 hu.2 h1 h2
    refine .eps hu ⟨h2, ?_⟩ ih
    rw [← hget]; exact hstep
  | @step _ u v _ _ _ hu hlt hc _ ih =>
    rcases hc with ⟨h1, hstep⟩
    have h2 : u < G2.size := Nat.lt_of_lt_of_le hu.2 heq.2.1
    have hget : G1[u] = G2[u] := heq.2.2 u hu.1 hu.2 h1 h2
    refine .step hu hlt ⟨h2, ?_⟩ ih
    rw [← hget]; exact hstep

theorem inFragPath_congr {G1 G2 : Array NfaInstr} {chars : Array Char}
    {lo hi u i v j : Nat}
    (heq : ArraySliceEq G1 G2 lo hi) :
    InFragPath G1 chars lo hi u i v j ↔ InFragPath G2 chars lo hi u i v j :=
  ⟨fun ⟨n, h⟩ => ⟨n, inFragPathLen_congr heq h⟩,
   fun ⟨n, h⟩ => ⟨n, inFragPathLen_congr (arraySliceEq_symm heq) h⟩⟩

/-- All outgoing targets of instruction `ins` lie in `[lo, hi) ∪ {e1, e2}`. -/
def InstrTargetsIn2 (ins : NfaInstr) (lo hi e1 e2 : Nat) : Prop :=
  let ok (t : Nat) : Prop := (lo ≤ t ∧ t < hi) ∨ t = e1 ∨ t = e2
  match ins with
  | .accept => True
  | .char _ nxt | .any nxt | .charClass _ nxt | .jump nxt
  | .assertStart nxt | .assertEnd nxt | .assertWordBoundary _ nxt => ok nxt
  | .split a b => ok a ∧ ok b

/-- Fragment encapsulation invariant: every state in `[lo, hi)` is non-accepting and
only transitions into `[lo, hi) ∪ {e1, e2}`. -/
def FragmentInv2 (lo hi e1 e2 : Nat) (G : Array NfaInstr) : Prop :=
  hi ≤ G.size ∧
  ∀ k, lo ≤ k → k < hi → ∀ (hk : k < G.size),
    G[k] ≠ .accept ∧ InstrTargetsIn2 G[k] lo hi e1 e2

theorem fragmentInv2_congr {G1 G2 : Array NfaInstr} {lo hi e1 e2 : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G1) (heq : ArraySliceEq G1 G2 lo hi) :
    FragmentInv2 lo hi e1 e2 G2 := by
  refine ⟨heq.2.1, fun k hlo hhi hk2 => ?_⟩
  have hk1 : k < G1.size := Nat.lt_of_lt_of_le hhi hinv.1
  rw [← heq.2.2 k hlo hhi hk1 hk2]
  exact hinv.2 k hlo hhi hk1

private theorem instrTargetsIn2_mono {ins : NfaInstr} {lo hi e1 e2 lo' hi' e1' e2' : Nat}
    (h : InstrTargetsIn2 ins lo hi e1 e2)
    (hmap : ∀ t, (lo ≤ t ∧ t < hi) ∨ t = e1 ∨ t = e2 → (lo' ≤ t ∧ t < hi') ∨ t = e1' ∨ t = e2') :
    InstrTargetsIn2 ins lo' hi' e1' e2' := by
  cases ins with
  | accept => trivial
  | split _ _ => exact ⟨hmap _ h.1, hmap _ h.2⟩
  | char _ _ | any _ | charClass _ _ | jump _
  | assertStart _ | assertEnd _ | assertWordBoundary _ _ => exact hmap _ h

private theorem fragmentInv2_join {G : Array NfaInstr}
    {s0 s1 s2 a1 a2 b1 b2 e1 e2 : Nat}
    (hs01 : s0 ≤ s1) (hs12 : s1 ≤ s2)
    (h1 : FragmentInv2 s0 s1 a1 a2 G)
    (h2 : FragmentInv2 s1 s2 b1 b2 G)
    (ha1 : (s0 ≤ a1 ∧ a1 < s2) ∨ a1 = e1 ∨ a1 = e2)
    (ha2 : (s0 ≤ a2 ∧ a2 < s2) ∨ a2 = e1 ∨ a2 = e2)
    (hb1 : (s0 ≤ b1 ∧ b1 < s2) ∨ b1 = e1 ∨ b1 = e2)
    (hb2 : (s0 ≤ b2 ∧ b2 < s2) ∨ b2 = e1 ∨ b2 = e2) :
    FragmentInv2 s0 s2 e1 e2 G := by
  refine ⟨h2.1, fun k hk1 hk2 hk => ?_⟩
  by_cases hlt : k < s1
  · have ⟨hne, ht⟩ := h1.2 k hk1 hlt hk
    refine ⟨hne, instrTargetsIn2_mono ht fun t h => ?_⟩
    rcases h with ⟨x, y⟩ | rfl | rfl
    · exact Or.inl ⟨x, Nat.lt_of_lt_of_le y hs12⟩
    · exact ha1
    · exact ha2
  · have ⟨hne, ht⟩ := h2.2 k (by omega) hk2 hk
    refine ⟨hne, instrTargetsIn2_mono ht fun t h => ?_⟩
    rcases h with ⟨x, y⟩ | rfl | rfl
    · exact Or.inl ⟨Nat.le_trans hs01 x, y⟩
    · exact hb1
    · exact hb2

theorem fragmentInv2_eps_target {G : Array NfaInstr} {chars : Array Char}
    {lo hi e1 e2 pos u v : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G) (hu : lo ≤ u ∧ u < hi)
    (he : NfaEpsStep G chars pos u v) :
    (lo ≤ v ∧ v < hi) ∨ v = e1 ∨ v = e2 := by
  rcases he with ⟨hk, hstep⟩
  have ht := (hinv.2 u hu.1 hu.2 hk).2
  dsimp only [InstrTargetsIn2] at ht
  cases hins : G[u] with
  | accept => rw [hins] at hstep; exact False.elim hstep
  | char _ _ => rw [hins] at hstep; exact False.elim hstep
  | any _ => rw [hins] at hstep; exact False.elim hstep
  | charClass _ _ => rw [hins] at hstep; exact False.elim hstep
  | jump nxt =>
    rw [hins] at hstep ht
    subst hstep; exact ht
  | split a b =>
    rw [hins] at hstep ht
    rcases hstep with rfl | rfl
    · exact ht.1
    · exact ht.2
  | assertStart nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht
  | assertEnd nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht
  | assertWordBoundary neg nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht

theorem fragmentInv2_char_target {G : Array NfaInstr} {ch : Char}
    {lo hi e1 e2 u v : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G) (hu : lo ≤ u ∧ u < hi)
    (hc : NfaCharStep G ch u v) :
    (lo ≤ v ∧ v < hi) ∨ v = e1 ∨ v = e2 := by
  rcases hc with ⟨hk, hstep⟩
  have ht := (hinv.2 u hu.1 hu.2 hk).2
  dsimp only [InstrTargetsIn2] at ht
  cases hins : G[u] with
  | char _ nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht
  | any nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht
  | charClass _ nxt =>
    rw [hins] at hstep ht
    rcases hstep with ⟨_, rfl⟩; exact ht
  | accept | jump _ | split _ _ | assertStart _ | assertEnd _ | assertWordBoundary _ _ =>
    rw [hins] at hstep; exact False.elim hstep

/-- **Exit-Splitting Lemma (Length-Preserving)**:
Any fragment-local path inside `[lo', hi')` that starts in `[lo, hi) ∪ {e1, e2}` and ends
outside `[lo, hi)` must exit `[lo, hi)` through `e1` or `e2` via an `[lo, hi)`-local prefix. -/
theorem inFragPathLen_split_exit {G : Array NfaInstr} {chars : Array Char}
    {lo hi lo' hi' e1 e2 n u i w j : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G)
    (hu : (lo ≤ u ∧ u < hi) ∨ u = e1 ∨ u = e2)
    (hw : ¬(lo ≤ w ∧ w < hi))
    (hp : InFragPathLen G chars lo' hi' n u i w j) :
    ∃ n1 n2 m e, n1 + n2 = n ∧ (e = e1 ∨ e = e2) ∧
      InFragPathLen G chars lo hi n1 u i e m ∧
      InFragPathLen G chars lo' hi' n2 e m w j := by
  induction hp with
  | refl u i hi_le =>
    rcases hu with hin | he
    · exact absurd hin hw
    · exact ⟨0, 0, i, u, rfl, he, .refl u i hi_le, .refl u i hi_le⟩
  | @eps n u v w i j _ he hrest ih =>
    rcases hu with hin | heu
    · have hv := fragmentInv2_eps_target hinv hin he
      rcases ih hv hw with ⟨n1, n2, m, e, hlen, hee, hp1, hp2⟩
      exact ⟨n1 + 1, n2, m, e, by omega, hee, .eps hin he hp1, hp2⟩
    · have hi_le : i ≤ chars.size :=
        Nat.le_trans (inFragPathLen_bounds hrest).1 (inFragPathLen_bounds hrest).2
      exact ⟨0, n + 1, i, u, by omega, heu, .refl u i hi_le, .eps ‹_› he hrest⟩
  | @step n u v w i j _ hlt hc hrest ih =>
    rcases hu with hin | heu
    · have hv := fragmentInv2_char_target hinv hin hc
      rcases ih hv hw with ⟨n1, n2, m, e, hlen, hee, hp1, hp2⟩
      exact ⟨n1 + 1, n2, m, e, by omega, hee, .step hin hlt hc hp1, hp2⟩
    · exact ⟨0, n + 1, i, u, by omega, heu, .refl u i (Nat.le_of_lt hlt), .step ‹_› hlt hc hrest⟩

/-- Exit-splitting for unrestricted `NfaPath`. -/
theorem nfaPath_split_exit {G : Array NfaInstr} {chars : Array Char}
    {lo hi e1 e2 u i w j : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G)
    (hu : (lo ≤ u ∧ u < hi) ∨ u = e1 ∨ u = e2)
    (hw : ¬(lo ≤ w ∧ w < hi))
    (hp : NfaPath G chars u i w j) :
    ∃ m e, (e = e1 ∨ e = e2) ∧
      InFragPath G chars lo hi u i e m ∧
      NfaPath G chars e m w j := by
  induction hp with
  | refl u i hi_le =>
    rcases hu with hin | he
    · exact absurd hin hw
    · exact ⟨i, u, he, ⟨0, .refl u i hi_le⟩, .refl u i hi_le⟩
  | @eps u v w i j he hrest ih =>
    rcases hu with hin | heu
    · have hv := fragmentInv2_eps_target hinv hin he
      rcases ih hv hw with ⟨m, e, hee, ⟨n1, hp1⟩, hp2⟩
      exact ⟨m, e, hee, ⟨n1 + 1, .eps hin he hp1⟩, hp2⟩
    · have hi_le : i ≤ chars.size :=
        Nat.le_trans (nfaPath_bounds hrest).1 (nfaPath_bounds hrest).2
      exact ⟨i, u, heu, ⟨0, .refl u i hi_le⟩, .eps he hrest⟩
  | @step u v w i j hlt hc hrest ih =>
    rcases hu with hin | heu
    · have hv := fragmentInv2_char_target hinv hin hc
      rcases ih hv hw with ⟨m, e, hee, ⟨n1, hp1⟩, hp2⟩
      exact ⟨m, e, hee, ⟨n1 + 1, .step hin hlt hc hp1⟩, hp2⟩
    · exact ⟨i, u, heu, ⟨0, .refl u i (Nat.le_of_lt hlt)⟩, .step hlt hc hrest⟩

/-- Collapse lemma: when both exits `e1, e2` lie outside `[lo', hi')`, any `[lo', hi')`-path
from `[lo, hi) ∪ {e1, e2}` to `w ∉ [lo, hi)` stays inside `[lo, hi)` and ends at `e1` or `e2`. -/
theorem inFragPathLen_collapse {G : Array NfaInstr} {chars : Array Char}
    {lo hi lo' hi' e1 e2 n u i w j : Nat}
    (hinv : FragmentInv2 lo hi e1 e2 G)
    (he1 : ¬(lo' ≤ e1 ∧ e1 < hi')) (he2 : ¬(lo' ≤ e2 ∧ e2 < hi'))
    (hu : (lo ≤ u ∧ u < hi) ∨ u = e1 ∨ u = e2)
    (hw : ¬(lo ≤ w ∧ w < hi))
    (hp : InFragPathLen G chars lo' hi' n u i w j) :
    (w = e1 ∨ w = e2) ∧ InFragPathLen G chars lo hi n u i w j := by
  rcases inFragPathLen_split_exit hinv hu hw hp with ⟨n1, n2, m, e, hlen, hee, hp1, hp2⟩
  have heout : ¬(lo' ≤ e ∧ e < hi') := by rcases hee with rfl | rfl <;> assumption
  rcases inFragPathLen_out_eq_refl heout hp2 with ⟨rfl, rfl, rfl, _⟩
  have hn : n1 = n := by omega
  subst hn
  exact ⟨hee, hp1⟩

/-- Unbounded loop helper: if `G[loopId] = .split bStart next` with `body` compiled into
`[loopId + 1, hi)` exiting to `loopId`, then `[loopId, hi)` paths from `loopId` to `next`
correspond exactly to `∃ k, RepeatMatches chars body k i j`. -/
private theorem inFragPath_unbounded_loop {G : Array NfaInstr} {chars : Array Char}
    {body : Pattern} {loopId hi bStart next : Nat}
    (hnext : next < loopId)
    (hloop_lt : loopId < G.size)
    (hloop_eq : G[loopId] = .split bStart next)
    (hlo_le : loopId + 1 ≤ hi)
    (hbody_inv : FragmentInv2 (loopId + 1) hi loopId loopId G)
    (hbStart : (loopId + 1 ≤ bStart ∧ bStart < hi) ∨ bStart = loopId)
    (hbody_spec : ∀ i j, InFragPath G chars (loopId + 1) hi bStart i loopId j ↔
        RegexMatches chars body i j) :
    ∀ i j, InFragPath G chars loopId hi loopId i next j ↔
      ∃ k, RepeatMatches chars body k i j := by
  intro i j
  constructor
  · rintro ⟨n, hn⟩
    have hstrong : ∀ (m : Nat), ∀ a b,
        InFragPathLen G chars loopId hi m loopId a next b →
        ∃ k, RepeatMatches chars body k a b := by
      intro m
      refine Nat.strongRecOn m ?_
      intro m ih a b hp
      cases hp with
      | refl _ _ _ => omega
      | @eps n' _ v _ _ _ _ he hrest =>
        rcases he with ⟨hlu, hstep⟩
        rw [hloop_eq] at hstep
        rcases hstep with hv | hv
        · subst hv
          have hsplit := inFragPathLen_split_exit hbody_inv
            (by rcases hbStart with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
            (by omega : ¬(loopId + 1 ≤ next ∧ next < hi)) hrest
          rcases hsplit with ⟨n1, n2, mid, e, hlen, hee, hp1, hp2⟩
          have heq : e = loopId := by rcases hee with rfl | rfl <;> rfl
          subst heq
          have hbm : RegexMatches chars body a mid := (hbody_spec a mid).mp ⟨n1, hp1⟩
          have hlt : n2 < n' + 1 := by omega
          rcases ih n2 hlt mid b hp2 with ⟨k, hk⟩
          exact ⟨k + 1, .succ hbm hk⟩
        · rw [hv] at hrest
          rcases inFragPathLen_out_eq_refl (by omega : ¬(loopId ≤ next ∧ next < hi)) hrest with
            ⟨_, _, rfl, hb⟩
          exact ⟨0, .zero hb⟩
      | step _ _ hc _ =>
        rcases hc with ⟨_, hstep⟩
        rw [hloop_eq] at hstep
        exact False.elim hstep
    exact hstrong n i j hn
  · rintro ⟨k, hk⟩
    let rec go {k a b : Nat} (hr : RepeatMatches chars body k a b) :
        InFragPath G chars loopId hi loopId a next b :=
      match hr with
      | .zero ha =>
        ⟨1, .eps ⟨Nat.le_refl _, by omega⟩ ⟨hloop_lt, by rw [hloop_eq]; exact Or.inr rfl⟩
          (.refl next a ha)⟩
      | .succ (m := m) h1 hrest =>
        let ⟨n1, hp1⟩ := (hbody_spec a m).mpr h1
        let ⟨n2, hp2⟩ := go hrest
        let hp1' := inFragPathLen_mono (by omega) (Nat.le_refl _) hp1
        let hcomb := inFragPathLen_trans hp1' hp2
        ⟨n1 + n2 + 1, .eps ⟨Nat.le_refl _, by omega⟩ ⟨hloop_lt, by rw [hloop_eq]; exact Or.inl rfl⟩ hcomb⟩
    exact go hk

/-- Patterns supported by the Thompson NFA compiler (no backreferences or lookarounds). -/
def NfaSupported : Pattern → Prop
  | .empty | .char _ | .any | .charClass _ _ | .anchorStart | .anchorEnd | .wordBoundary _ => True
  | .group _ body => NfaSupported body
  | .seq ps => ∀ p ∈ ps, NfaSupported p
  | .alt l r => NfaSupported l ∧ NfaSupported r
  | .repeat body _ _ _ => NfaSupported body
  | .backref _ | .lookahead _ _ | .lookbehind _ _ => False

theorem nfaSupported_of_estimate {p : Pattern} {n : Nat} (h : estimateNfaStates p = some n) :
    NfaSupported p := by
  have hstrong : ∀ (sz : Nat) (p : Pattern), sizeOf p ≤ sz →
      (∃ n, estimateNfaStates p = some n) → NfaSupported p := by
    intro sz
    induction sz with
    | zero => intro p hle; cases p <;> simp at hle
    | succ sz' ih =>
      intro p hle ⟨n, hn⟩
      cases p with
      | empty | char _ | any | charClass _ _ | anchorStart | anchorEnd | wordBoundary _ =>
        simp [NfaSupported]
      | backref _ | lookahead _ _ | lookbehind _ _ =>
        simp [estimateNfaStates] at hn
      | group _ body =>
        simp only [Pattern.group.sizeOf_spec] at hle
        simp only [estimateNfaStates] at hn
        simp only [NfaSupported]
        exact ih body (by omega) ⟨n, hn⟩
      | alt l r =>
        simp only [Pattern.alt.sizeOf_spec] at hle
        unfold estimateNfaStates at hn
        simp only [NfaSupported]
        cases hl : estimateNfaStates l with
        | none => simp [hl] at hn
        | some nl =>
          cases hr : estimateNfaStates r with
          | none => simp [hl, hr] at hn
          | some nr =>
            exact ⟨ih l (by omega) ⟨nl, hl⟩, ih r (by omega) ⟨nr, hr⟩⟩
      | «repeat» body min max greedy =>
        simp only [Pattern.repeat.sizeOf_spec] at hle
        unfold estimateNfaStates at hn
        simp only [NfaSupported]
        cases hb : estimateNfaStates body with
        | none => simp [hb] at hn
        | some nb => exact ih body (by omega) ⟨nb, hb⟩
      | seq ps =>
        simp only [Pattern.seq.sizeOf_spec] at hle
        simp only [estimateNfaStates] at hn
        simp only [NfaSupported]
        have hgo : ∀ (qs : List Pattern) (acc : Nat), sizeOf qs ≤ sz' →
            (∃ m, estimateNfaStates.goSeq qs acc = some m) → ∀ q ∈ qs, NfaSupported q := by
          intro qs
          induction qs with
          | nil => intro _ _ _ q hq; cases hq
          | cons q rest ihq =>
            intro acc hqsz ⟨m, hm⟩ x hx
            simp only [List.cons.sizeOf_spec] at hqsz
            unfold estimateNfaStates.goSeq at hm
            cases hq : estimateNfaStates q with
            | none => simp [hq] at hm
            | some nq =>
              simp only [hq, Bind.bind, Option.bind] at hm
              split at hm
              · rcases List.mem_cons.mp hx with rfl | hmem
                · exact ih x (by omega) ⟨nq, hq⟩
                · exact ihq (acc + nq) (by omega) ⟨m, hm⟩ x hmem
              · cases hm
        exact hgo ps 0 (by omega) ⟨n, hn⟩
  exact hstrong (sizeOf p) p (Nat.le_refl _) ⟨n, h⟩

/-- Specification bundle for a compiled single-exit NFA fragment `[s0, arr'.size)` with exit `next`. -/
def PatFragSpec (p : Pattern) (next s0 entry : Nat) (arr arr' : Array NfaInstr) : Prop :=
  s0 = arr.size ∧
  s0 ≤ arr'.size ∧
  ArraySliceEq arr arr' 0 s0 ∧
  ((s0 ≤ entry ∧ entry < arr'.size) ∨ entry = next) ∧
  FragmentInv2 s0 arr'.size next next arr' ∧
  ∀ (G : Array NfaInstr) (chars : Array Char),
    ArraySliceEq arr' G s0 arr'.size →
    ∀ i j, InFragPath G chars s0 arr'.size entry i next j ↔ RegexMatches chars p i j

/-- Helpers for reducing `NfaBuildM` (`StateM (Array NfaInstr)`) actions. -/
private theorem nfaBuildM_bind_run {α β : Type} (x : NfaBuildM α) (f : α → NfaBuildM β)
    (arr : Array NfaInstr) :
    (x >>= f).run arr = (f (x.run arr).1).run (x.run arr).2 := rfl

private theorem nfaBuildM_pure_run {α : Type} (a : α) (arr : Array NfaInstr) :
    (pure a : NfaBuildM α).run arr = (a, arr) := rfl

private theorem nfaBuildM_emit_run (ins : NfaInstr) (arr : Array NfaInstr) :
    (emitInstr ins).run arr = (arr.size, arr.push ins) := rfl

private theorem nfaBuildM_modify_run (f : Array NfaInstr → Array NfaInstr) (arr : Array NfaInstr) :
    (modify f : NfaBuildM PUnit).run arr = ((), f arr) := rfl

private theorem fragmentInv2_single {G : Array NfaInstr} {idx e1 e2 : Nat}
    (hidx : idx < G.size) (hne : G[idx] ≠ .accept)
    (ht : InstrTargetsIn2 G[idx] idx (idx + 1) e1 e2) :
    FragmentInv2 idx (idx + 1) e1 e2 G := by
  refine ⟨by omega, fun k hk1 hk2 hk => ?_⟩
  have hkeq : k = idx := by omega
  subst hkeq
  exact ⟨hne, ht⟩

/-- Helper: `compileRepeatFixed` compiles `n` copies of `body` chained into `cur`. -/
private theorem compileRepeatFixed_spec (body : Pattern)
    (hbody : ∀ (next : Nat) (arr : Array NfaInstr), next < arr.size →
      let res := (compilePatToNfa body next).run arr
      PatFragSpec body next arr.size res.1 arr res.2) :
    ∀ (n cur : Nat) (arr : Array NfaInstr), cur < arr.size →
      let res := (compileRepeatFixed body n cur).run arr
      arr.size ≤ res.2.size ∧
      ArraySliceEq arr res.2 0 arr.size ∧
      ((arr.size ≤ res.1 ∧ res.1 < res.2.size) ∨ res.1 = cur) ∧
      FragmentInv2 arr.size res.2.size cur cur res.2 ∧
      ∀ (G : Array NfaInstr) (chars : Array Char),
        ArraySliceEq res.2 G arr.size res.2.size →
        ∀ i j, InFragPath G chars arr.size res.2.size res.1 i cur j ↔
          RepeatMatches chars body n i j := by
  intro n
  induction n with
  | zero =>
    intro cur arr _
    dsimp only
    rw [compileRepeatFixed]
    have hpure : (pure cur : NfaBuildM Nat).run arr = (cur, arr) := rfl
    rw [hpure]
    dsimp only
    refine ⟨Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
      Or.inr rfl, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ i j => ?_⟩
    constructor
    · rintro ⟨_, hp⟩
      rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ cur ∧ cur < arr.size)) hp with
        ⟨_, _, rfl, hj⟩
      exact .zero hj
    · intro hr; cases hr with | zero hi => exact ⟨0, .refl cur i hi⟩
  | succ n' ih =>
    intro cur arr hcur
    dsimp only
    rw [compileRepeatFixed]
    simp only [nfaBuildM_bind_run]
    have hb := hbody cur arr hcur
    dsimp only [PatFragSpec] at hb
    rcases hrun1 : (compilePatToNfa body cur).run arr with ⟨e1, a1⟩
    dsimp only
    rw [hrun1] at hb
    dsimp only at hb
    rcases hb with ⟨_, hs01, hpre1, hentry1, hinv1, hspec1⟩
    have he1_lt : e1 < a1.size := by rcases hentry1 with ⟨_, h⟩ | rfl <;> omega
    have hih := ih e1 a1 he1_lt
    dsimp only at hih
    rcases hrun2 : (compileRepeatFixed body n' e1).run a1 with ⟨e2, a2⟩
    dsimp only
    rw [hrun2] at hih
    dsimp only at hih
    rcases hih with ⟨hs12, hpre2, hentry2, hinv2, hspec2⟩
    have hpre02 : ArraySliceEq arr a2 0 arr.size :=
      arraySliceEq_trans hpre1 (arraySliceEq_sub hpre2 (Nat.zero_le _) hs01)
    have hinv1_a2 : FragmentInv2 arr.size a1.size cur cur a2 :=
      fragmentInv2_congr hinv1 (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
    have he1_in : (arr.size ≤ e1 ∧ e1 < a2.size) ∨ e1 = cur ∨ e1 = cur := by
      rcases hentry1 with ⟨a, b⟩ | rfl
      · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
      · exact Or.inr (Or.inl rfl)
    have hinv02 : FragmentInv2 arr.size a2.size cur cur a2 :=
      fragmentInv2_join hs01 hs12 hinv1_a2 hinv2
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) he1_in he1_in
    have hentry02 : (arr.size ≤ e2 ∧ e2 < a2.size) ∨ e2 = cur := by
      rcases hentry2 with ⟨a, b⟩ | rfl
      · exact Or.inl ⟨Nat.le_trans hs01 a, b⟩
      · rcases hentry1 with ⟨a, b⟩ | rfl
        · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
        · exact Or.inr rfl
    refine ⟨Nat.le_trans hs01 hs12, hpre02, hentry02, hinv02, fun G chars hG i j => ?_⟩
    have hG1 : ArraySliceEq a1 G arr.size a1.size :=
      arraySliceEq_trans (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
        (arraySliceEq_sub hG (Nat.le_refl _) hs12)
    have hG2 : ArraySliceEq a2 G a1.size a2.size :=
      arraySliceEq_sub hG hs01 (Nat.le_refl _)
    have hinv1_G : FragmentInv2 arr.size a1.size cur cur G := fragmentInv2_congr hinv1 hG1
    have hinv2_G : FragmentInv2 a1.size a2.size e1 e1 G := fragmentInv2_congr hinv2 hG2
    constructor
    · rintro ⟨_, hp⟩
      have hsp := inFragPathLen_split_exit hinv2_G
        (by rcases hentry2 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
        (by omega : ¬(a1.size ≤ cur ∧ cur < a2.size)) hp
      rcases hsp with ⟨n1, n2, mid, e, _, hee, hp1, hp2⟩
      have heq : e = e1 := by rcases hee with rfl | rfl <;> rfl
      subst heq
      have hcol := inFragPathLen_collapse hinv1_G
        (by omega : ¬(arr.size ≤ cur ∧ cur < a2.size))
        (by omega : ¬(arr.size ≤ cur ∧ cur < a2.size))
        (by rcases hentry1 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
        (by omega : ¬(arr.size ≤ cur ∧ cur < a1.size)) hp2
      have hrep_n := (hspec2 G chars hG2 i mid).mp ⟨n1, hp1⟩
      have hrep_1 := (hspec1 G chars hG1 mid j).mp ⟨n2, hcol.2⟩
      exact repeatMatches_add hrep_n (.succ hrep_1 (.zero (regexMatches_bounds hrep_1).2))
    · intro hrep
      rcases repeatMatches_split (k1 := n') (k2 := 1) hrep with ⟨mid, hm1, hm2⟩
      cases hm2 with
      | succ hb1 hzero =>
        cases hzero with
        | zero _ =>
          have hp1 := (hspec2 G chars hG2 i mid).mpr hm1
          have hp2 := (hspec1 G chars hG1 mid j).mpr hb1
          exact inFragPath_trans (inFragPath_mono hs01 (Nat.le_refl _) hp1)
            (inFragPath_mono (Nat.le_refl _) hs12 hp2)

/-- Helper: `compileRepeatOpt` compiles `0..n` optional copies of `body` exiting to
`cur` (on `n` reps) or `finalExit` (on `< n` reps). -/
private theorem compileRepeatOpt_spec (body : Pattern)
    (hbody : ∀ (next : Nat) (arr : Array NfaInstr), next < arr.size →
      let res := (compilePatToNfa body next).run arr
      PatFragSpec body next arr.size res.1 arr res.2) :
    ∀ (n finalExit cur : Nat) (arr : Array NfaInstr),
      finalExit < arr.size → cur < arr.size →
      let res := (compileRepeatOpt body finalExit n cur).run arr
      arr.size ≤ res.2.size ∧
      ArraySliceEq arr res.2 0 arr.size ∧
      ((arr.size ≤ res.1 ∧ res.1 < res.2.size) ∨ res.1 = cur) ∧
      FragmentInv2 arr.size res.2.size cur finalExit res.2 ∧
      ∀ (G : Array NfaInstr) (chars : Array Char),
        ArraySliceEq res.2 G arr.size res.2.size →
        ∀ w i j, w < arr.size →
          (InFragPath G chars arr.size res.2.size res.1 i w j ↔
            (w = cur ∧ RepeatMatches chars body n i j) ∨
            (w = finalExit ∧ ∃ k < n, RepeatMatches chars body k i j)) := by
  intro n
  induction n with
  | zero =>
    intro finalExit cur arr _ _
    dsimp only
    rw [compileRepeatOpt]
    have hpure : (pure cur : NfaBuildM Nat).run arr = (cur, arr) := rfl
    rw [hpure]
    dsimp only
    refine ⟨Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
      Or.inr rfl, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ w i j _ => ?_⟩
    constructor
    · rintro ⟨_, hp⟩
      rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ cur ∧ cur < arr.size)) hp with
        ⟨_, rfl, rfl, hj⟩
      exact Or.inl ⟨rfl, .zero hj⟩
    · rintro (⟨rfl, hr⟩ | ⟨_, k, hk, _⟩)
      · cases hr with | zero hi => exact ⟨0, .refl w i hi⟩
      · omega
  | succ n' ih =>
    intro finalExit cur arr hfin hcur
    dsimp only
    rw [compileRepeatOpt]
    simp only [nfaBuildM_bind_run, nfaBuildM_emit_run]
    have hb := hbody cur arr hcur
    dsimp only [PatFragSpec] at hb
    rcases hrun1 : (compilePatToNfa body cur).run arr with ⟨e1, a1⟩
    dsimp only
    rw [hrun1] at hb
    dsimp only at hb
    rcases hb with ⟨_, hs01, hpre1, hentry1, hinv1, hspec1⟩
    let splitId := a1.size
    let a2 := a1.push (.split e1 finalExit)
    have ha2_sz : a2.size = a1.size + 1 := Array.size_push _
    have hfin2 : finalExit < a2.size := by omega
    have hsp2 : splitId < a2.size := by change a1.size < a2.size; omega
    have hih := ih finalExit splitId a2 hfin2 hsp2
    dsimp only at hih
    rcases hrun3 : (compileRepeatOpt body finalExit n' splitId).run a2 with ⟨e3, a3⟩
    dsimp only
    rw [hrun3] at hih
    dsimp only at hih
    rcases hih with ⟨hs23, hpre3, hentry3, hinv3, hspec3⟩
    have hpre12 : ArraySliceEq a1 a2 0 splitId := arraySliceEq_push (Nat.le_refl _)
    have hpre02 : ArraySliceEq arr a2 0 arr.size :=
      arraySliceEq_trans hpre1 (arraySliceEq_sub hpre12 (Nat.zero_le _) hs01)
    have hpre03 : ArraySliceEq arr a3 0 arr.size :=
      arraySliceEq_trans hpre02 (arraySliceEq_sub hpre3 (Nat.zero_le _) (by omega))
    have hsp_eq_a2 : a2[splitId]'hsp2 = .split e1 finalExit := by simp [a2, splitId]
    have hinv_sp' : FragmentInv2 splitId a2.size e1 finalExit a2 := by
      change FragmentInv2 a1.size a2.size e1 finalExit a2
      rw [ha2_sz]
      exact fragmentInv2_single hsp2 (by rw [hsp_eq_a2]; simp)
        (by rw [hsp_eq_a2]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
    have he1_in2 : (arr.size ≤ e1 ∧ e1 < a2.size) ∨ e1 = cur ∨ e1 = finalExit := by
      rcases hentry1 with ⟨a, b⟩ | rfl
      · exact Or.inl ⟨a, by omega⟩
      · exact Or.inr (Or.inl rfl)
    have hinv_block : FragmentInv2 arr.size a2.size cur finalExit a2 :=
      fragmentInv2_join hs01 (by change a1.size ≤ a2.size; omega)
        (fragmentInv2_congr hinv1 (arraySliceEq_sub hpre12 (Nat.zero_le _) (Nat.le_refl _)))
        hinv_sp'
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) he1_in2 (Or.inr (Or.inr rfl))
    have hinv_block_a3 : FragmentInv2 arr.size a2.size cur finalExit a3 :=
      fragmentInv2_congr hinv_block (arraySliceEq_sub hpre3 (Nat.zero_le _) (Nat.le_refl _))
    have hinv03 : FragmentInv2 arr.size a3.size cur finalExit a3 :=
      fragmentInv2_join (by omega) hs23 hinv_block_a3 hinv3
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Or.inl ⟨hs01, by change a1.size < a3.size; omega⟩) (Or.inr (Or.inr rfl))
    have hentry03 : (arr.size ≤ e3 ∧ e3 < a3.size) ∨ e3 = cur := by
      rcases hentry3 with ⟨a, b⟩ | rfl
      · exact Or.inl ⟨by omega, b⟩
      · exact Or.inl ⟨hs01, by change a1.size < a3.size; omega⟩
    refine ⟨by omega, hpre03, hentry03, hinv03, fun G chars hG w i j hw => ?_⟩
    have hG_block : ArraySliceEq a2 G arr.size a2.size :=
      arraySliceEq_trans (arraySliceEq_sub hpre3 (Nat.zero_le _) (Nat.le_refl _))
        (arraySliceEq_sub hG (Nat.le_refl _) hs23)
    have hG1 : ArraySliceEq a1 G arr.size splitId :=
      arraySliceEq_trans (arraySliceEq_sub hpre12 (Nat.zero_le _) (Nat.le_refl _))
        (arraySliceEq_sub hG_block (Nat.le_refl _) (by change a1.size ≤ a2.size; omega))
    have hG3 : ArraySliceEq a3 G a2.size a3.size :=
      arraySliceEq_sub hG (by omega) (Nat.le_refl _)
    have hinv_block_G : FragmentInv2 arr.size a2.size cur finalExit G :=
      fragmentInv2_congr hinv_block hG_block
    have hinv1_G : FragmentInv2 arr.size splitId cur cur G :=
      fragmentInv2_congr hinv1 hG1
    have hinv3_G : FragmentInv2 a2.size a3.size splitId finalExit G :=
      fragmentInv2_congr hinv3 hG3
    have hsp_lt_G : splitId < G.size := by have := hG_block.2.1; change a1.size < G.size; omega
    have hsp_eq_G : G[splitId] = .split e1 finalExit := by
      have := hG_block.2.2 splitId hs01 (by change a1.size < a2.size; omega) hsp2 hsp_lt_G
      rw [← this]; exact hsp_eq_a2
    constructor
    · rintro ⟨_, hp⟩
      have hsp := inFragPathLen_split_exit hinv3_G
        (by rcases hentry3 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
        (by omega : ¬(a2.size ≤ w ∧ w < a3.size)) hp
      rcases hsp with ⟨n1, n2, mid, e, _, hee, hp1, hp2⟩
      rcases hee with he | he
      · rw [he] at hp1 hp2
        have hr_n := (hspec3 G chars hG3 splitId i mid hsp2).mp ⟨n1, hp1⟩
        have hrep_n : RepeatMatches chars body n' i mid := by
          rcases hr_n with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h
          · change a1.size = finalExit at heq; omega
        have hcol := inFragPathLen_collapse hinv_block_G
          (by omega : ¬(arr.size ≤ cur ∧ cur < a3.size))
          (by omega : ¬(arr.size ≤ finalExit ∧ finalExit < a3.size))
          (Or.inl ⟨hs01, by change a1.size < a2.size; omega⟩)
          (by omega : ¬(arr.size ≤ w ∧ w < a2.size)) hp2
        cases hcol.2 with
        | refl _ _ _ => change arr.size ≤ a1.size at hs01; omega
        | @eps _ _ v _ _ _ _ he' htail =>
          rcases he' with ⟨_, hstep⟩
          rw [hsp_eq_G] at hstep
          rcases hstep with hv | hv
          · rw [hv] at htail
            have hcol1 := inFragPathLen_collapse hinv1_G
              (by omega : ¬(arr.size ≤ cur ∧ cur < a2.size))
              (by omega : ¬(arr.size ≤ cur ∧ cur < a2.size))
              (by rcases hentry1 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
              (by omega : ¬(arr.size ≤ w ∧ w < splitId)) htail
            have hwcur : w = cur := by rcases hcol1.1 with h | h <;> exact h
            rw [hwcur] at hcol1
            have hb1 := (hspec1 G chars hG1 mid j).mp ⟨_, hcol1.2⟩
            exact Or.inl ⟨hwcur, repeatMatches_add hrep_n (.succ hb1 (.zero (regexMatches_bounds hb1).2))⟩
          · rw [hv] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ finalExit ∧ finalExit < a2.size)) htail with
              ⟨_, hwf, rfl, _⟩
            exact Or.inr ⟨hwf.symm, n', Nat.lt_succ_self _, hrep_n⟩
        | step _ _ hc _ =>
          rcases hc with ⟨_, hstep⟩; rw [hsp_eq_G] at hstep; exact False.elim hstep
      · rw [he] at hp1 hp2
        rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ finalExit ∧ finalExit < a3.size)) hp2 with
          ⟨_, hwf, rfl, _⟩
        have hr_lt := (hspec3 G chars hG3 finalExit i mid hfin2).mp ⟨n1, hp1⟩
        rcases hr_lt with ⟨heq, _⟩ | ⟨_, k, hk, hrk⟩
        · change finalExit = a1.size at heq; omega
        · exact Or.inr ⟨hwf.symm, k, Nat.lt_succ_of_lt hk, hrk⟩
    · rintro (⟨hwc, hr⟩ | ⟨hwf, k, hk, hrk⟩)
      · rw [hwc]
        rcases repeatMatches_split (k1 := n') (k2 := 1) hr with ⟨mid, hm1, hm2⟩
        cases hm2 with
        | succ hb1 hzero =>
          cases hzero with
          | zero _ =>
            have hp1 := (hspec3 G chars hG3 splitId i mid hsp2).mpr (Or.inl ⟨rfl, hm1⟩)
            have hp2 := (hspec1 G chars hG1 mid j).mpr hb1
            have hp2' : InFragPath G chars arr.size a3.size splitId mid cur j :=
              let ⟨n2, h2⟩ := hp2
              ⟨n2 + 1, .eps ⟨hs01, by change a1.size < a3.size; omega⟩
                ⟨hsp_lt_G, by rw [hsp_eq_G]; exact Or.inl rfl⟩
                (inFragPathLen_mono (Nat.le_refl _) (by change a1.size ≤ a3.size; omega) h2)⟩
            exact inFragPath_trans (inFragPath_mono (by omega) (Nat.le_refl _) hp1) hp2'
      · rw [hwf]
        by_cases hkn : k < n'
        · have hp1 := (hspec3 G chars hG3 finalExit i j hfin2).mpr (Or.inr ⟨rfl, k, hkn, hrk⟩)
          exact inFragPath_mono (by omega) (Nat.le_refl _) hp1
        · have hkeq : k = n' := by omega
          subst hkeq
          have hp1 := (hspec3 G chars hG3 splitId i j hsp2).mpr (Or.inl ⟨rfl, hrk⟩)
          have hj_le : j ≤ chars.size := (repeatMatches_bounds hrk).2
          have hp2 : InFragPath G chars arr.size a3.size splitId j finalExit j :=
            ⟨1, .eps ⟨hs01, by change a1.size < a3.size; omega⟩
              ⟨hsp_lt_G, by rw [hsp_eq_G]; exact Or.inr rfl⟩
              (.refl finalExit j hj_le)⟩
          exact inFragPath_trans (inFragPath_mono (by omega) (Nat.le_refl _) hp1) hp2

/-- **Thompson NFA Fragment Compiler Exactness Theorem**:
For every NFA-supported pattern `p`, `compilePatToNfa p next` allocates a cleanly encapsulated
fragment `[arr.size, arr'.size)` whose fragment-local paths from `entry` to `next` correspond
exactly to `RegexMatches chars p i j`. -/
theorem compilePatToNfa_spec (p : Pattern) (hsup : NfaSupported p) :
    ∀ (next : Nat) (arr : Array NfaInstr), next < arr.size →
      let res := (compilePatToNfa p next).run arr
      PatFragSpec p next arr.size res.1 arr res.2 := by
  have hstrong : ∀ (sz : Nat) (p : Pattern), sizeOf p ≤ sz → NfaSupported p →
      ∀ (next : Nat) (arr : Array NfaInstr), next < arr.size →
        let res := (compilePatToNfa p next).run arr
        PatFragSpec p next arr.size res.1 arr res.2 := by
    intro sz
    induction sz with
    | zero => intro p hle; cases p <;> simp at hle
    | succ sz' ih =>
      intro p hle hsup next arr hnext
      cases p with
      | empty =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa]
        have hpure : (pure next : NfaBuildM Nat).run arr = (next, arr) := rfl
        rw [hpure]
        dsimp only
        refine ⟨rfl, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
          Or.inr rfl, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ i j => ?_⟩
        constructor
        · rintro ⟨_, hp⟩
          rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < arr.size)) hp with
            ⟨_, _, rfl, hj⟩
          exact .empty hj
        · intro hm; cases hm with | empty hi => exact ⟨0, .refl next i hi⟩
      | char c =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.char c next)).size = arr.size + 1 := Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .char c next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he _ =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
          | step _ hlt hc htail =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨hch, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.char c next)).size)) htail with
              ⟨_, _, rfl, _⟩
            exact .char hlt hch
        · intro hm
          cases hm with
          | char hi hch =>
            refine ⟨1, .step ⟨Nat.le_refl _, by omega⟩ hi ⟨hlt_G, ?_⟩ (.refl next (i + 1) hi)⟩
            rw [hget_G]; exact ⟨hch, rfl⟩
      | any =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.any next)).size = arr.size + 1 := Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .any next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he _ =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
          | step _ hlt hc htail =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨hnl, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.any next)).size)) htail with
              ⟨_, _, rfl, _⟩
            exact .any hlt hnl
        · intro hm
          cases hm with
          | any hi hnl =>
            refine ⟨1, .step ⟨Nat.le_refl _, by omega⟩ hi ⟨hlt_G, ?_⟩ (.refl next (i + 1) hi)⟩
            rw [hget_G]; exact ⟨hnl, rfl⟩
      | charClass neg atoms =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.charClass (compileCharClass neg atoms) next)).size = arr.size + 1 :=
          Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .charClass (compileCharClass neg atoms) next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he _ =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
          | step _ hlt hc htail =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨hmc, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.charClass (compileCharClass neg atoms) next)).size)) htail with
              ⟨_, _, rfl, _⟩
            rw [matchCompiledCharClass_compileCharClass] at hmc
            exact .charClass hlt hmc
        · intro hm
          cases hm with
          | charClass hi hmc =>
            refine ⟨1, .step ⟨Nat.le_refl _, by omega⟩ hi ⟨hlt_G, ?_⟩ (.refl next (i + 1) hi)⟩
            rw [hget_G]
            exact ⟨by rw [matchCompiledCharClass_compileCharClass]; exact hmc, rfl⟩
      | anchorStart =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.assertStart next)).size = arr.size + 1 := Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .assertStart next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he htail =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨rfl, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.assertStart next)).size)) htail with
              ⟨_, _, rfl, _⟩
            exact .anchorStart
          | step _ _ hc _ =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
        · intro hm
          cases hm
          refine ⟨1, .eps ⟨Nat.le_refl _, by omega⟩ ⟨hlt_G, ?_⟩ (.refl next 0 (Nat.zero_le _))⟩
          rw [hget_G]; exact ⟨rfl, rfl⟩
      | anchorEnd =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.assertEnd next)).size = arr.size + 1 := Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .assertEnd next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he htail =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨rfl, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.assertEnd next)).size)) htail with
              ⟨_, _, rfl, _⟩
            exact .anchorEnd
          | step _ _ hc _ =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
        · intro hm
          cases hm
          refine ⟨1, .eps ⟨Nat.le_refl _, by omega⟩ ⟨hlt_G, ?_⟩ (.refl next chars.size (Nat.le_refl _))⟩
          rw [hget_G]; exact ⟨rfl, rfl⟩
      | wordBoundary neg =>
        dsimp only [PatFragSpec]
        rw [compilePatToNfa, nfaBuildM_emit_run]
        dsimp only
        have hsz : (arr.push (.assertWordBoundary neg next)).size = arr.size + 1 := Array.size_push _
        refine ⟨rfl, by omega, arraySliceEq_push (Nat.le_refl _),
          Or.inl ⟨Nat.le_refl _, by omega⟩,
          ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
            have hk_eq : k = arr.size := by omega
            subst hk_eq; simp [InstrTargetsIn2]⟩,
          fun G chars hG i j => ?_⟩
        have hlt_G : arr.size < G.size := by have := hG.2.1; omega
        have hget_G : G[arr.size] = .assertWordBoundary neg next := by
          have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
          rw [← this]; simp
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => omega
          | eps _ he htail =>
            rcases he with ⟨_, hstep⟩; rw [hget_G] at hstep
            rcases hstep with ⟨hwb, hvn⟩
            rw [hvn] at htail
            rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < (arr.push (.assertWordBoundary neg next)).size)) htail with
              ⟨_, _, rfl, hj⟩
            exact .wordBoundary hj hwb
          | step _ _ hc _ =>
            rcases hc with ⟨_, hstep⟩; rw [hget_G] at hstep; exact False.elim hstep
        · intro hm
          cases hm with
          | wordBoundary hi hwb =>
            refine ⟨1, .eps ⟨Nat.le_refl _, by omega⟩ ⟨hlt_G, ?_⟩ (.refl next i hi)⟩
            rw [hget_G]; exact ⟨hwb, rfl⟩
      | group idx body =>
        simp only [Pattern.group.sizeOf_spec] at hle
        simp only [NfaSupported] at hsup
        dsimp only
        rw [compilePatToNfa]
        rcases ih body (by omega) hsup next arr hnext with ⟨h0, h1, h2, h3, h4, h5⟩
        refine ⟨h0, h1, h2, h3, h4, fun G chars hG i j => ?_⟩
        rw [h5 G chars hG i j]
        exact ⟨fun hb => .group hb, fun hg => by cases hg with | group hb => exact hb⟩
      | alt l r =>
        simp only [Pattern.alt.sizeOf_spec] at hle
        simp only [NfaSupported] at hsup
        rcases hsup with ⟨hsupl, hsupr⟩
        dsimp only [PatFragSpec]
        rw [compilePatToNfa]
        simp only [nfaBuildM_bind_run, nfaBuildM_emit_run]
        have hl := ih l (by omega) hsupl next arr hnext
        dsimp only [PatFragSpec] at hl
        rcases hrun1 : (compilePatToNfa l next).run arr with ⟨e1, a1⟩
        dsimp only
        rw [hrun1] at hl
        dsimp only at hl
        rcases hl with ⟨_, hs01, hpre1, hentry1, hinv1, hspec1⟩
        have hr := ih r (by omega) hsupr next a1 (by omega)
        dsimp only [PatFragSpec] at hr
        rcases hrun2 : (compilePatToNfa r next).run a1 with ⟨e2, a2⟩
        dsimp only
        rw [hrun2] at hr
        dsimp only at hr
        rcases hr with ⟨_, hs12, hpre2, hentry2, hinv2, hspec2⟩
        let splitId := a2.size
        let a3 := a2.push (.split e1 e2)
        have ha3_sz : a3.size = a2.size + 1 := Array.size_push _
        have hpre23 : ArraySliceEq a2 a3 0 splitId := arraySliceEq_push (Nat.le_refl _)
        have hpre02 : ArraySliceEq arr a2 0 arr.size :=
          arraySliceEq_trans hpre1 (arraySliceEq_sub hpre2 (Nat.zero_le _) hs01)
        have hpre03 : ArraySliceEq arr a3 0 arr.size :=
          arraySliceEq_trans hpre02 (arraySliceEq_sub hpre23 (Nat.zero_le _) (by omega))
        have hinv1_3 : FragmentInv2 arr.size a1.size next next a3 :=
          fragmentInv2_congr hinv1
            (arraySliceEq_trans (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
              (arraySliceEq_sub hpre23 (Nat.zero_le _) hs12))
        have hinv2_3 : FragmentInv2 a1.size splitId next next a3 :=
          fragmentInv2_congr hinv2 (arraySliceEq_sub hpre23 (Nat.zero_le _) (Nat.le_refl _))
        have hinv12_3 : FragmentInv2 arr.size splitId next next a3 :=
          fragmentInv2_join hs01 hs12 hinv1_3 hinv2_3
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
        have hsp_lt3 : splitId < a3.size := by change a2.size < a3.size; omega
        have hsp_eq3 : a3[splitId]'hsp_lt3 = .split e1 e2 := by simp [a3, splitId]
        have hinv_sp : FragmentInv2 splitId a3.size e1 e2 a3 := by
          change FragmentInv2 a2.size a3.size e1 e2 a3
          rw [ha3_sz]
          exact fragmentInv2_single hsp_lt3 (by rw [hsp_eq3]; simp)
            (by rw [hsp_eq3]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
        have he1_in3 : (arr.size ≤ e1 ∧ e1 < a3.size) ∨ e1 = next ∨ e1 = next := by
          rcases hentry1 with ⟨a, b⟩ | rfl
          · exact Or.inl ⟨a, by omega⟩
          · exact Or.inr (Or.inl rfl)
        have he2_in3 : (arr.size ≤ e2 ∧ e2 < a3.size) ∨ e2 = next ∨ e2 = next := by
          rcases hentry2 with ⟨a, b⟩ | rfl
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl rfl)
        have hinv03 : FragmentInv2 arr.size a3.size next next a3 :=
          fragmentInv2_join (by change arr.size ≤ a2.size; omega) (by change a2.size ≤ a3.size; omega) hinv12_3 hinv_sp
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) he1_in3 he2_in3
        refine ⟨trivial, by change arr.size ≤ a3.size; omega, hpre03,
          Or.inl ⟨by change arr.size ≤ a2.size; omega, hsp_lt3⟩, hinv03, fun G chars hG i j => ?_⟩
        have hG1 : ArraySliceEq a1 G arr.size a1.size :=
          arraySliceEq_trans
            (arraySliceEq_trans (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
              (arraySliceEq_sub hpre23 (Nat.zero_le _) hs12))
            (arraySliceEq_sub hG (Nat.le_refl _) (by change a1.size ≤ a3.size; omega))
        have hG2 : ArraySliceEq a2 G a1.size splitId :=
          arraySliceEq_trans (arraySliceEq_sub hpre23 (Nat.zero_le _) (Nat.le_refl _))
            (arraySliceEq_sub hG hs01 (by change a2.size ≤ a3.size; omega))
        have hinv1_G : FragmentInv2 arr.size a1.size next next G := fragmentInv2_congr hinv1 hG1
        have hinv2_G : FragmentInv2 a1.size splitId next next G := fragmentInv2_congr hinv2 hG2
        have hsp_lt_G : splitId < G.size := by have : a3.size ≤ G.size := hG.2.1; change a2.size < G.size; omega
        have hsp_eq_G : G[splitId] = .split e1 e2 := by
          have := hG.2.2 splitId (by change arr.size ≤ a2.size; omega) hsp_lt3 hsp_lt3 hsp_lt_G
          rw [← this]; exact hsp_eq3
        constructor
        · rintro ⟨_, hp⟩
          cases hp with
          | refl _ _ _ => have : arr.size ≤ a2.size := Nat.le_trans hs01 hs12; omega
          | @eps _ _ v _ _ _ _ he htail =>
            rcases he with ⟨_, hstep⟩
            rw [hsp_eq_G] at hstep
            rcases hstep with hv | hv
            · rw [hv] at htail
              have hcol := inFragPathLen_collapse hinv1_G
                (by omega : ¬(arr.size ≤ next ∧ next < a3.size))
                (by omega : ¬(arr.size ≤ next ∧ next < a3.size))
                (by rcases hentry1 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                (by omega : ¬(arr.size ≤ next ∧ next < a1.size)) htail
              exact .alt_left ((hspec1 G chars hG1 i j).mp ⟨_, hcol.2⟩)
            · rw [hv] at htail
              have hcol := inFragPathLen_collapse hinv2_G
                (by omega : ¬(arr.size ≤ next ∧ next < a3.size))
                (by omega : ¬(arr.size ≤ next ∧ next < a3.size))
                (by rcases hentry2 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                (by omega : ¬(a1.size ≤ next ∧ next < splitId)) htail
              exact .alt_right ((hspec2 G chars hG2 i j).mp ⟨_, hcol.2⟩)
          | step _ _ hc _ =>
            rcases hc with ⟨_, hstep⟩; rw [hsp_eq_G] at hstep; exact False.elim hstep
        · intro hm
          cases hm with
          | alt_left hml =>
            rcases (hspec1 G chars hG1 i j).mpr hml with ⟨n1, hp1⟩
            exact ⟨n1 + 1, .eps ⟨by change arr.size ≤ a2.size; omega, hsp_lt3⟩
              ⟨hsp_lt_G, by rw [hsp_eq_G]; exact Or.inl rfl⟩
              (inFragPathLen_mono (Nat.le_refl _) (by change a1.size ≤ a3.size; omega) hp1)⟩
          | alt_right hmr =>
            rcases (hspec2 G chars hG2 i j).mpr hmr with ⟨n2, hp2⟩
            exact ⟨n2 + 1, .eps ⟨by change arr.size ≤ a2.size; omega, hsp_lt3⟩
              ⟨hsp_lt_G, by rw [hsp_eq_G]; exact Or.inr rfl⟩
              (inFragPathLen_mono hs01 (by change a2.size ≤ a3.size; omega) hp2)⟩
      | seq ps =>
        simp only [Pattern.seq.sizeOf_spec] at hle
        simp only [NfaSupported] at hsup
        dsimp only
        rw [compilePatToNfa]
        have hrev : ∀ (qs : List Pattern),
            (∀ q ∈ qs, sizeOf q ≤ sz' ∧ NfaSupported q) →
            ∀ (cur : Nat) (a0 : Array NfaInstr), cur < a0.size →
              let res := (compileSeqRev qs cur).run a0
              PatFragSpec (.seq qs.reverse) cur a0.size res.1 a0 res.2 := by
          intro qs
          induction qs with
          | nil =>
            intro _ cur a0 _
            dsimp only [PatFragSpec, List.reverse_nil]
            rw [compileSeqRev]
            have hpure : (pure cur : NfaBuildM Nat).run a0 = (cur, a0) := rfl
            rw [hpure]
            dsimp only
            refine ⟨rfl, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
              Or.inr rfl, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ i j => ?_⟩
            constructor
            · rintro ⟨_, hp⟩
              rcases inFragPathLen_out_eq_refl (by omega : ¬(a0.size ≤ cur ∧ cur < a0.size)) hp with
                ⟨_, _, rfl, hj⟩
              exact .seq_nil hj
            · intro hm; cases hm with | seq_nil hi => exact ⟨0, .refl cur i hi⟩
          | cons q rest ihq =>
            intro hall cur a0 hcur
            have hq_info := hall q List.mem_cons_self
            have hrest_info : ∀ x ∈ rest, sizeOf x ≤ sz' ∧ NfaSupported x :=
              fun x hx => hall x (List.mem_cons_of_mem _ hx)
            dsimp only [PatFragSpec]
            rw [compileSeqRev]
            simp only [nfaBuildM_bind_run]
            have hq := ih q hq_info.1 hq_info.2 cur a0 hcur
            dsimp only [PatFragSpec] at hq
            rcases hrun1 : (compilePatToNfa q cur).run a0 with ⟨e1, a1⟩
            dsimp only
            rw [hrun1] at hq
            dsimp only at hq
            rcases hq with ⟨_, hs01, hpre1, hentry1, hinv1, hspec1⟩
            have he1_lt : e1 < a1.size := by rcases hentry1 with ⟨_, h⟩ | rfl <;> omega
            have hrest := ihq hrest_info e1 a1 he1_lt
            dsimp only [PatFragSpec] at hrest
            rcases hrun2 : (compileSeqRev rest e1).run a1 with ⟨e2, a2⟩
            dsimp only
            rw [hrun2] at hrest
            dsimp only at hrest
            rcases hrest with ⟨_, hs12, hpre2, hentry2, hinv2, hspec2⟩
            have hpre02 : ArraySliceEq a0 a2 0 a0.size :=
              arraySliceEq_trans hpre1 (arraySliceEq_sub hpre2 (Nat.zero_le _) hs01)
            have hinv1_2 : FragmentInv2 a0.size a1.size cur cur a2 :=
              fragmentInv2_congr hinv1 (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
            have he1_in : (a0.size ≤ e1 ∧ e1 < a2.size) ∨ e1 = cur ∨ e1 = cur := by
              rcases hentry1 with ⟨a, b⟩ | rfl
              · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
              · exact Or.inr (Or.inl rfl)
            have hinv02 : FragmentInv2 a0.size a2.size cur cur a2 :=
              fragmentInv2_join hs01 hs12 hinv1_2 hinv2
                (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) he1_in he1_in
            have hentry02 : (a0.size ≤ e2 ∧ e2 < a2.size) ∨ e2 = cur := by
              rcases hentry2 with ⟨a, b⟩ | rfl
              · exact Or.inl ⟨Nat.le_trans hs01 a, b⟩
              · rcases hentry1 with ⟨a, b⟩ | rfl
                · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
                · exact Or.inr rfl
            refine ⟨trivial, Nat.le_trans hs01 hs12, hpre02, hentry02, hinv02, fun G chars hG i j => ?_⟩
            have hG1 : ArraySliceEq a1 G a0.size a1.size :=
              arraySliceEq_trans (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
                (arraySliceEq_sub hG (Nat.le_refl _) hs12)
            have hG2 : ArraySliceEq a2 G a1.size a2.size :=
              arraySliceEq_sub hG hs01 (Nat.le_refl _)
            have hinv1_G : FragmentInv2 a0.size a1.size cur cur G := fragmentInv2_congr hinv1 hG1
            have hinv2_G : FragmentInv2 a1.size a2.size e1 e1 G := fragmentInv2_congr hinv2 hG2
            rw [List.reverse_cons, regexMatches_seq_append]
            constructor
            · rintro ⟨_, hp⟩
              have hsp := inFragPathLen_split_exit hinv2_G
                (by rcases hentry2 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                (by omega : ¬(a1.size ≤ cur ∧ cur < a2.size)) hp
              rcases hsp with ⟨n1, n2, mid, e, _, hee, hp1, hp2⟩
              have heq : e = e1 := by rcases hee with rfl | rfl <;> rfl
              subst heq
              have hcol := inFragPathLen_collapse hinv1_G
                (by omega : ¬(a0.size ≤ cur ∧ cur < a2.size))
                (by omega : ¬(a0.size ≤ cur ∧ cur < a2.size))
                (by rcases hentry1 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                (by omega : ¬(a0.size ≤ cur ∧ cur < a1.size)) hp2
              have hm1 := (hspec2 G chars hG2 i mid).mp ⟨n1, hp1⟩
              have hm2 := (hspec1 G chars hG1 mid j).mp ⟨n2, hcol.2⟩
              exact ⟨mid, hm1, .seq_cons hm2 (.seq_nil (regexMatches_bounds hm2).2)⟩
            · rintro ⟨mid, hm1, hm2⟩
              cases hm2 with
              | seq_cons hqm hnil =>
                cases hnil with
                | seq_nil _ =>
                  have hp1 := (hspec2 G chars hG2 i mid).mpr hm1
                  have hp2 := (hspec1 G chars hG1 mid j).mpr hqm
                  exact inFragPath_trans (inFragPath_mono hs01 (Nat.le_refl _) hp1)
                    (inFragPath_mono (Nat.le_refl _) hs12 hp2)
        have hmem_sz : ∀ q ∈ ps.reverse, sizeOf q ≤ sz' ∧ NfaSupported q := by
          intro q hq
          have hq' : q ∈ ps := List.mem_reverse.mp hq
          have hq_le : sizeOf q < sizeOf ps := List.sizeOf_lt_of_mem hq'
          exact ⟨by omega, hsup q hq'⟩
        have hres := hrev ps.reverse hmem_sz next arr hnext
        rwa [List.reverse_reverse] at hres
      | «repeat» body min max greedy =>
        simp only [Pattern.repeat.sizeOf_spec] at hle
        simp only [NfaSupported] at hsup
        have hbody : ∀ (nxt : Nat) (a0 : Array NfaInstr), nxt < a0.size →
            let res := (compilePatToNfa body nxt).run a0
            PatFragSpec body nxt a0.size res.1 a0 res.2 :=
          fun nxt a0 hnxt => ih body (by omega) hsup nxt a0 hnxt
        cases max with
        | some m =>
          by_cases hgt : min > m
          · dsimp only [PatFragSpec]
            rw [compilePatToNfa]
            simp only [hgt, ↓reduceIte, nfaBuildM_emit_run]
            have hsz : (arr.push (.charClass (compileCharClass false []) next)).size = arr.size + 1 :=
              Array.size_push _
            refine ⟨trivial, by omega, arraySliceEq_push (Nat.le_refl _),
              Or.inl ⟨Nat.le_refl _, by omega⟩,
              ⟨Nat.le_refl _, fun k hk1 hk2 hk => by
                have hk_eq : k = arr.size := by omega
                subst hk_eq; simp [InstrTargetsIn2]⟩,
              fun G chars hG i j => ?_⟩
            have hlt_G : arr.size < G.size := by have := hG.2.1; omega
            have hget_G : G[arr.size] = .charClass (compileCharClass false []) next := by
              have := hG.2.2 arr.size (Nat.le_refl _) (by omega) (by omega) hlt_G
              rw [← this]; simp
            constructor
            · rintro ⟨_, hp⟩
              cases hp with
              | refl _ _ _ => omega
              | eps _ he _ => rcases he with ⟨_, hst⟩; rw [hget_G] at hst; exact False.elim hst
              | step _ _ hc _ =>
                rcases hc with ⟨_, hst⟩; rw [hget_G] at hst
                rcases hst with ⟨hmc, _⟩
                rw [matchCompiledCharClass_compileCharClass] at hmc
                simp [matchCharClass] at hmc
            · intro hm
              cases hm with
              | «repeat» hmin hmax _ =>
                have := hmax m rfl; omega
          · by_cases hz : patIsZeroState body = true
            · dsimp only [PatFragSpec]
              rw [compilePatToNfa]
              simp only [hgt, hz, ↓reduceIte, nfaBuildM_pure_run]
              refine ⟨trivial, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
                Or.inr trivial, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ i j => ?_⟩
              have hzp : patIsZeroState (.repeat body min (some m) greedy) = true := by
                unfold patIsZeroState
                have hle_m : min ≤ m := by omega
                simp [hle_m, hz]
              rw [patIsZeroState_iff hzp i j]
              constructor
              · rintro ⟨_, hp⟩
                rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < arr.size)) hp with
                  ⟨_, _, rfl, hj⟩
                exact ⟨rfl, hj⟩
              · rintro ⟨rfl, hj⟩; exact ⟨0, .refl next i hj⟩
            · have hzf : patIsZeroState body = false := Bool.eq_false_iff.mpr hz
              dsimp only [PatFragSpec]
              rw [compilePatToNfa]
              simp only [hgt, hzf, Bool.false_eq_true, ↓reduceIte, nfaBuildM_bind_run]
              have hopt := compileRepeatOpt_spec body hbody (m - min) next next arr hnext hnext
              dsimp only at hopt
              rcases hrun1 : (compileRepeatOpt body next (m - min) next).run arr with ⟨e1, a1⟩
              dsimp only
              rw [hrun1] at hopt
              dsimp only at hopt
              rcases hopt with ⟨hs01, hpre1, hentry1, hinv1, hspec1⟩
              have he1_lt : e1 < a1.size := by rcases hentry1 with ⟨_, h⟩ | rfl <;> omega
              have hfix := compileRepeatFixed_spec body hbody min e1 a1 he1_lt
              dsimp only at hfix
              rcases hrun2 : (compileRepeatFixed body min e1).run a1 with ⟨e2, a2⟩
              dsimp only
              rw [hrun2] at hfix
              dsimp only at hfix
              rcases hfix with ⟨hs12, hpre2, hentry2, hinv2, hspec2⟩
              have hpre02 : ArraySliceEq arr a2 0 arr.size :=
                arraySliceEq_trans hpre1 (arraySliceEq_sub hpre2 (Nat.zero_le _) hs01)
              have hinv1_2 : FragmentInv2 arr.size a1.size next next a2 :=
                fragmentInv2_congr hinv1 (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
              have he1_in : (arr.size ≤ e1 ∧ e1 < a2.size) ∨ e1 = next ∨ e1 = next := by
                rcases hentry1 with ⟨a, b⟩ | rfl
                · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
                · exact Or.inr (Or.inl rfl)
              have hinv02 : FragmentInv2 arr.size a2.size next next a2 :=
                fragmentInv2_join hs01 hs12 hinv1_2 hinv2
                  (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) he1_in he1_in
              have hentry02 : (arr.size ≤ e2 ∧ e2 < a2.size) ∨ e2 = next := by
                rcases hentry2 with ⟨a, b⟩ | rfl
                · exact Or.inl ⟨Nat.le_trans hs01 a, b⟩
                · rcases hentry1 with ⟨a, b⟩ | rfl
                  · exact Or.inl ⟨a, Nat.lt_of_lt_of_le b hs12⟩
                  · exact Or.inr rfl
              refine ⟨trivial, Nat.le_trans hs01 hs12, hpre02, hentry02, hinv02, fun G chars hG i j => ?_⟩
              have hG1 : ArraySliceEq a1 G arr.size a1.size :=
                arraySliceEq_trans (arraySliceEq_sub hpre2 (Nat.zero_le _) (Nat.le_refl _))
                  (arraySliceEq_sub hG (Nat.le_refl _) hs12)
              have hG2 : ArraySliceEq a2 G a1.size a2.size :=
                arraySliceEq_sub hG hs01 (Nat.le_refl _)
              have hinv1_G : FragmentInv2 arr.size a1.size next next G := fragmentInv2_congr hinv1 hG1
              have hinv2_G : FragmentInv2 a1.size a2.size e1 e1 G := fragmentInv2_congr hinv2 hG2
              constructor
              · rintro ⟨_, hp⟩
                have hsp := inFragPathLen_split_exit hinv2_G
                  (by rcases hentry2 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                  (by omega : ¬(a1.size ≤ next ∧ next < a2.size)) hp
                rcases hsp with ⟨n1, n2, mid, e, _, hee, hp1, hp2⟩
                have heq : e = e1 := by rcases hee with rfl | rfl <;> rfl
                subst heq
                have hcol := inFragPathLen_collapse hinv1_G
                  (by omega : ¬(arr.size ≤ next ∧ next < a2.size))
                  (by omega : ¬(arr.size ≤ next ∧ next < a2.size))
                  (by rcases hentry1 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                  (by omega : ¬(arr.size ≤ next ∧ next < a1.size)) hp2
                have hm1 := (hspec2 G chars hG2 i mid).mp ⟨n1, hp1⟩
                have hm2 := (hspec1 G chars hG1 next mid j hnext).mp ⟨n2, hcol.2⟩
                rcases hm2 with ⟨_, hrep2⟩ | ⟨_, k, hk, hrep2⟩
                · exact .repeat (k := min + (m - min)) (by omega)
                    (fun m' hm' => by injection hm' with hmeq; omega)
                    (repeatMatches_add hm1 hrep2)
                · exact .repeat (k := min + k) (by omega)
                    (fun m' hm' => by injection hm' with hmeq; omega)
                    (repeatMatches_add hm1 hrep2)
              · intro hm
                cases hm with
                | @«repeat» _ _ _ _ k _ _ hmin hmax hrep =>
                  have hkm : k ≤ m := hmax m rfl
                  have hsplit_eq : min + (k - min) = k := by omega
                  rw [← hsplit_eq] at hrep
                  rcases repeatMatches_split hrep with ⟨mid, hm1, hm2⟩
                  have hp1 := (hspec2 G chars hG2 i mid).mpr hm1
                  have hp2 : InFragPath G chars arr.size a1.size e1 mid next j := by
                    apply (hspec1 G chars hG1 next mid j hnext).mpr
                    by_cases heq : k - min = m - min
                    · left; exact ⟨rfl, heq ▸ hm2⟩
                    · right; exact ⟨rfl, k - min, by omega, hm2⟩
                  exact inFragPath_trans (inFragPath_mono hs01 (Nat.le_refl _) hp1)
                    (inFragPath_mono (Nat.le_refl _) hs12 hp2)
        | none =>
          by_cases hz : patIsZeroState body = true
          · dsimp only [PatFragSpec]
            rw [compilePatToNfa]
            simp only [hz, ↓reduceIte, nfaBuildM_pure_run]
            refine ⟨trivial, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩,
              Or.inr trivial, ⟨Nat.le_refl _, fun k h1 h2 _ => by omega⟩, fun G chars _ i j => ?_⟩
            have hzp : patIsZeroState (.repeat body min none greedy) = true := by
              unfold patIsZeroState; simp [hz]
            rw [patIsZeroState_iff hzp i j]
            constructor
            · rintro ⟨_, hp⟩
              rcases inFragPathLen_out_eq_refl (by omega : ¬(arr.size ≤ next ∧ next < arr.size)) hp with
                ⟨_, _, rfl, hj⟩
              exact ⟨rfl, hj⟩
            · rintro ⟨rfl, hj⟩; exact ⟨0, .refl next i hj⟩
          · have hzf : patIsZeroState body = false := Bool.eq_false_iff.mpr hz
            by_cases hmin0 : min = 0
            · subst hmin0
              dsimp only [PatFragSpec]
              rw [compilePatToNfa]
              simp only [hzf, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, nfaBuildM_bind_run,
                nfaBuildM_emit_run, nfaBuildM_modify_run, nfaBuildM_pure_run]
              let loopId := arr.size
              let a1 := arr.push (.jump next)
              have ha1_sz : a1.size = arr.size + 1 := Array.size_push _
              have hb := hbody loopId a1 (by change arr.size < a1.size; omega)
              dsimp only [PatFragSpec] at hb
              rcases hrun1 : (compilePatToNfa body loopId).run a1 with ⟨bStart, a2⟩
              dsimp only
              rw [hrun1] at hb
              dsimp only at hb
              rcases hb with ⟨_, hs12, hpre1, hentry1, hinv1, hspec1⟩
              let a3 := a2.set! loopId (.split bStart next)
              have ha3_sz : a3.size = a2.size := Array.size_set! a2 loopId (.split bStart next)
              have hloop_lt_a2 : loopId < a2.size := by change arr.size < a2.size; omega
              have hpre01 : ArraySliceEq arr a1 0 loopId := arraySliceEq_push (Nat.le_refl _)
              have hpre03 : ArraySliceEq arr a3 0 loopId :=
                arraySliceEq_trans
                  (arraySliceEq_trans hpre01 (arraySliceEq_sub hpre1 (Nat.zero_le _) (by change arr.size ≤ a1.size; omega)))
                  (arraySliceEq_set_out (by change arr.size ≤ a2.size; omega) (Or.inr (Nat.le_refl _)))
              have hbody_slice : ArraySliceEq a2 a3 (loopId + 1) a3.size := by
                rw [ha3_sz]
                exact arraySliceEq_set_out (Nat.le_refl _) (Or.inl (by change arr.size < arr.size + 1; omega))
              have hbody_inv_a3 : FragmentInv2 (loopId + 1) a3.size loopId loopId a3 := by
                rw [ha1_sz] at hinv1
                exact fragmentInv2_congr (by rwa [ha3_sz]) hbody_slice
              have hloop_lt_a3 : loopId < a3.size := by change arr.size < a3.size; omega
              have hloop_eq_a3 : a3[loopId]'hloop_lt_a3 = .split bStart next := by
                simp only [a3, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds,
                  hloop_lt_a2, ↓reduceIte]
              have hinv_loop_sp : FragmentInv2 loopId (loopId + 1) bStart next a3 :=
                fragmentInv2_single hloop_lt_a3 (by rw [hloop_eq_a3]; simp)
                  (by rw [hloop_eq_a3]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
              have hbStart_in : (loopId ≤ bStart ∧ bStart < a3.size) ∨ bStart = next ∨ bStart = next := by
                rw [ha1_sz] at hentry1
                rcases hentry1 with ⟨a, b⟩ | rfl
                · exact Or.inl ⟨by change arr.size ≤ bStart; omega, by omega⟩
                · exact Or.inl ⟨Nat.le_refl _, hloop_lt_a3⟩
              have hinv03 : FragmentInv2 loopId a3.size next next a3 :=
                fragmentInv2_join (by change arr.size ≤ arr.size + 1; omega)
                  (by change arr.size + 1 ≤ a3.size; omega) hinv_loop_sp hbody_inv_a3
                  hbStart_in (Or.inr (Or.inl rfl))
                  (Or.inl ⟨Nat.le_refl _, hloop_lt_a3⟩) (Or.inl ⟨Nat.le_refl _, hloop_lt_a3⟩)
              refine ⟨trivial, by change arr.size ≤ a3.size; omega, hpre03, Or.inl ⟨Nat.le_refl _, hloop_lt_a3⟩, hinv03,
                fun G chars hG i j => ?_⟩
              have hG_body : ArraySliceEq a2 G a1.size a2.size := by
                rw [ha1_sz]
                exact arraySliceEq_trans (by rwa [ha3_sz] at hbody_slice)
                  (arraySliceEq_sub hG (by change arr.size ≤ arr.size + 1; omega) (by change a2.size ≤ a3.size; omega))
              have hbody_inv_G : FragmentInv2 (loopId + 1) a3.size loopId loopId G :=
                fragmentInv2_congr hbody_inv_a3 (arraySliceEq_sub hG (by change arr.size ≤ arr.size + 1; omega) (Nat.le_refl _))
              have hloop_lt_G : loopId < G.size := by have : a3.size ≤ G.size := hG.2.1; change arr.size < G.size; omega
              have hloop_eq_G : G[loopId] = .split bStart next := by
                have := hG.2.2 loopId (Nat.le_refl _) hloop_lt_a3 hloop_lt_a3 hloop_lt_G
                rw [← this]; exact hloop_eq_a3
              have hloop := inFragPath_unbounded_loop hnext hloop_lt_G hloop_eq_G
                (by change arr.size + 1 ≤ a3.size; omega) hbody_inv_G
                (by rw [ha1_sz] at hentry1; rcases hentry1 with ⟨a, b⟩ | rfl; exact Or.inl ⟨a, by omega⟩; exact Or.inr rfl)
                (fun a b => by
                  have hs := hspec1 G chars hG_body a b
                  rwa [ha1_sz, ← ha3_sz] at hs)
                i j
              rw [hloop]
              constructor
              · rintro ⟨k, hk⟩
                exact .repeat (Nat.zero_le _) (fun _ h => by cases h) hk
              · intro hm; cases hm with | «repeat» _ _ hk => exact ⟨_, hk⟩
            · have hmin_ne : (min == 0) = false := beq_false_of_ne hmin0
              dsimp only [PatFragSpec]
              rw [compilePatToNfa]
              simp only [hzf, hmin_ne, Bool.false_eq_true, ↓reduceIte, nfaBuildM_bind_run,
                nfaBuildM_emit_run, nfaBuildM_modify_run]
              let splitId := arr.size
              let a1 := arr.push (.jump next)
              have ha1_sz : a1.size = arr.size + 1 := Array.size_push _
              have hb := hbody splitId a1 (by change arr.size < a1.size; omega)
              dsimp only [PatFragSpec] at hb
              rcases hrun1 : (compilePatToNfa body splitId).run a1 with ⟨bStart, a2⟩
              dsimp only
              rw [hrun1] at hb
              dsimp only at hb
              rcases hb with ⟨_, hs12, hpre1, hentry1, hinv1, hspec1⟩
              let a3 := a2.set! splitId (.split bStart next)
              have ha3_sz : a3.size = a2.size := Array.size_set! a2 splitId (.split bStart next)
              have hsp_lt_a2 : splitId < a2.size := by change arr.size < a2.size; omega
              have hbStart_lt_a3 : bStart < a3.size := by
                rw [ha1_sz] at hentry1
                rcases hentry1 with ⟨_, b⟩ | rfl
                · omega
                · change arr.size < a3.size; omega
              have hfix := compileRepeatFixed_spec body hbody (min - 1) bStart a3 hbStart_lt_a3
              dsimp only at hfix
              rcases hrun2 : (compileRepeatFixed body (min - 1) bStart).run a3 with ⟨e4, a4⟩
              dsimp only
              rw [hrun2] at hfix
              dsimp only at hfix
              rcases hfix with ⟨hs34, hpre4, hentry4, hinv4, hspec4⟩
              have hpre01 : ArraySliceEq arr a1 0 splitId := arraySliceEq_push (Nat.le_refl _)
              have hpre03 : ArraySliceEq arr a3 0 splitId :=
                arraySliceEq_trans
                  (arraySliceEq_trans hpre01 (arraySliceEq_sub hpre1 (Nat.zero_le _) (by change arr.size ≤ a1.size; omega)))
                  (arraySliceEq_set_out (by change arr.size ≤ a2.size; omega) (Or.inr (Nat.le_refl _)))
              have hpre04 : ArraySliceEq arr a4 0 splitId :=
                arraySliceEq_trans hpre03 (arraySliceEq_sub hpre4 (Nat.zero_le _) (by change arr.size ≤ a3.size; omega))
              have hbody_slice : ArraySliceEq a2 a3 (splitId + 1) a3.size := by
                rw [ha3_sz]
                exact arraySliceEq_set_out (Nat.le_refl _) (Or.inl (by change arr.size < arr.size + 1; omega))
              have hbody_inv_a3 : FragmentInv2 (splitId + 1) a3.size splitId splitId a3 := by
                rw [ha1_sz] at hinv1
                exact fragmentInv2_congr (by rwa [ha3_sz]) hbody_slice
              have hsp_lt_a3 : splitId < a3.size := by change arr.size < a3.size; omega
              have hsp_eq_a3 : a3[splitId]'hsp_lt_a3 = .split bStart next := by
                simp only [a3, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds,
                  hsp_lt_a2, ↓reduceIte]
              have hinv_sp : FragmentInv2 splitId (splitId + 1) bStart next a3 :=
                fragmentInv2_single hsp_lt_a3 (by rw [hsp_eq_a3]; simp)
                  (by rw [hsp_eq_a3]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
              have hbStart_in3 : splitId ≤ bStart ∧ bStart < a3.size := by
                rw [ha1_sz] at hentry1
                rcases hentry1 with ⟨a, b⟩ | rfl
                · exact ⟨by change arr.size ≤ bStart; omega, by omega⟩
                · exact ⟨Nat.le_refl _, hsp_lt_a3⟩
              have hinv_loop : FragmentInv2 splitId a3.size next next a3 :=
                fragmentInv2_join (by change arr.size ≤ arr.size + 1; omega)
                  (by change arr.size + 1 ≤ a3.size; omega) hinv_sp hbody_inv_a3
                  (Or.inl hbStart_in3) (Or.inr (Or.inl rfl))
                  (Or.inl ⟨Nat.le_refl _, hsp_lt_a3⟩) (Or.inl ⟨Nat.le_refl _, hsp_lt_a3⟩)
              have hinv_loop_a4 : FragmentInv2 splitId a3.size next next a4 :=
                fragmentInv2_congr hinv_loop (arraySliceEq_sub hpre4 (Nat.zero_le _) (Nat.le_refl _))
              have hbStart_in4 : (splitId ≤ bStart ∧ bStart < a4.size) ∨ bStart = next ∨ bStart = next :=
                Or.inl ⟨hbStart_in3.1, Nat.lt_of_lt_of_le hbStart_in3.2 hs34⟩
              have hinv04 : FragmentInv2 splitId a4.size next next a4 :=
                fragmentInv2_join (by change arr.size ≤ a3.size; omega) hs34 hinv_loop_a4 hinv4
                  (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hbStart_in4 hbStart_in4
              have hentry04 : (splitId ≤ e4 ∧ e4 < a4.size) ∨ e4 = next := by
                rcases hentry4 with ⟨a, b⟩ | rfl
                · exact Or.inl ⟨by change arr.size ≤ e4; omega, b⟩
                · exact Or.inl ⟨hbStart_in3.1, Nat.lt_of_lt_of_le hbStart_in3.2 hs34⟩
              refine ⟨trivial, by omega, hpre04, hentry04, hinv04, fun G chars hG i j => ?_⟩
              have hG_a3 : ArraySliceEq a3 G splitId a3.size :=
                arraySliceEq_trans (arraySliceEq_sub hpre4 (Nat.zero_le _) (Nat.le_refl _))
                  (arraySliceEq_sub hG (Nat.le_refl _) hs34)
              have hG_body : ArraySliceEq a2 G a1.size a2.size := by
                rw [ha1_sz]
                exact arraySliceEq_trans (by rwa [ha3_sz] at hbody_slice)
                  (arraySliceEq_sub hG_a3 (by change arr.size ≤ arr.size + 1; omega) (by omega))
              have hG4 : ArraySliceEq a4 G a3.size a4.size :=
                arraySliceEq_sub hG (by change arr.size ≤ a3.size; omega) (Nat.le_refl _)
              have hinv_loop_G : FragmentInv2 splitId a3.size next next G :=
                fragmentInv2_congr hinv_loop hG_a3
              have hbody_inv_G : FragmentInv2 (splitId + 1) a3.size splitId splitId G :=
                fragmentInv2_congr hbody_inv_a3 (arraySliceEq_sub hG_a3 (by change arr.size ≤ arr.size + 1; omega) (Nat.le_refl _))
              have hinv4_G : FragmentInv2 a3.size a4.size bStart bStart G :=
                fragmentInv2_congr hinv4 hG4
              have hsp_lt_G : splitId < G.size := by have := hG.2.1; change arr.size < G.size; omega
              have hsp_eq_G : G[splitId] = .split bStart next := by
                have := hG_a3.2.2 splitId (Nat.le_refl _) hsp_lt_a3 hsp_lt_a3 hsp_lt_G
                rw [← this]; exact hsp_eq_a3
              have hloop := inFragPath_unbounded_loop hnext hsp_lt_G hsp_eq_G
                (by change arr.size + 1 ≤ a3.size; omega) hbody_inv_G
                (by rw [ha1_sz] at hentry1; rcases hentry1 with ⟨a, b⟩ | rfl; exact Or.inl ⟨a, by omega⟩; exact Or.inr rfl)
                (fun a b => by
                  have hs := hspec1 G chars hG_body a b
                  rwa [ha1_sz, ← ha3_sz] at hs)
              constructor
              · rintro ⟨_, hp⟩
                have hsp := inFragPathLen_split_exit hinv4_G
                  (by rcases hentry4 with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
                  (by omega : ¬(a3.size ≤ next ∧ next < a4.size)) hp
                rcases hsp with ⟨n1, n2, mid1, e, _, hee, hp1, hp2⟩
                have heq : e = bStart := by rcases hee with rfl | rfl <;> rfl
                subst heq
                have hcol := inFragPathLen_collapse hinv_loop_G
                  (by omega : ¬(splitId ≤ next ∧ next < a4.size))
                  (by omega : ¬(splitId ≤ next ∧ next < a4.size))
                  (Or.inl hbStart_in3)
                  (by omega : ¬(splitId ≤ next ∧ next < a3.size)) hp2
                have hsp2 := inFragPathLen_split_exit hbody_inv_G
                  (by rw [ha1_sz] at hentry1; rcases hentry1 with ⟨a, b⟩ | rfl; exact Or.inl ⟨a, by omega⟩; exact Or.inr (Or.inl rfl))
                  (by omega : ¬(splitId + 1 ≤ next ∧ next < a3.size)) hcol.2
                rcases hsp2 with ⟨m1, m2, mid2, e2, _, hee2, hpb, hpl⟩
                have heq2 : e2 = splitId := by rcases hee2 with rfl | rfl <;> rfl
                subst heq2
                have hrep_fixed := (hspec4 G chars hG4 i mid1).mp ⟨n1, hp1⟩
                have hrep_one : RegexMatches chars body mid1 mid2 := by
                  have hs := hspec1 G chars hG_body mid1 mid2
                  rw [ha1_sz, ← ha3_sz] at hs
                  exact hs.mp ⟨m1, hpb⟩
                rcases (hloop mid2 j).mp ⟨m2, hpl⟩ with ⟨k, hrep_k⟩
                have htot := repeatMatches_add hrep_fixed (.succ hrep_one hrep_k)
                exact .repeat (k := (min - 1) + (k + 1)) (by omega)
                  (fun _ h => by cases h) htot
              · intro hm
                cases hm with
                | @«repeat» _ _ _ _ k _ _ hmin _ hrep =>
                  have heq_k : (min - 1) + ((k - min) + 1) = k := by omega
                  rw [← heq_k] at hrep
                  rcases repeatMatches_split hrep with ⟨mid1, hfixed, hrest⟩
                  cases hrest with
                  | @succ _ _ _ mid2 _ h1 hk =>
                    have hp1 := (hspec4 G chars hG4 i mid1).mpr hfixed
                    have hpb : InFragPath G chars (splitId + 1) a3.size bStart mid1 splitId mid2 := by
                      have hs := hspec1 G chars hG_body mid1 mid2
                      rw [ha1_sz, ← ha3_sz] at hs
                      exact hs.mpr h1
                    have hpl := (hloop mid2 j).mpr ⟨k - min, hk⟩
                    have hp2 := inFragPath_trans (inFragPath_mono (by change arr.size ≤ arr.size + 1; omega) (Nat.le_refl _) hpb) hpl
                    exact inFragPath_trans (inFragPath_mono (by change arr.size ≤ a3.size; omega) (Nat.le_refl _) hp1)
                      (inFragPath_mono (Nat.le_refl _) hs34 hp2)
      | backref _ | lookahead _ _ | lookbehind _ _ => simp [NfaSupported] at hsup
  exact hstrong (sizeOf p) p (Nat.le_refl _) hsup

/-- Every outgoing target in `instrs` is strictly less than `instrs.size`. -/
def NfaTargetsInBounds (instrs : Array NfaInstr) : Prop :=
  ∀ k (hk : k < instrs.size),
    match instrs[k] with
    | .accept => True
    | .char _ nxt | .any nxt | .charClass _ nxt | .jump nxt
    | .assertStart nxt | .assertEnd nxt | .assertWordBoundary _ nxt => nxt < instrs.size
    | .split a b => a < instrs.size ∧ b < instrs.size

/-- Well-formedness invariants of a compiled Thompson NFA produced by `compileNfa`. -/
structure CompiledNfaInv (nfa : Nfa) : Prop where
  size_pos : 0 < nfa.instrs.size
  accept_zero : nfa.instrs[0]'size_pos = .accept
  no_other_accept : ∀ k (hk : k < nfa.instrs.size), k ≠ 0 → nfa.instrs[k] ≠ .accept
  start_lt : nfa.start < nfa.instrs.size
  targets_in_bounds : NfaTargetsInBounds nfa.instrs
  hasWB_eq : nfa.hasWordBoundary = nfaHasWordBoundary nfa.instrs

/-- **Compiled Thompson NFA Soundness & Completeness Theorem**:
Whenever `compileNfa pat anchored = some nfa`, `nfa` satisfies all structural invariants
(`CompiledNfaInv`) AND paths from `(nfa.start, i)` to an accepting state at `j` correspond
**exact iff** to `RegexMatches chars pat i j`. -/
theorem compileNfa_spec {pat : Pattern} {anchored : Bool} {nfa : Nfa}
    (hc : compileNfa pat anchored = some nfa) :
    CompiledNfaInv nfa ∧
    ∀ (chars : Array Char) (i j : Nat),
      (∃ v, NfaPath nfa.instrs chars nfa.start i v j ∧ ∃ hv : v < nfa.instrs.size, nfa.instrs[v] = .accept) ↔
      RegexMatches chars pat i j := by
  unfold compileNfa at hc
  cases hest : estimateNfaStates pat with
  | none => simp [hest] at hc
  | some _ =>
    simp only [hest] at hc
    have hsup := nfaSupported_of_estimate hest
    have hcomp := compilePatToNfa_spec pat hsup 0 #[.accept] (by decide)
    dsimp only [PatFragSpec] at hcomp
    rcases hrun : (compilePatToNfa pat 0).run #[.accept] with ⟨startId, instrs⟩
    rw [hrun] at hc hcomp
    simp only [Option.some.injEq] at hc
    subst hc
    dsimp only at hcomp ⊢
    rcases hcomp with ⟨_, hs01, hpre, hentry, hinv, hspec⟩
    have hinit_sz : (#[NfaInstr.accept]).size = 1 := rfl
    rw [hinit_sz] at hs01 hpre hentry hinv hspec
    have hsz_pos : 0 < instrs.size := by omega
    have hacc0 : instrs[0]'hsz_pos = .accept :=
      (hpre.2.2 0 (Nat.le_refl _) (by decide) (by decide) hsz_pos).symm
    have hno_acc : ∀ k (hk : k < instrs.size), k ≠ 0 → instrs[k] ≠ .accept :=
      fun k hk hne => (hinv.2 k (by omega) hk hk).1
    have hstart_lt : startId < instrs.size := by rcases hentry with ⟨_, h⟩ | rfl <;> omega
    have hbounds : NfaTargetsInBounds instrs := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [hacc0]; trivial
      · have ht := (hinv.2 k (by omega) hk hk).2
        have hok : ∀ t, (1 ≤ t ∧ t < instrs.size) ∨ t = 0 ∨ t = 0 → t < instrs.size := by
          intro t h; rcases h with ⟨_, b⟩ | rfl | rfl <;> omega
        cases hg : instrs[k] <;> simp only [hg, InstrTargetsIn2] at ht
        · trivial
        · exact hok _ ht
        · exact hok _ ht
        · exact hok _ ht
        · exact hok _ ht
        · exact ⟨hok _ ht.1, hok _ ht.2⟩
        · exact hok _ ht
        · exact hok _ ht
        · exact hok _ ht
    refine ⟨⟨hsz_pos, hacc0, hno_acc, hstart_lt, hbounds, rfl⟩, fun chars i j => ?_⟩
    have hself : ArraySliceEq instrs instrs 1 instrs.size :=
      ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl⟩
    constructor
    · rintro ⟨v, hp, hv, hvacc⟩
      have hv0 : v = 0 := if hv0 : v = 0 then hv0 else absurd hvacc (hno_acc v hv hv0)
      subst hv0
      have hsp := nfaPath_split_exit hinv
        (by rcases hentry with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl))
        (by omega : ¬(1 ≤ 0 ∧ 0 < instrs.size)) hp
      rcases hsp with ⟨m, e, hee, hfrag, htail⟩
      have he0 : e = 0 := by rcases hee with rfl | rfl <;> rfl
      subst he0
      have hmj : m = j := by
        cases htail with
        | refl _ _ _ => rfl
        | eps he _ => rcases he with ⟨_, hst⟩; rw [hacc0] at hst; exact False.elim hst
        | step _ hc _ => rcases hc with ⟨_, hst⟩; rw [hacc0] at hst; exact False.elim hst
      subst hmj
      exact (hspec instrs chars hself i m).mp hfrag
    · intro hm
      rcases (hspec instrs chars hself i j).mpr hm with ⟨_, hp⟩
      exact ⟨0, inFragPathLen_to_nfaPath hp, hsz_pos, hacc0⟩

/-! ### 4. Epsilon-Closure & Character-Step Exactness (`epsCloseSmall`, `epsCloseLarge`, `stepNfaChars`) -/

/-- State `u` is an accepting NFA instruction. -/
def IsAccept (instrs : Array NfaInstr) (u : Nat) : Prop :=
  ∃ hu : u < instrs.size, instrs[u] = .accept

/-- State `u` is a character-consuming NFA instruction (`.char`, `.any`, or `.charClass`). -/
def IsConsuming (instrs : Array NfaInstr) (u : Nat) : Prop :=
  ∃ hu : u < instrs.size,
    match instrs[u] with
    | .char _ _ | .any _ | .charClass _ _ => True
    | _ => False

private theorem isConsuming_no_eps {instrs : Array NfaInstr} {chars : Array Char} {pos u v : Nat}
    (hc : IsConsuming instrs u) (he : NfaEpsStep instrs chars pos u v) : False := by
  rcases hc with ⟨hu, hcm⟩
  rcases he with ⟨_, hstep⟩
  cases hg : instrs[u] <;> rw [hg] at hcm hstep <;> simp at hcm hstep

private theorem isAccept_no_eps {instrs : Array NfaInstr} {chars : Array Char} {pos u v : Nat}
    (ha : IsAccept instrs u) (he : NfaEpsStep instrs chars pos u v) : False := by
  rcases ha with ⟨hu, hacc⟩
  rcases he with ⟨_, hstep⟩
  rw [hacc] at hstep; exact False.elim hstep

private theorem isAccept_no_char {instrs : Array NfaInstr} {ch : Char} {u v : Nat}
    (ha : IsAccept instrs u) (hc : NfaCharStep instrs ch u v) : False := by
  rcases ha with ⟨hu, hacc⟩
  rcases hc with ⟨_, hstep⟩
  rw [hacc] at hstep; exact False.elim hstep

private theorem nfaCharStep_isConsuming {instrs : Array NfaInstr} {ch : Char} {u v : Nat}
    (hc : NfaCharStep instrs ch u v) : IsConsuming instrs u := by
  rcases hc with ⟨hu, hstep⟩
  refine ⟨hu, ?_⟩
  cases hg : instrs[u] <;> rw [hg] at hstep <;> simp at hstep ⊢

private theorem nfaHasWordBoundary_false_no_wb {instrs : Array NfaInstr}
    (hwb : nfaHasWordBoundary instrs = false) (u : Nat) (hu : u < instrs.size)
    (neg : Bool) (nxt : Nat) : instrs[u] ≠ .assertWordBoundary neg nxt := by
  unfold nfaHasWordBoundary at hwb
  intro heq
  have hall : ∀ (i : Nat) (hi : i < instrs.size),
      (match instrs[i] with | .assertWordBoundary _ _ => true | _ => false) = false := by
    have h := Array.any_eq_false.mp hwb
    intro i hi
    exact Bool.eq_false_iff.mpr (h i hi)
  have hu' := hall u hu
  rw [heq] at hu'
  cases hu'

/-- Number of states in `[0, n)` not yet marked in `seen`. -/
private def unseenCount (n : Nat) (seen : Nat → Bool) : Nat :=
  (List.range n).countP (fun u => !seen u)

private theorem unseenCount_le (n : Nat) (seen : Nat → Bool) :
    unseenCount n seen ≤ n := by
  unfold unseenCount
  calc (List.range n).countP (fun u => !seen u) ≤ (List.range n).length := List.countP_le_length
    _ = n := List.length_range

private theorem countP_eq_of_forall {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.countP_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem countP_set_true_nodup {xs : List Nat} {id : Nat} {seen seen' : Nat → Bool}
    (hnodup : xs.Nodup) (hmem : id ∈ xs)
    (hfalse : seen id = false) (htrue : seen' id = true)
    (hother : ∀ u, u ≠ id → seen' u = seen u) :
    xs.countP (fun u => !seen' u) + 1 = xs.countP (fun u => !seen u) := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hnotmem, hnodup_rest⟩
    simp only [List.countP_cons]
    by_cases hxeq : x = id
    · subst hxeq
      have hrest_eq : rest.countP (fun u => !seen' u) = rest.countP (fun u => !seen u) :=
        countP_eq_of_forall fun y hy => by
          have hne : y ≠ x := fun h => hnotmem (h ▸ hy)
          rw [hother y hne]
      simp [hfalse, htrue, hrest_eq]
    · have hmem_rest : id ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hxeq
        · exact hr
      have hih := ih hnodup_rest hmem_rest
      have hxe : seen' x = seen x := hother x hxeq
      rw [hxe]
      cases seen x <;> simp <;> omega

private theorem unseenCount_set_true {n id : Nat} {seen seen' : Nat → Bool}
    (hid : id < n) (hfalse : seen id = false) (htrue : seen' id = true)
    (hother : ∀ u, u ≠ id → seen' u = seen u) :
    unseenCount n seen' + 1 = unseenCount n seen :=
  countP_set_true_nodup List.nodup_range (List.mem_range.mpr hid) hfalse htrue hother

private theorem list_dropLast_append_last {α : Type} :
    ∀ (l : List α) (h : 0 < l.length), l.dropLast ++ [l[l.length - 1]'(Nat.sub_lt h (by decide))] = l
  | [], h => by cases h
  | [x], _ => rfl
  | x :: y :: rest, _ => by
    have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
    have hpos : 0 < (y :: rest).length := Nat.zero_lt_succ _
    have ih := list_dropLast_append_last (y :: rest) hpos
    simp only [List.dropLast_cons_of_ne_nil hne, List.cons_append, List.length_cons,
      Nat.add_sub_cancel]
    exact congrArg (x :: ·) ih

private theorem mem_array_iff_pop_or_last {α : Type} (a : Array α) (h : 0 < a.size) (u : α) :
    u ∈ a.toList ↔ u = a[a.size - 1] ∨ u ∈ a.pop.toList := by
  rw [Array.toList_pop]
  have hlen_pos : 0 < a.toList.length := by rw [Array.length_toList]; exact h
  have hsplit := list_dropLast_append_last a.toList hlen_pos
  have hlast : a.toList[a.toList.length - 1]'(Nat.sub_lt hlen_pos (by decide)) = a[a.size - 1] := by
    simp [Array.getElem_toList]
  have hmem : u ∈ a.toList.dropLast ++ [a[a.size - 1]] ↔ u = a[a.size - 1] ∨ u ∈ a.toList.dropLast := by
    rw [List.mem_append, List.mem_singleton, or_comm]
  rw [← hlast, hsplit] at hmem
  exact hmem

private theorem mem_array_push_iff {α : Type} (a : Array α) (x u : α) :
    u ∈ (a.push x).toList ↔ u ∈ a.toList ∨ u = x := by
  rw [Array.toList_push, List.mem_append, List.mem_singleton]

private theorem nfaEpsReach_closed {instrs : Array NfaInstr} {chars : Array Char} {pos : Nat}
    {Seen : Nat → Prop}
    (hclosed : ∀ u v, Seen u → NfaEpsStep instrs chars pos u v → Seen v)
    {u v : Nat} (hu : Seen u) (hr : NfaEpsReach instrs chars pos u v) : Seen v := by
  induction hr with
  | refl _ => exact hu
  | step he _ ih => exact ih (hclosed _ _ hu he)

/-- Bitmask membership predicate for `epsCloseSmall`. -/
private def smallSeen (seenLo seenHi : UInt64) (u : Nat) : Bool :=
  if u < 64 then ((seenLo >>> u.toUInt64) &&& 1) == 1
  else if u < 128 then ((seenHi >>> (u - 64).toUInt64) &&& 1) == 1
  else true

/-- General invariant specification for `epsCloseSmall`. -/
private theorem epsCloseSmall_inv (instrs : Array NfaInstr) (chars : Array Char) (pos : Nat)
    (atStart atEnd isWB : Bool)
    (hsz128 : instrs.size ≤ 128)
    (hbounds : NfaTargetsInBounds instrs)
    (hstart : atStart = decide (pos = 0))
    (hend : atEnd = decide (pos = chars.size))
    (hwb : nfaHasWordBoundary instrs = true → isWB = isWordBoundaryAt chars pos)
    (S : Nat → Prop) :
    ∀ (fuel : Nat) (seenLo seenHi : UInt64) (stack curr : Array Nat),
      (∀ u, u < instrs.size → smallSeen seenLo seenHi u = true →
        ¬IsAccept instrs u ∧
        (IsConsuming instrs u → u ∈ curr.toList) ∧
        (∀ v, NfaEpsStep instrs chars pos u v →
          smallSeen seenLo seenHi v = true ∨ v ∈ stack.toList) ∧
        (∃ s, S s ∧ NfaEpsReach instrs chars pos s u)) →
      (∀ u ∈ stack.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
      (∀ u ∈ curr.toList, IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
      (∀ s, S s → s < instrs.size ∧ (smallSeen seenLo seenHi s = true ∨ s ∈ stack.toList)) →
      stack.size + 2 * unseenCount instrs.size (smallSeen seenLo seenHi) < fuel →
      let res := epsCloseSmall instrs atStart atEnd isWB fuel seenLo seenHi stack curr
      (res.1 = true ↔ ∃ s v, S s ∧ NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
      (res.1 = false → res.2.2.size = 0 ∧
        ∀ u, u ∈ res.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel' ih =>
    intro seenLo seenHi stack curr hseen hstack hcurr hS hfuel
    unfold epsCloseSmall
    dsimp only
    by_cases hst : stack.size > 0
    · simp only [hst, ↓reduceDIte]
      let id := stack[stack.size - 1]
      let stack' := stack.pop
      have hid_mem : id ∈ stack.toList := (mem_array_iff_pop_or_last stack hst id).mpr (Or.inl rfl)
      have ⟨hid_lt, s_id, hS_id, hreach_id⟩ := hstack id hid_mem
      have hst'_sz : stack'.size = stack.size - 1 := Array.size_pop
      have hstack'_inv : ∀ u ∈ stack'.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u :=
        fun u hu => hstack u ((mem_array_iff_pop_or_last stack hst u).mpr (Or.inr hu))
      have hpop_mem : ∀ u, u ∈ stack.toList ↔ u = id ∨ u ∈ stack'.toList :=
        fun u => mem_array_iff_pop_or_last stack hst u
      cases halr : smallSeen seenLo seenHi id with
      | true =>
        have halr_eq : (if stack[stack.size - 1] < 64 then (seenLo >>> (stack[stack.size - 1]).toUInt64 &&& 1) == 1
            else if stack[stack.size - 1] < 128 then (seenHi >>> (stack[stack.size - 1] - 64).toUInt64 &&& 1) == 1
            else true) = true := halr
        rw [halr_eq]
        simp only [↓reduceIte]
        apply ih seenLo seenHi stack' curr
        · intro u hu hsu
          rcases hseen u hu hsu with ⟨hna, huc, hstep, hsrc⟩
          refine ⟨hna, huc, fun v hv => ?_, hsrc⟩
          rcases hstep v hv with hvs | hvs
          · exact Or.inl hvs
          · rcases (hpop_mem v).mp hvs with rfl | hvs'
            · exact Or.inl halr
            · exact Or.inr hvs'
        · exact hstack'_inv
        · exact hcurr
        · intro s hs
          rcases hS s hs with ⟨hslt, hss | hss⟩
          · exact ⟨hslt, Or.inl hss⟩
          · rcases (hpop_mem s).mp hss with rfl | hss'
            · exact ⟨hslt, Or.inl halr⟩
            · exact ⟨hslt, Or.inr hss'⟩
        · omega
      | false =>
        have halr_eq : (if stack[stack.size - 1] < 64 then (seenLo >>> (stack[stack.size - 1]).toUInt64 &&& 1) == 1
            else if stack[stack.size - 1] < 128 then (seenHi >>> (stack[stack.size - 1] - 64).toUInt64 &&& 1) == 1
            else true) = false := halr
        rw [halr_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let seenLo' := if id < 64 then seenLo ||| 1 <<< id.toUInt64 else seenLo
        let seenHi' := if id < 64 then seenHi else seenHi ||| 1 <<< (id - 64).toUInt64
        have hid128 : id < 128 := Nat.lt_of_lt_of_le hid_lt hsz128
        have hseen'_id : smallSeen seenLo' seenHi' id = true := by
          unfold smallSeen
          by_cases h64 : id < 64
          · simp only [h64, ↓reduceIte, seenLo']
            rw [ui64_bit_test_shift_or seenLo id id h64 h64]
            simp
          · simp only [h64, hid128, ↓reduceIte, seenHi']
            rw [ui64_bit_test_shift_or seenHi (id - 64) (id - 64) (by omega) (by omega)]
            simp
        have hseen'_other : ∀ u, u ≠ id → smallSeen seenLo' seenHi' u = smallSeen seenLo seenHi u := by
          intro u hne
          unfold smallSeen
          by_cases hu64 : u < 64
          · simp only [hu64, ↓reduceIte, seenLo']
            by_cases h64 : id < 64
            · simp only [h64, ↓reduceIte]
              rw [ui64_bit_test_shift_or seenLo id u h64 hu64]
              simp [hne]
            · simp only [h64, ↓reduceIte]
          · by_cases hu128 : u < 128
            · simp only [hu64, hu128, ↓reduceIte, seenHi']
              by_cases h64 : id < 64
              · simp only [h64, ↓reduceIte]
              · simp only [h64, ↓reduceIte]
                have hne64 : u - 64 ≠ id - 64 := by omega
                rw [ui64_bit_test_shift_or seenHi (id - 64) (u - 64) (by omega) (by omega)]
                simp [hne64]
            · simp only [hu64, hu128, ↓reduceIte]
        have hseen'_mono : ∀ u, smallSeen seenLo seenHi u = true → smallSeen seenLo' seenHi' u = true := by
          intro u hu
          by_cases hueq : u = id
          · subst hueq; exact hseen'_id
          · rw [hseen'_other u hueq]; exact hu
        have hunseen_drop : unseenCount instrs.size (smallSeen seenLo' seenHi') + 1 =
            unseenCount instrs.size (smallSeen seenLo seenHi) :=
          unseenCount_set_true hid_lt halr hseen'_id hseen'_other
        have hpair_eq : (if stack[stack.size - 1] < 64 then (seenLo ||| 1 <<< (stack[stack.size - 1]).toUInt64, seenHi)
            else (seenLo, seenHi ||| 1 <<< (stack[stack.size - 1] - 64).toUInt64)) = (seenLo', seenHi') := by
          by_cases h64 : id < 64 <;> simp [h64, seenLo', seenHi', id]
        rw [hpair_eq]
        dsimp only
        have hid_lt' : stack[stack.size - 1] < instrs.size := hid_lt
        simp only [hid_lt', ↓reduceDIte]
        have hstep_push : ∀ (stackNew currNew : Array Nat),
            (∀ u ∈ stack'.toList, u ∈ stackNew.toList) →
            (∀ u ∈ stackNew.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
            (∀ u ∈ curr.toList, u ∈ currNew.toList) →
            (∀ u ∈ currNew.toList, IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
            ¬IsAccept instrs id →
            (IsConsuming instrs id → id ∈ currNew.toList) →
            (∀ v, NfaEpsStep instrs chars pos id v →
              smallSeen seenLo' seenHi' v = true ∨ v ∈ stackNew.toList) →
            stackNew.size ≤ stack.size + 1 →
            let res := epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stackNew currNew
            (res.1 = true ↔ ∃ s v, S s ∧ NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
            (res.1 = false → res.2.2.size = 0 ∧
              ∀ u, u ∈ res.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) := by
          intro stackNew currNew hst_sub hst_new hcu_sub hcu_new hid_na hid_cons hid_eps hsz_new
          apply ih seenLo' seenHi' stackNew currNew
          · intro u hu hsu
            by_cases hueq : u = id
            · subst hueq
              exact ⟨hid_na, hid_cons, hid_eps, s_id, hS_id, hreach_id⟩
            · rw [hseen'_other u hueq] at hsu
              rcases hseen u hu hsu with ⟨hna, huc, hst_u, hsrc⟩
              refine ⟨hna, fun hc => hcu_sub u (huc hc), fun v hv => ?_, hsrc⟩
              rcases hst_u v hv with hvs | hvs
              · exact Or.inl (hseen'_mono v hvs)
              · rcases (hpop_mem v).mp hvs with rfl | hvs'
                · exact Or.inl hseen'_id
                · exact Or.inr (hst_sub v hvs')
          · exact hst_new
          · exact hcu_new
          · intro s hs
            rcases hS s hs with ⟨hslt, hss | hss⟩
            · exact ⟨hslt, Or.inl (hseen'_mono s hss)⟩
            · rcases (hpop_mem s).mp hss with rfl | hss'
              · exact ⟨hslt, Or.inl hseen'_id⟩
              · exact ⟨hslt, Or.inr (hst_sub s hss')⟩
          · omega
        have hb_id := hbounds id hid_lt
        have hstep_from_id : ∀ {v : Nat}, NfaEpsStep instrs chars pos id v →
            ∃ s, S s ∧ NfaEpsReach instrs chars pos s v := fun {v} hv =>
          ⟨s_id, hS_id, nfaEpsReach_trans hreach_id (.step hv (.refl v))⟩
        cases hg : instrs[id] with
        | accept =>
          simp only [Bool.true_eq_false, false_imp_iff, and_true, true_iff]
          exact ⟨s_id, id, hS_id, hreach_id, hid_lt, hg⟩
        | jump nxt =>
          rw [hg] at hb_id
          have he_nxt : NfaEpsStep instrs chars pos id nxt := ⟨hid_lt, by rw [hg]⟩
          apply hstep_push (stack'.push nxt) curr
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hstack'_inv u hu'
            · exact ⟨hb_id, hstep_from_id he_nxt⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; subst hst_v
            exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))
          · rw [Array.size_push, hst'_sz]; omega
        | split a b =>
          rw [hg] at hb_id
          have he_a : NfaEpsStep instrs chars pos id a := ⟨hid_lt, by rw [hg]; exact Or.inl rfl⟩
          have he_b : NfaEpsStep instrs chars pos id b := ⟨hid_lt, by rw [hg]; exact Or.inr rfl⟩
          apply hstep_push ((stack'.push b).push a) curr
          · intro u hu
            exact (mem_array_push_iff _ _ _).mpr (Or.inl ((mem_array_push_iff _ _ _).mpr (Or.inl hu)))
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu1 | rfl
            · rcases (mem_array_push_iff _ _ _).mp hu1 with hu2 | rfl
              · exact hstack'_inv u hu2
              · exact ⟨hb_id.2, hstep_from_id he_b⟩
            · exact ⟨hb_id.1, hstep_from_id he_a⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with rfl | rfl
            · exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))
            · exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inl ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))))
          · rw [Array.size_push, Array.size_push, hst'_sz]; omega
        | assertStart nxt =>
          rw [hg] at hb_id
          apply hstep_push (if atStart then stack'.push nxt else stack') curr
          · intro u hu
            cases atStart <;> simp [hu]
          · intro u hu
            cases has : atStart
            · simp only [has, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [has, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · have hp0 : pos = 0 := of_decide_eq_true (hstart ▸ has)
                exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg]; exact ⟨hp0, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hp0, rfl⟩
            have has : atStart = true := by rw [hstart, hp0]; decide
            exact Or.inr (by simp [has])
          · cases atStart <;> simp [Array.size_push, hst'_sz] <;> omega
        | assertEnd nxt =>
          rw [hg] at hb_id
          apply hstep_push (if atEnd then stack'.push nxt else stack') curr
          · intro u hu
            cases atEnd <;> simp [hu]
          · intro u hu
            cases hae : atEnd
            · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [hae, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · have hpe : pos = chars.size := of_decide_eq_true (hend ▸ hae)
                exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg]; exact ⟨hpe, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hpe, rfl⟩
            have hae : atEnd = true := by rw [hend, hpe]; simp
            exact Or.inr (by simp [hae])
          · cases atEnd <;> simp [Array.size_push, hst'_sz] <;> omega
        | assertWordBoundary neg nxt =>
          rw [hg] at hb_id
          have hhaswb : nfaHasWordBoundary instrs = true := by
            cases h : nfaHasWordBoundary instrs with
            | true => rfl
            | false => exact absurd hg (nfaHasWordBoundary_false_no_wb h id hid_lt neg nxt)
          have hwb_eq : isWB = isWordBoundaryAt chars pos := hwb hhaswb
          apply hstep_push (if xor isWB neg then stack'.push nxt else stack') curr
          · intro u hu
            cases xor isWB neg <;> simp [hu]
          · intro u hu
            cases hx : xor isWB neg
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [hx, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg, ← hwb_eq]; exact ⟨hx, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hx, rfl⟩
            rw [← hwb_eq] at hx
            exact Or.inr (by simp [hx])
          · cases xor isWB neg <;> simp [Array.size_push, hst'_sz] <;> omega
        | char c nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
        | any nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
        | charClass cc nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
    · simp only [hst, ↓reduceDIte]
      have hst_sz0 : stack.size = 0 := by omega
      have hst_nil : ∀ u, u ∉ stack.toList := by
        intro u hu
        have hlen : stack.toList.length = 0 := by rw [Array.length_toList]; exact hst_sz0
        cases htl : stack.toList with
        | nil => rw [htl] at hu; cases hu
        | cons _ _ => rw [htl] at hlen; cases hlen
      have hclosed : ∀ u v, (u < instrs.size ∧ smallSeen seenLo seenHi u = true) →
          NfaEpsStep instrs chars pos u v →
          v < instrs.size ∧ smallSeen seenLo seenHi v = true := by
        intro u v ⟨hu, hsu⟩ hv
        have hv_lt : v < instrs.size := by
          rcases hv with ⟨_, hst_v⟩
          have hb := hbounds u hu
          cases hg : instrs[u] <;> rw [hg] at hst_v hb
          · exact False.elim hst_v
          · exact False.elim hst_v
          · exact False.elim hst_v
          · exact False.elim hst_v
          · subst hst_v; exact hb
          · rcases hst_v with rfl | rfl; exact hb.1; exact hb.2
          · rcases hst_v with ⟨_, rfl⟩; exact hb
          · rcases hst_v with ⟨_, rfl⟩; exact hb
          · rcases hst_v with ⟨_, rfl⟩; exact hb
        rcases (hseen u hu hsu).2.2.1 v hv with hvs | hvs
        · exact ⟨hv_lt, hvs⟩
        · exact absurd hvs (hst_nil v)
      have hall_reach : ∀ s v, S s → NfaEpsReach instrs chars pos s v →
          v < instrs.size ∧ smallSeen seenLo seenHi v = true := by
        intro s v hs hr
        rcases hS s hs with ⟨hslt, hss | hss⟩
        · exact nfaEpsReach_closed hclosed ⟨hslt, hss⟩ hr
        · exact absurd hss (hst_nil s)
      refine ⟨?_, fun _ => ⟨hst_sz0, fun u => ?_⟩⟩
      · constructor
        · intro h; cases h
        · rintro ⟨s, v, hs, hr, hvacc⟩
          rcases hall_reach s v hs hr with ⟨hvlt, hvseen⟩
          exact absurd hvacc (hseen v hvlt hvseen).1
      · constructor
        · exact hcurr u
        · rintro ⟨huc, s, hs, hr⟩
          rcases hall_reach s u hs hr with ⟨hult, huseen⟩
          exact (hseen u hult huseen).2.1 huc

/-- Exactness of `epsCloseSmall` from its initial call (`seenLo = 0, seenHi = 0, curr.size = 0`). -/
theorem epsCloseSmall_spec (instrs : Array NfaInstr) (chars : Array Char) (pos : Nat)
    (atStart atEnd isWB : Bool) (stack curr : Array Nat)
    (hsz128 : instrs.size ≤ 128)
    (hbounds : NfaTargetsInBounds instrs)
    (hstart : atStart = decide (pos = 0))
    (hend : atEnd = decide (pos = chars.size))
    (hwb : nfaHasWordBoundary instrs = true → isWB = isWordBoundaryAt chars pos)
    (hstack : ∀ u ∈ stack.toList, u < instrs.size)
    (hcurr0 : curr.size = 0) :
    let res := epsCloseSmall instrs atStart atEnd isWB (stack.size + instrs.size * 2 + 2) 0 0 stack curr
    (res.1 = true ↔ ∃ s ∈ stack.toList, ∃ v, NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
    (res.1 = false → res.2.2.size = 0 ∧
      ∀ u, u ∈ res.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s ∈ stack.toList, NfaEpsReach instrs chars pos s u) := by
  have hzero : ∀ u, u < instrs.size → smallSeen 0 0 u = false := by
    intro u hu
    have hu128 : u < 128 := Nat.lt_of_lt_of_le hu hsz128
    unfold smallSeen
    by_cases h64 : u < 64
    · simp only [h64, ↓reduceIte, u64_zero_testBit u h64]
    · simp only [h64, hu128, ↓reduceIte, u64_zero_testBit (u - 64) (by omega)]
  have hcurr_nil : ∀ u, u ∉ curr.toList := by
    intro u hu
    have hlen : curr.toList.length = 0 := by rw [Array.length_toList]; exact hcurr0
    cases htl : curr.toList with
    | nil => rw [htl] at hu; cases hu
    | cons _ _ => rw [htl] at hlen; cases hlen
  have hfuel : stack.size + 2 * unseenCount instrs.size (smallSeen 0 0) < stack.size + instrs.size * 2 + 2 := by
    have := unseenCount_le instrs.size (smallSeen 0 0); omega
  have h := epsCloseSmall_inv instrs chars pos atStart atEnd isWB hsz128 hbounds hstart hend hwb
    (fun s => s ∈ stack.toList) (stack.size + instrs.size * 2 + 2) 0 0 stack curr
    (fun u hu hs => by rw [hzero u hu] at hs; cases hs)
    (fun u hu => ⟨hstack u hu, u, hu, .refl u⟩)
    (fun u hu => absurd hu (hcurr_nil u))
    (fun s hs => ⟨hstack s hs, Or.inr hs⟩)
    hfuel
  refine ⟨?_, h.2⟩
  rw [h.1]
  exact ⟨fun ⟨s, v, hs, hr, hv⟩ => ⟨s, hs, v, hr, hv⟩, fun ⟨s, hs, v, hr, hv⟩ => ⟨s, v, hs, hr, hv⟩⟩

/-- Generation-array membership predicate for `epsCloseLarge`. -/
private def largeSeen (seen : Array Nat) (gen : Nat) (u : Nat) : Bool :=
  if h : u < seen.size then seen[u] == gen else true

/-- General invariant specification for `epsCloseLarge`. -/
private theorem epsCloseLarge_inv (instrs : Array NfaInstr) (chars : Array Char) (pos : Nat)
    (atStart atEnd isWB : Bool) (gen : Nat)
    (hbounds : NfaTargetsInBounds instrs)
    (hstart : atStart = decide (pos = 0))
    (hend : atEnd = decide (pos = chars.size))
    (hwb : nfaHasWordBoundary instrs = true → isWB = isWordBoundaryAt chars pos)
    (S : Nat → Prop) :
    ∀ (fuel : Nat) (seen stack curr : Array Nat),
      seen.size = instrs.size →
      (∀ k (hk : k < seen.size), seen[k] ≤ gen) →
      (∀ u, u < instrs.size → largeSeen seen gen u = true →
        ¬IsAccept instrs u ∧
        (IsConsuming instrs u → u ∈ curr.toList) ∧
        (∀ v, NfaEpsStep instrs chars pos u v →
          largeSeen seen gen v = true ∨ v ∈ stack.toList) ∧
        (∃ s, S s ∧ NfaEpsReach instrs chars pos s u)) →
      (∀ u ∈ stack.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
      (∀ u ∈ curr.toList, IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
      (∀ s, S s → s < instrs.size ∧ (largeSeen seen gen s = true ∨ s ∈ stack.toList)) →
      stack.size + 2 * unseenCount instrs.size (largeSeen seen gen) < fuel →
      let res := epsCloseLarge instrs atStart atEnd isWB gen fuel seen stack curr
      res.2.1.size = instrs.size ∧
      (∀ k (hk : k < res.2.1.size), res.2.1[k] ≤ gen) ∧
      (res.1 = true ↔ ∃ s v, S s ∧ NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
      (res.1 = false → res.2.2.2.size = 0 ∧
        ∀ u, u ∈ res.2.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel' ih =>
    intro seen stack curr hseen_sz hseen_le hseen hstack hcurr hS hfuel
    unfold epsCloseLarge
    dsimp only
    by_cases hst : stack.size > 0
    · simp only [hst, ↓reduceDIte]
      let id := stack[stack.size - 1]
      let stack' := stack.pop
      have hid_mem : id ∈ stack.toList := (mem_array_iff_pop_or_last stack hst id).mpr (Or.inl rfl)
      have ⟨hid_lt, s_id, hS_id, hreach_id⟩ := hstack id hid_mem
      have hid_seen : id < seen.size := hseen_sz.symm ▸ hid_lt
      have hst'_sz : stack'.size = stack.size - 1 := Array.size_pop
      have hstack'_inv : ∀ u ∈ stack'.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u :=
        fun u hu => hstack u ((mem_array_iff_pop_or_last stack hst u).mpr (Or.inr hu))
      have hpop_mem : ∀ u, u ∈ stack.toList ↔ u = id ∨ u ∈ stack'.toList :=
        fun u => mem_array_iff_pop_or_last stack hst u
      have hid_seen' : stack[stack.size - 1] < seen.size := hid_seen
      simp only [hid_seen', ↓reduceDIte]
      by_cases hseen_eq : seen[id] = gen
      · have halr : (seen[stack[stack.size - 1]] == gen) = true := beq_iff_eq.mpr hseen_eq
        simp only [halr, ↓reduceIte]
        have halr_seen : largeSeen seen gen id = true := by
          unfold largeSeen; simp [hid_seen, hseen_eq]
        apply ih seen stack' curr hseen_sz hseen_le
        · intro u hu hsu
          rcases hseen u hu hsu with ⟨hna, huc, hstep, hsrc⟩
          refine ⟨hna, huc, fun v hv => ?_, hsrc⟩
          rcases hstep v hv with hvs | hvs
          · exact Or.inl hvs
          · rcases (hpop_mem v).mp hvs with rfl | hvs'
            · exact Or.inl halr_seen
            · exact Or.inr hvs'
        · exact hstack'_inv
        · exact hcurr
        · intro s hs
          rcases hS s hs with ⟨hslt, hss | hss⟩
          · exact ⟨hslt, Or.inl hss⟩
          · rcases (hpop_mem s).mp hss with rfl | hss'
            · exact ⟨hslt, Or.inl halr_seen⟩
            · exact ⟨hslt, Or.inr hss'⟩
        · omega
      · have halr : (seen[stack[stack.size - 1]] == gen) = false := beq_false_of_ne hseen_eq
        have hid_lt' : stack[stack.size - 1] < instrs.size := hid_lt
        simp only [halr, Bool.false_eq_true, ↓reduceIte, hid_lt', ↓reduceDIte]
        let seen' := seen.set id gen hid_seen
        have hseen'_sz : seen'.size = instrs.size := by rw [Array.size_set]; exact hseen_sz
        have hseen'_le : ∀ k (hk : k < seen'.size), seen'[k] ≤ gen := by
          intro k hk
          by_cases hkeq : id = k
          · subst hkeq; simp [seen']
          · have hk0 : k < seen.size := by rw [Array.size_set] at hk; exact hk
            rw [Array.getElem_set_ne hid_seen hk0 hkeq]
            exact hseen_le k hk0
        have hfalse_seen : largeSeen seen gen id = false := by
          unfold largeSeen; simp [hid_seen, beq_false_of_ne hseen_eq]
        have hseen'_id : largeSeen seen' gen id = true := by
          unfold largeSeen
          have hlt' : id < seen'.size := by rw [hseen'_sz]; exact hid_lt
          simp only [hlt', ↓reduceDIte, seen', Array.getElem_set_self, beq_self_eq_true]
        have hseen'_other : ∀ u, u ≠ id → largeSeen seen' gen u = largeSeen seen gen u := by
          intro u hne
          unfold largeSeen
          by_cases hu : u < seen.size
          · have hu' : u < seen'.size := by rw [Array.size_set]; exact hu
            simp only [hu, hu', ↓reduceDIte, seen', Array.getElem_set_ne hid_seen hu (Ne.symm hne)]
          · have hu' : ¬(u < seen'.size) := by rw [Array.size_set]; exact hu
            simp only [hu, hu', ↓reduceDIte]
        have hseen'_mono : ∀ u, largeSeen seen gen u = true → largeSeen seen' gen u = true := by
          intro u hu
          by_cases hueq : u = id
          · subst hueq; exact hseen'_id
          · rw [hseen'_other u hueq]; exact hu
        have hunseen_drop : unseenCount instrs.size (largeSeen seen' gen) + 1 =
            unseenCount instrs.size (largeSeen seen gen) :=
          unseenCount_set_true hid_lt hfalse_seen hseen'_id hseen'_other
        have hstep_push : ∀ (stackNew currNew : Array Nat),
            (∀ u ∈ stack'.toList, u ∈ stackNew.toList) →
            (∀ u ∈ stackNew.toList, u < instrs.size ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
            (∀ u ∈ curr.toList, u ∈ currNew.toList) →
            (∀ u ∈ currNew.toList, IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) →
            ¬IsAccept instrs id →
            (IsConsuming instrs id → id ∈ currNew.toList) →
            (∀ v, NfaEpsStep instrs chars pos id v →
              largeSeen seen' gen v = true ∨ v ∈ stackNew.toList) →
            stackNew.size ≤ stack.size + 1 →
            let res := epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stackNew currNew
            res.2.1.size = instrs.size ∧
            (∀ k (hk : k < res.2.1.size), res.2.1[k] ≤ gen) ∧
            (res.1 = true ↔ ∃ s v, S s ∧ NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
            (res.1 = false → res.2.2.2.size = 0 ∧
              ∀ u, u ∈ res.2.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u) := by
          intro stackNew currNew hst_sub hst_new hcu_sub hcu_new hid_na hid_cons hid_eps hsz_new
          apply ih seen' stackNew currNew hseen'_sz hseen'_le
          · intro u hu hsu
            by_cases hueq : u = id
            · subst hueq
              exact ⟨hid_na, hid_cons, hid_eps, s_id, hS_id, hreach_id⟩
            · rw [hseen'_other u hueq] at hsu
              rcases hseen u hu hsu with ⟨hna, huc, hst_u, hsrc⟩
              refine ⟨hna, fun hc => hcu_sub u (huc hc), fun v hv => ?_, hsrc⟩
              rcases hst_u v hv with hvs | hvs
              · exact Or.inl (hseen'_mono v hvs)
              · rcases (hpop_mem v).mp hvs with rfl | hvs'
                · exact Or.inl hseen'_id
                · exact Or.inr (hst_sub v hvs')
          · exact hst_new
          · exact hcu_new
          · intro s hs
            rcases hS s hs with ⟨hslt, hss | hss⟩
            · exact ⟨hslt, Or.inl (hseen'_mono s hss)⟩
            · rcases (hpop_mem s).mp hss with rfl | hss'
              · exact ⟨hslt, Or.inl hseen'_id⟩
              · exact ⟨hslt, Or.inr (hst_sub s hss')⟩
          · omega
        have hb_id := hbounds id hid_lt
        have hstep_from_id : ∀ {v : Nat}, NfaEpsStep instrs chars pos id v →
            ∃ s, S s ∧ NfaEpsReach instrs chars pos s v := fun {v} hv =>
          ⟨s_id, hS_id, nfaEpsReach_trans hreach_id (.step hv (.refl v))⟩
        let P (res : Bool × Array Nat × Array Nat × Array Nat) : Prop :=
          res.2.1.size = instrs.size ∧
          (∀ k (hk : k < res.2.1.size), res.2.1[k] ≤ gen) ∧
          (res.1 = true ↔ ∃ s v, S s ∧ NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
          (res.1 = false → res.2.2.2.size = 0 ∧
            ∀ u, u ∈ res.2.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s, S s ∧ NfaEpsReach instrs chars pos s u)
        suffices hP : P (match instrs[id] with
            | .accept => (true, seen', curr, stack')
            | .jump nxt => epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' (stack'.push nxt) curr
            | .split a b => epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' ((stack'.push b).push a) curr
            | .assertStart nxt =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' (if atStart then stack'.push nxt else stack') curr
            | .assertEnd nxt =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' (if atEnd then stack'.push nxt else stack') curr
            | .assertWordBoundary neg nxt =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' (if xor isWB neg then stack'.push nxt else stack') curr
            | .char _ _ | .any _ | .charClass _ _ =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack' (curr.push id)) by
          exact hP
        cases hg : instrs[id] with
        | accept =>
          refine ⟨hseen'_sz, hseen'_le, ?_, fun h => by cases h⟩
          simp only [true_iff]
          exact ⟨s_id, id, hS_id, hreach_id, hid_lt, hg⟩
        | jump nxt =>
          rw [hg] at hb_id
          have he_nxt : NfaEpsStep instrs chars pos id nxt := ⟨hid_lt, by rw [hg]⟩
          apply hstep_push (stack'.push nxt) curr
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hstack'_inv u hu'
            · exact ⟨hb_id, hstep_from_id he_nxt⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; subst hst_v
            exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))
          · rw [Array.size_push, hst'_sz]; omega
        | split a b =>
          rw [hg] at hb_id
          have he_a : NfaEpsStep instrs chars pos id a := ⟨hid_lt, by rw [hg]; exact Or.inl rfl⟩
          have he_b : NfaEpsStep instrs chars pos id b := ⟨hid_lt, by rw [hg]; exact Or.inr rfl⟩
          apply hstep_push ((stack'.push b).push a) curr
          · intro u hu
            exact (mem_array_push_iff _ _ _).mpr (Or.inl ((mem_array_push_iff _ _ _).mpr (Or.inl hu)))
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu1 | rfl
            · rcases (mem_array_push_iff _ _ _).mp hu1 with hu2 | rfl
              · exact hstack'_inv u hu2
              · exact ⟨hb_id.2, hstep_from_id he_b⟩
            · exact ⟨hb_id.1, hstep_from_id he_a⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with rfl | rfl
            · exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))
            · exact Or.inr ((mem_array_push_iff _ _ _).mpr (Or.inl ((mem_array_push_iff _ _ _).mpr (Or.inr rfl))))
          · rw [Array.size_push, Array.size_push, hst'_sz]; omega
        | assertStart nxt =>
          rw [hg] at hb_id
          apply hstep_push (if atStart then stack'.push nxt else stack') curr
          · intro u hu; cases atStart <;> simp [hu]
          · intro u hu
            cases has : atStart
            · simp only [has, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [has, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · have hp0 : pos = 0 := of_decide_eq_true (hstart ▸ has)
                exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg]; exact ⟨hp0, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hp0, rfl⟩
            have has : atStart = true := by rw [hstart, hp0]; decide
            exact Or.inr (by simp [has])
          · cases atStart <;> simp [Array.size_push, hst'_sz] <;> omega
        | assertEnd nxt =>
          rw [hg] at hb_id
          apply hstep_push (if atEnd then stack'.push nxt else stack') curr
          · intro u hu; cases atEnd <;> simp [hu]
          · intro u hu
            cases hae : atEnd
            · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [hae, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · have hpe : pos = chars.size := of_decide_eq_true (hend ▸ hae)
                exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg]; exact ⟨hpe, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hpe, rfl⟩
            have hae : atEnd = true := by rw [hend, hpe]; simp
            exact Or.inr (by simp [hae])
          · cases atEnd <;> simp [Array.size_push, hst'_sz] <;> omega
        | assertWordBoundary neg nxt =>
          rw [hg] at hb_id
          have hhaswb : nfaHasWordBoundary instrs = true := by
            cases h : nfaHasWordBoundary instrs with
            | true => rfl
            | false => exact absurd hg (nfaHasWordBoundary_false_no_wb h id hid_lt neg nxt)
          have hwb_eq : isWB = isWordBoundaryAt chars pos := hwb hhaswb
          apply hstep_push (if xor isWB neg then stack'.push nxt else stack') curr
          · intro u hu; cases xor isWB neg <;> simp [hu]
          · intro u hu
            cases hx : xor isWB neg
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hu; exact hstack'_inv u hu
            · simp only [hx, ↓reduceIte, mem_array_push_iff] at hu
              rcases hu with hu' | rfl
              · exact hstack'_inv u hu'
              · exact ⟨hb_id, hstep_from_id ⟨hid_lt, by rw [hg, ← hwb_eq]; exact ⟨hx, rfl⟩⟩⟩
          · intro u hu; exact hu
          · exact hcurr
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · rintro ⟨_, hcm⟩; rw [hg] at hcm; cases hcm
          · intro v hv
            rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v
            rcases hst_v with ⟨hx, rfl⟩
            rw [← hwb_eq] at hx
            exact Or.inr (by simp [hx])
          · cases xor isWB neg <;> simp [Array.size_push, hst'_sz] <;> omega
        | char c nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
        | any nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
        | charClass cc nxt =>
          apply hstep_push stack' (curr.push id)
          · intro u hu; exact hu
          · exact hstack'_inv
          · intro u hu; exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
          · intro u hu
            rcases (mem_array_push_iff _ _ _).mp hu with hu' | rfl
            · exact hcurr u hu'
            · exact ⟨⟨hid_lt, by rw [hg]; trivial⟩, s_id, hS_id, hreach_id⟩
          · rintro ⟨_, hacc⟩; rw [hg] at hacc; cases hacc
          · intro _; exact (mem_array_push_iff _ _ _).mpr (Or.inr rfl)
          · intro v hv; rcases hv with ⟨_, hst_v⟩; rw [hg] at hst_v; exact False.elim hst_v
          · rw [hst'_sz]; omega
    · simp only [hst, ↓reduceDIte]
      have hst_sz0 : stack.size = 0 := by omega
      have hst_nil : ∀ u, u ∉ stack.toList := by
        intro u hu
        have hlen : stack.toList.length = 0 := by rw [Array.length_toList]; exact hst_sz0
        cases htl : stack.toList with
        | nil => rw [htl] at hu; cases hu
        | cons _ _ => rw [htl] at hlen; cases hlen
      have hclosed : ∀ u v, (u < instrs.size ∧ largeSeen seen gen u = true) →
          NfaEpsStep instrs chars pos u v →
          v < instrs.size ∧ largeSeen seen gen v = true := by
        intro u v ⟨hu, hsu⟩ hv
        have hv_lt : v < instrs.size := by
          rcases hv with ⟨_, hst_v⟩
          have hb := hbounds u hu
          cases hg : instrs[u] <;> rw [hg] at hst_v hb
          · exact False.elim hst_v
          · exact False.elim hst_v
          · exact False.elim hst_v
          · exact False.elim hst_v
          · subst hst_v; exact hb
          · rcases hst_v with rfl | rfl; exact hb.1; exact hb.2
          · rcases hst_v with ⟨_, rfl⟩; exact hb
          · rcases hst_v with ⟨_, rfl⟩; exact hb
          · rcases hst_v with ⟨_, rfl⟩; exact hb
        rcases (hseen u hu hsu).2.2.1 v hv with hvs | hvs
        · exact ⟨hv_lt, hvs⟩
        · exact absurd hvs (hst_nil v)
      have hall_reach : ∀ s v, S s → NfaEpsReach instrs chars pos s v →
          v < instrs.size ∧ largeSeen seen gen v = true := by
        intro s v hs hr
        rcases hS s hs with ⟨hslt, hss | hss⟩
        · exact nfaEpsReach_closed hclosed ⟨hslt, hss⟩ hr
        · exact absurd hss (hst_nil s)
      refine ⟨hseen_sz, hseen_le, ?_, fun _ => ⟨hst_sz0, fun u => ?_⟩⟩
      · constructor
        · intro h; cases h
        · rintro ⟨s, v, hs, hr, hvacc⟩
          rcases hall_reach s v hs hr with ⟨hvlt, hvseen⟩
          exact absurd hvacc (hseen v hvlt hvseen).1
      · constructor
        · exact hcurr u
        · rintro ⟨huc, s, hs, hr⟩
          rcases hall_reach s u hs hr with ⟨hult, huseen⟩
          exact (hseen u hult huseen).2.1 huc

/-- Exactness of `epsCloseLarge` from a fresh generation `gen` (`∀ k, seen[k] < gen`). -/
theorem epsCloseLarge_spec (instrs : Array NfaInstr) (chars : Array Char) (pos : Nat)
    (atStart atEnd isWB : Bool) (gen : Nat) (seen stack curr : Array Nat)
    (hbounds : NfaTargetsInBounds instrs)
    (hstart : atStart = decide (pos = 0))
    (hend : atEnd = decide (pos = chars.size))
    (hwb : nfaHasWordBoundary instrs = true → isWB = isWordBoundaryAt chars pos)
    (hseen_sz : seen.size = instrs.size)
    (hseen_lt : ∀ k (hk : k < seen.size), seen[k] < gen)
    (hstack : ∀ u ∈ stack.toList, u < instrs.size)
    (hcurr0 : curr.size = 0) :
    let res := epsCloseLarge instrs atStart atEnd isWB gen (stack.size + instrs.size * 2 + 2) seen stack curr
    res.2.1.size = instrs.size ∧
    (∀ k (hk : k < res.2.1.size), res.2.1[k] ≤ gen) ∧
    (res.1 = true ↔ ∃ s ∈ stack.toList, ∃ v, NfaEpsReach instrs chars pos s v ∧ IsAccept instrs v) ∧
    (res.1 = false → res.2.2.2.size = 0 ∧
      ∀ u, u ∈ res.2.2.1.toList ↔ IsConsuming instrs u ∧ ∃ s ∈ stack.toList, NfaEpsReach instrs chars pos s u) := by
  have hfresh : ∀ u, u < instrs.size → largeSeen seen gen u = false := by
    intro u hu
    have hu' : u < seen.size := hseen_sz.symm ▸ hu
    unfold largeSeen
    simp only [hu', ↓reduceDIte]
    exact beq_false_of_ne (Nat.ne_of_lt (hseen_lt u hu'))
  have hcurr_nil : ∀ u, u ∉ curr.toList := by
    intro u hu
    have hlen : curr.toList.length = 0 := by rw [Array.length_toList]; exact hcurr0
    cases htl : curr.toList with
    | nil => rw [htl] at hu; cases hu
    | cons _ _ => rw [htl] at hlen; cases hlen
  have hfuel : stack.size + 2 * unseenCount instrs.size (largeSeen seen gen) < stack.size + instrs.size * 2 + 2 := by
    have := unseenCount_le instrs.size (largeSeen seen gen); omega
  have h := epsCloseLarge_inv instrs chars pos atStart atEnd isWB gen hbounds hstart hend hwb
    (fun s => s ∈ stack.toList) (stack.size + instrs.size * 2 + 2) seen stack curr
    hseen_sz (fun k hk => Nat.le_of_lt (hseen_lt k hk))
    (fun u hu hs => by rw [hfresh u hu] at hs; cases hs)
    (fun u hu => ⟨hstack u hu, u, hu, .refl u⟩)
    (fun u hu => absurd hu (hcurr_nil u))
    (fun s hs => ⟨hstack s hs, Or.inr hs⟩)
    hfuel
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  rw [h.2.2.1]
  exact ⟨fun ⟨s, v, hs, hr, hv⟩ => ⟨s, hs, v, hr, hv⟩, fun ⟨s, hs, v, hr, hv⟩ => ⟨s, v, hs, hr, hv⟩⟩

/-- Exactness of `stepNfaChars`: collects all character-step successors and preserves state bounds. -/
theorem stepNfaChars_spec (instrs : Array NfaInstr) (ch : Char) (curr : Array Nat)
    (hbounds : NfaTargetsInBounds instrs) :
    ∀ (idx : Nat) (out : Array Nat),
      (∀ u ∈ out.toList, u < instrs.size) →
      (∀ v ∈ (stepNfaChars instrs ch curr idx out).toList, v < instrs.size) ∧
      (∀ v, v ∈ (stepNfaChars instrs ch curr idx out).toList ↔
        v ∈ out.toList ∨ ∃ (j : Nat) (hj : j < curr.size), idx ≤ j ∧ NfaCharStep instrs ch curr[j] v) := by
  intro idx out hout
  induction hrem : curr.size - idx generalizing idx out with
  | zero =>
    have hge : ¬(idx < curr.size) := by omega
    rw [stepNfaChars]
    simp only [hge, ↓reduceDIte]
    refine ⟨hout, fun v => ?_⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨j, hj, hij, _⟩)
      · exact h
      · omega
  | succ k ih =>
    have hlt : idx < curr.size := by omega
    rw [stepNfaChars]
    simp only [hlt, ↓reduceDIte]
    let id := curr[idx]
    let out' :=
      if hid : id < instrs.size then
        match instrs[id] with
        | .char c nxt => if ch == c then out.push nxt else out
        | .any nxt => if !isLineTerminator ch then out.push nxt else out
        | .charClass cc nxt => if matchCompiledCharClass cc ch then out.push nxt else out
        | _ => out
      else out
    have hout'_mem : ∀ v, v ∈ out'.toList ↔ v ∈ out.toList ∨ NfaCharStep instrs ch id v := by
      intro v
      dsimp only [out']
      by_cases hid : id < instrs.size
      · simp only [hid, ↓reduceDIte]
        cases hg : instrs[id] with
        | char c nxt =>
          by_cases hch : ch = c
          · subst hch
            simp only [beq_self_eq_true, ↓reduceIte, mem_array_push_iff]
            constructor
            · rintro (h | rfl); exact Or.inl h; exact Or.inr ⟨hid, by rw [hg]; exact ⟨rfl, rfl⟩⟩
            · rintro (h | ⟨_, hst⟩); exact Or.inl h
              rw [hg] at hst; exact Or.inr hst.2
          · simp only [beq_false_of_ne hch, Bool.false_eq_true, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (h | ⟨_, hst⟩); exact h
              rw [hg] at hst; exact absurd hst.1 hch
        | any nxt =>
          cases hnl : isLineTerminator ch with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, mem_array_push_iff]
            constructor
            · rintro (h | rfl); exact Or.inl h; exact Or.inr ⟨hid, by rw [hg]; exact ⟨hnl, rfl⟩⟩
            · rintro (h | ⟨_, hst⟩); exact Or.inl h
              rw [hg] at hst; exact Or.inr hst.2
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (h | ⟨_, hst⟩); exact h
              rw [hg] at hst; dsimp only at hst; rw [hnl] at hst; cases hst.1
        | charClass cc nxt =>
          cases hmc : matchCompiledCharClass cc ch with
          | true =>
            simp only [hmc, ↓reduceIte, mem_array_push_iff]
            constructor
            · rintro (h | rfl); exact Or.inl h; exact Or.inr ⟨hid, by rw [hg]; exact ⟨hmc, rfl⟩⟩
            · rintro (h | ⟨_, hst⟩); exact Or.inl h
              rw [hg] at hst; exact Or.inr hst.2
          | false =>
            simp only [hmc, Bool.false_eq_true, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (h | ⟨_, hst⟩); exact h
              rw [hg] at hst; dsimp only at hst; rw [hmc] at hst; cases hst.1
        | accept | jump _ | split _ _ | assertStart _ | assertEnd _ | assertWordBoundary _ _ =>
          constructor
          · exact Or.inl
          · rintro (h | ⟨_, hst⟩); exact h
            rw [hg] at hst; exact False.elim hst
      · simp only [hid, ↓reduceDIte]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h', _⟩); exact h; exact absurd h' hid
    have hout'_lt : ∀ v ∈ out'.toList, v < instrs.size := by
      intro v hv
      rcases (hout'_mem v).mp hv with h | ⟨hid, hst⟩
      · exact hout v h
      · have hb := hbounds id hid
        cases hg : instrs[id] <;> rw [hg] at hst hb
        · exact False.elim hst
        · rcases hst with ⟨_, rfl⟩; exact hb
        · rcases hst with ⟨_, rfl⟩; exact hb
        · rcases hst with ⟨_, rfl⟩; exact hb
        · exact False.elim hst
        · exact False.elim hst
        · exact False.elim hst
        · exact False.elim hst
        · exact False.elim hst
    rcases ih (idx + 1) out' hout'_lt (by omega) with ⟨hres_lt, hres_mem⟩
    refine ⟨hres_lt, fun v => ?_⟩
    change v ∈ (stepNfaChars instrs ch curr (idx + 1) out').toList ↔ _
    rw [hres_mem v, hout'_mem v]
    constructor
    · rintro ((h | hstep) | ⟨j, hj, hij, hstep⟩)
      · exact Or.inl h
      · exact Or.inr ⟨idx, hlt, Nat.le_refl _, hstep⟩
      · exact Or.inr ⟨j, hj, by omega, hstep⟩
    · rintro (h | ⟨j, hj, hij, hstep⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hjeq : j = idx
        · subst hjeq; exact Or.inl (Or.inr hstep)
        · exact Or.inr ⟨j, hj, by omega, hstep⟩

theorem stepNfaChars_zero_spec (instrs : Array NfaInstr) (ch : Char) (curr out : Array Nat)
    (hbounds : NfaTargetsInBounds instrs) (hout0 : out.size = 0) :
    (∀ v ∈ (stepNfaChars instrs ch curr 0 out).toList, v < instrs.size) ∧
    (∀ v, v ∈ (stepNfaChars instrs ch curr 0 out).toList ↔
      ∃ u ∈ curr.toList, NfaCharStep instrs ch u v) := by
  have hout_nil : ∀ u, u ∉ out.toList := by
    intro u hu
    have hlen : out.toList.length = 0 := by rw [Array.length_toList]; exact hout0
    cases htl : out.toList with
    | nil => rw [htl] at hu; cases hu
    | cons _ _ => rw [htl] at hlen; cases hlen
  rcases stepNfaChars_spec instrs ch curr hbounds 0 out (fun u hu => absurd hu (hout_nil u)) with
    ⟨hlt, hmem⟩
  refine ⟨hlt, fun v => ?_⟩
  rw [hmem v]
  constructor
  · rintro (h | ⟨j, hj, _, hstep⟩)
    · exact absurd h (hout_nil v)
    · exact ⟨curr[j], Array.getElem_mem_toList hj, hstep⟩
  · rintro ⟨u, hu, hstep⟩
    rcases List.getElem_of_mem hu with ⟨j, hj, hget⟩
    have hj' : j < curr.size := by simpa using hj
    have hget' : curr[j] = u := by simpa using hget
    exact Or.inr ⟨j, hj', Nat.zero_le _, hget' ▸ hstep⟩

/-! ### 5. UTF-8 Byte-Offset Bridge & Lockstep Simulator Verification (`runNfa`, `isMatch`, `test`) -/

/-- UTF-8 byte offset of the `i`-th character in `cs`. -/
private def utf8ByteOffset : List Char → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | c :: rest, i + 1 => c.utf8Size + utf8ByteOffset rest i

private theorem utf8ByteOffset_eq_flatMap (cs : List Char) :
    utf8ByteOffset cs cs.length = (cs.flatMap String.utf8EncodeChar).length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [utf8ByteOffset, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar, ih]

private theorem utf8ByteOffset_length_eq_utf8ByteSize (s : String) :
    utf8ByteOffset s.toList s.toList.length = s.utf8ByteSize := by
  rw [utf8ByteOffset_eq_flatMap]
  have h1 : s.utf8ByteSize = s.toByteArray.size := rfl
  have h2 : s.toByteArray = (String.ofList s.toList).toByteArray := by rw [String.ofList_toList]
  rw [h1, h2, String.toByteArray_ofList]
  rfl

private theorem utf8ByteOffset_succ {cs : List Char} {i : Nat} (hi : i < cs.length) :
    utf8ByteOffset cs (i + 1) = utf8ByteOffset cs i + cs[i].utf8Size := by
  induction cs generalizing i with
  | nil => cases hi
  | cons c rest ih =>
    cases i with
    | zero => simp [utf8ByteOffset]; cases rest <;> rfl
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [utf8ByteOffset, List.getElem_cons_succ]
      rw [ih (by omega), Nat.add_assoc]

private theorem utf8ByteOffset_strict_mono {cs : List Char} {i j : Nat}
    (hij : i < j) (hj : j ≤ cs.length) :
    utf8ByteOffset cs i < utf8ByteOffset cs j := by
  induction cs generalizing i j with
  | nil => simp at hj; omega
  | cons c rest ih =>
    cases j with
    | zero => omega
    | succ j' =>
      simp only [List.length_cons] at hj
      cases i with
      | zero =>
        simp only [utf8ByteOffset]
        have hpos := Char.utf8Size_pos c
        omega
      | succ i' =>
        simp only [utf8ByteOffset]
        have h := ih (i := i') (j := j') (by omega) (by omega)
        omega

private theorem utf8ByteOffset_eq_zero_iff {cs : List Char} {i : Nat} (hi : i ≤ cs.length) :
    utf8ByteOffset cs i = 0 ↔ i = 0 := by
  constructor
  · intro h
    cases i with
    | zero => rfl
    | succ i' =>
      have hpos : utf8ByteOffset cs 0 < utf8ByteOffset cs (i' + 1) :=
        utf8ByteOffset_strict_mono (Nat.zero_lt_succ _) hi
      have hz : utf8ByteOffset cs 0 = 0 := by cases cs <;> rfl
      omega
  · rintro rfl; cases cs <;> rfl

private theorem utf8GetAux_offset (cs : List Char) :
    ∀ (p : String.Pos.Raw) (i : Nat) (hi : i < cs.length),
      String.Pos.Raw.utf8GetAux cs p ⟨p.byteIdx + utf8ByteOffset cs i⟩ = cs[i] := by
  induction cs with
  | nil => intro _ _ hi; cases hi
  | cons c rest ih =>
    intro p i hi
    rw [String.Pos.Raw.utf8GetAux.eq_2]
    cases i with
    | zero =>
      have h0 : utf8ByteOffset (c :: rest) 0 = 0 := rfl
      simp [h0]
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [utf8ByteOffset, List.getElem_cons_succ]
      have hpos := Char.utf8Size_pos c
      have hne : p ≠ ⟨p.byteIdx + (c.utf8Size + utf8ByteOffset rest i')⟩ := by
        intro heq
        have hb := congrArg String.Pos.Raw.byteIdx heq
        dsimp only at hb
        omega
      simp only [hne, ↓reduceIte]
      have hnext : (p + c).byteIdx + utf8ByteOffset rest i' =
          p.byteIdx + (c.utf8Size + utf8ByteOffset rest i') := by
        rw [String.Pos.Raw.byteIdx_add_char]; omega
      have harg : (⟨p.byteIdx + (c.utf8Size + utf8ByteOffset rest i')⟩ : String.Pos.Raw) =
          ⟨(p + c).byteIdx + utf8ByteOffset rest i'⟩ := by
        congr 1; exact hnext.symm
      rw [harg]
      exact ih (p + c) i' (by omega)

private theorem rawPos_get_eq {s : String} {i : Nat} (hi : i < s.toList.length) :
    String.Pos.Raw.get s ⟨utf8ByteOffset s.toList i⟩ = s.toList[i] := by
  unfold String.Pos.Raw.get
  have h := utf8GetAux_offset s.toList ⟨0⟩ i hi
  simpa using h

private theorem rawPos_next_eq {s : String} {i : Nat} (hi : i < s.toList.length) :
    String.Pos.Raw.next s ⟨utf8ByteOffset s.toList i⟩ = ⟨utf8ByteOffset s.toList (i + 1)⟩ := by
  unfold String.Pos.Raw.next
  rw [rawPos_get_eq hi]
  ext
  rw [String.Pos.Raw.byteIdx_add_char, utf8ByteOffset_succ hi]

private theorem rawPos_atEnd_iff {s : String} {i : Nat} (hi : i ≤ s.toList.length) :
    String.Pos.Raw.atEnd s ⟨utf8ByteOffset s.toList i⟩ = decide (i = s.toList.length) := by
  unfold String.Pos.Raw.atEnd
  dsimp only
  rw [← utf8ByteOffset_length_eq_utf8ByteSize s]
  by_cases heq : i = s.toList.length
  · subst heq; simp
  · have hlt : utf8ByteOffset s.toList i < utf8ByteOffset s.toList s.toList.length :=
      utf8ByteOffset_strict_mono (by omega) (Nat.le_refl _)
    have hnot : ¬(utf8ByteOffset s.toList i ≥ utf8ByteOffset s.toList s.toList.length) := by omega
    simp [heq, hnot]

/-- Acceptance predicate from state `u` at character position `i`. -/
def NfaAcceptsFrom (instrs : Array NfaInstr) (chars : Array Char) (u i : Nat) : Prop :=
  ∃ v j, NfaPath instrs chars u i v j ∧ IsAccept instrs v

/-- Lockstep recurrence for `NfaAcceptsFrom` at the end of input (`i = chars.size`). -/
private theorem nfaAcceptsFrom_end_iff {instrs : Array NfaInstr} {chars : Array Char} {u : Nat} :
    NfaAcceptsFrom instrs chars u chars.size ↔
      ∃ v, NfaEpsReach instrs chars chars.size u v ∧ IsAccept instrs v := by
  constructor
  · rintro ⟨v, j, hp, hv⟩
    have hb := nfaPath_bounds hp
    have hj : j = chars.size := by omega
    subst hj
    have hpath_eps : ∀ {a b i' j' : Nat}, NfaPath instrs chars a i' b j' →
        i' = chars.size → NfaEpsReach instrs chars chars.size a b := by
      intro a b i' j' p hi'
      induction p with
      | refl _ _ _ => exact .refl _
      | eps he _ ih => subst hi'; exact .step he (ih rfl)
      | step hlt _ _ _ => omega
    exact ⟨v, hpath_eps hp rfl, hv⟩
  · rintro ⟨v, hr, hv⟩
    exact ⟨v, chars.size, nfaPath_of_epsReach hr (Nat.le_refl _), hv⟩

/-- Lockstep recurrence for `NfaAcceptsFrom` at an interior position (`i < chars.size`). -/
private theorem nfaAcceptsFrom_step_iff {instrs : Array NfaInstr} {chars : Array Char}
    {u i : Nat} (hi : i < chars.size) :
    NfaAcceptsFrom instrs chars u i ↔
      (∃ v, NfaEpsReach instrs chars i u v ∧ IsAccept instrs v) ∨
      (∃ v w, NfaEpsReach instrs chars i u v ∧ IsConsuming instrs v ∧
        NfaCharStep instrs chars[i] v w ∧ NfaAcceptsFrom instrs chars w (i + 1)) := by
  constructor
  · rintro ⟨acc, j, hp, hacc⟩
    have hrec : ∀ {a i' b j' : Nat}, NfaPath instrs chars a i' b j' →
        i' = i → IsAccept instrs b →
        (∃ v, NfaEpsReach instrs chars i a v ∧ IsAccept instrs v) ∨
        (∃ v w, NfaEpsReach instrs chars i a v ∧ IsConsuming instrs v ∧
          NfaCharStep instrs chars[i] v w ∧ NfaAcceptsFrom instrs chars w (i + 1)) := by
      intro a i' b j' p
      induction p with
      | refl a' _ _ =>
        intro _ hb; exact Or.inl ⟨a', .refl a', hb⟩
      | eps he _ ih =>
        intro hi' hb
        subst hi'
        rcases ih rfl hb with ⟨v, hr, hv⟩ | ⟨v, w, hr, hc, hch, hrest⟩
        · exact Or.inl ⟨v, .step he hr, hv⟩
        · exact Or.inr ⟨v, w, .step he hr, hc, hch, hrest⟩
      | @step a' w' b' i' j' hlt hc hrest _ =>
        intro hi' hb
        subst hi'
        exact Or.inr ⟨a', w', .refl a', nfaCharStep_isConsuming hc, hc, ⟨b', j', hrest, hb⟩⟩
    exact hrec hp rfl hacc
  · rintro (⟨v, hr, hv⟩ | ⟨v, w, hr, _, hch, ⟨acc, j, hrest, hacc⟩⟩)
    · exact ⟨v, i, nfaPath_of_epsReach hr (Nat.le_of_lt hi), hv⟩
    · exact ⟨acc, j, nfaPath_trans (nfaPath_of_epsReach hr (Nat.le_of_lt hi)) (.step hi hch hrest), hacc⟩

/-- Semantic invariant of the lockstep Thompson NFA frontier `(idx, seeds)`. -/
def LockstepAccepts (nfa : Nfa) (chars : Array Char) (idx : Nat) (seeds : List Nat) : Prop :=
  (∃ u ∈ seeds, NfaAcceptsFrom nfa.instrs chars u idx) ∨
  (∃ k, idx ≤ k ∧ k ≤ chars.size ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
    NfaAcceptsFrom nfa.instrs chars nfa.start k)

private theorem isWordBoundaryAt_eq_prev_end (chars : Array Char) (prevIsWord : Bool)
    (hprev : prevIsWord = if chars.size == 0 then false else isWordAt chars (chars.size - 1)) :
    isWordBoundaryAt chars chars.size = prevIsWord := by
  unfold isWordBoundaryAt
  rw [← hprev]
  unfold isWordAt
  have hnone : chars[chars.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  rw [hnone]
  cases prevIsWord <;> rfl

private theorem isWordBoundaryAt_eq_prev_mid (chars : Array Char) (idx : Nat)
    (hi : idx < chars.size) (prevIsWord : Bool)
    (hprev : prevIsWord = if idx == 0 then false else isWordAt chars (idx - 1)) :
    isWordBoundaryAt chars idx = (prevIsWord != isAsciiWord chars[idx]) := by
  unfold isWordBoundaryAt
  rw [← hprev]
  unfold isWordAt
  have hsome : chars[idx]? = some chars[idx] := Array.getElem?_eq_getElem hi
  rw [hsome]

/-- Exactness of `runNfaSmall.go` at every UTF-8 byte position corresponding to character index `idx`. -/
private theorem runNfaSmall_go_iff (nfa : Nfa) (s : String)
    (hinv : CompiledNfaInv nfa) (hsz128 : nfa.instrs.size ≤ 128) :
    ∀ (idx : Nat), idx ≤ s.toList.length → ∀ (prevIsWord : Bool) (seeds curr : Array Nat),
      (nfa.hasWordBoundary = true →
        prevIsWord = if idx == 0 then false else isWordAt s.toList.toArray (idx - 1)) →
      (∀ u ∈ seeds.toList, u < nfa.instrs.size) →
      curr.size = 0 →
      (runNfaSmall.go nfa s nfa.instrs nfa.hasWordBoundary nfa.anchoredStart
        ⟨utf8ByteOffset s.toList idx⟩ prevIsWord seeds curr = true ↔
        LockstepAccepts nfa s.toList.toArray idx seeds.toList) := by
  let chars := s.toList.toArray
  have hchars_sz : chars.size = s.toList.length := List.size_toArray
  intro idx
  induction hrem : s.toList.length - idx generalizing idx with
  | zero =>
    intro hi prevIsWord seeds curr hprev hseeds hcurr0
    have hidx_eq : idx = s.toList.length := by omega
    subst hidx_eq
    rw [runNfaSmall.go]
    have hatEnd : String.Pos.Raw.atEnd s ⟨utf8ByteOffset s.toList s.toList.length⟩ = true := by
      rw [rawPos_atEnd_iff (Nat.le_refl _)]; simp
    simp only [hatEnd, ↓reduceDIte]
    have hatStart : (utf8ByteOffset s.toList s.toList.length == 0) = decide (s.toList.length = 0) := by
      by_cases h0 : s.toList.length = 0
      · have hbo : utf8ByteOffset s.toList s.toList.length = 0 :=
          (utf8ByteOffset_eq_zero_iff (Nat.le_refl _)).mpr h0
        rw [hbo]; simp [h0]
      · have hne : utf8ByteOffset s.toList s.toList.length ≠ 0 :=
          mt (utf8ByteOffset_eq_zero_iff (Nat.le_refl _)).mp h0
        simp [h0, beq_false_of_ne hne]
    let stack := if !nfa.anchoredStart || (utf8ByteOffset s.toList s.toList.length == 0)
      then seeds.push nfa.start else seeds
    have hstack_lt : ∀ u ∈ stack.toList, u < nfa.instrs.size := by
      intro u hu
      dsimp only [stack] at hu
      split at hu
      · rcases (mem_array_push_iff _ _ _).mp hu with h | rfl
        · exact hseeds u h
        · exact hinv.start_lt
      · exact hseeds u hu
    have hwb_ok : nfaHasWordBoundary nfa.instrs = true →
        (if nfa.hasWordBoundary then prevIsWord else false) = isWordBoundaryAt chars chars.size := by
      intro hwb
      rw [← hinv.hasWB_eq] at hwb
      simp only [hwb, ↓reduceIte]
      have hp := hprev hwb
      rw [← hchars_sz] at hp
      exact (isWordBoundaryAt_eq_prev_end chars prevIsWord hp).symm
    have heps := epsCloseSmall_spec nfa.instrs chars chars.size
      (utf8ByteOffset s.toList s.toList.length == 0) true
      (if nfa.hasWordBoundary then prevIsWord else false) stack curr
      hsz128 hinv.targets_in_bounds (by rw [hatStart, hchars_sz]) (by simp) hwb_ok hstack_lt hcurr0
    have hres_eq : (epsCloseSmall nfa.instrs (utf8ByteOffset s.toList s.toList.length == 0) true
        (if nfa.hasWordBoundary then prevIsWord else false) (stack.size + nfa.instrs.size * 2 + 2)
        0 0 stack curr).1 = true ↔
        ∃ u ∈ stack.toList, NfaAcceptsFrom nfa.instrs chars u chars.size := by
      rw [heps.1]
      constructor
      · rintro ⟨u, hu, v, hr, hv⟩; exact ⟨u, hu, nfaAcceptsFrom_end_iff.mpr ⟨v, hr, hv⟩⟩
      · rintro ⟨u, hu, hacc⟩; rcases nfaAcceptsFrom_end_iff.mp hacc with ⟨v, hr, hv⟩
        exact ⟨u, hu, v, hr, hv⟩
    change (epsCloseSmall nfa.instrs (utf8ByteOffset s.toList s.toList.length == 0) true
        (if nfa.hasWordBoundary then prevIsWord else false) (stack.size + nfa.instrs.size * 2 + 2)
        0 0 stack curr).1 = true ↔ _
    rw [hres_eq]
    unfold LockstepAccepts
    rw [hchars_sz]
    dsimp only [stack]
    rw [hatStart]
    constructor
    · rintro ⟨u, hu, hacc⟩
      by_cases hcond : (!nfa.anchoredStart || decide (s.toList.length = 0)) = true
      · simp only [hcond, ↓reduceIte, mem_array_push_iff] at hu
        rcases hu with hu' | rfl
        · exact Or.inl ⟨u, hu', hacc⟩
        · refine Or.inr ⟨s.toList.length, Nat.le_refl _, Nat.le_refl _, ?_, hacc⟩
          rcases Bool.or_eq_true _ _ |>.mp hcond with ha | h0
          · left; cases h : nfa.anchoredStart <;> simp [h] at ha ⊢
          · right; exact of_decide_eq_true h0
      · have hf : (!nfa.anchoredStart || decide (s.toList.length = 0)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hu
        exact Or.inl ⟨u, hu, hacc⟩
    · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
      · refine ⟨u, ?_, hacc⟩
        cases (!nfa.anchoredStart || decide (s.toList.length = 0))
        · exact hu
        · exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
      · have hk_eq : k = s.toList.length := by omega
        rw [hk_eq] at hanc hacc
        have hcond : (!nfa.anchoredStart || decide (s.toList.length = 0)) = true := by
          rcases hanc with ha | h0
          · simp [ha]
          · simp [h0]
        exact ⟨nfa.start, by simp only [hcond, ↓reduceIte, mem_array_push_iff]; exact Or.inr trivial, hacc⟩
  | succ rem' ih =>
    intro hi prevIsWord seeds curr hprev hseeds hcurr0
    have hidx_lt : idx < s.toList.length := by omega
    have hidx_lt_c : idx < chars.size := by rw [hchars_sz]; exact hidx_lt
    rw [runNfaSmall.go]
    have hatEnd : String.Pos.Raw.atEnd s ⟨utf8ByteOffset s.toList idx⟩ = false := by
      rw [rawPos_atEnd_iff hi]; exact decide_eq_false (by omega)
    simp only [hatEnd, Bool.false_eq_true, ↓reduceDIte]
    have hget_ch : String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩ = chars[idx] := by
      rw [rawPos_get_eq hidx_lt]; rfl
    have hnext_pos : String.Pos.Raw.next s ⟨utf8ByteOffset s.toList idx⟩ =
        ⟨utf8ByteOffset s.toList (idx + 1)⟩ := rawPos_next_eq hidx_lt
    have hatStart : (utf8ByteOffset s.toList idx == 0) = decide (idx = 0) := by
      by_cases h0 : idx = 0
      · have hbo : utf8ByteOffset s.toList idx = 0 := (utf8ByteOffset_eq_zero_iff hi).mpr h0
        rw [hbo]; simp [h0]
      · have hne : utf8ByteOffset s.toList idx ≠ 0 := mt (utf8ByteOffset_eq_zero_iff hi).mp h0
        simp [h0, beq_false_of_ne hne]
    have hnext_prev : nfa.hasWordBoundary = true →
        (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) =
        if (idx + 1) == 0 then false else isWordAt chars (idx + 1 - 1) := by
      intro hwb
      simp only [hwb, ↓reduceIte, Nat.add_sub_cancel]
      unfold isWordAt
      simp [Array.getElem?_eq_getElem hidx_lt_c]
    -- Helper proving the standard epsCloseSmall + stepNfaChars branch
    have hgeneral_branch : ∀ (stack : Array Nat),
        (∀ u ∈ stack.toList, u < nfa.instrs.size) →
        (∀ u, u ∈ stack.toList ↔ u ∈ seeds.toList ∨ ((nfa.anchoredStart = false ∨ idx = 0) ∧ u = nfa.start)) →
        ((let isWB := if nfa.hasWordBoundary then prevIsWord != (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) else false
          let (accepted, curr', emptyBuf) := epsCloseSmall nfa.instrs (utf8ByteOffset s.toList idx == 0) false isWB
            (stack.size + nfa.instrs.size * 2 + 2) 0 0 stack curr
          (if accepted then true
           else if nfa.anchoredStart && curr'.isEmpty then false
           else runNfaSmall.go nfa s nfa.instrs nfa.hasWordBoundary nfa.anchoredStart
             ⟨utf8ByteOffset s.toList (idx + 1)⟩ (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false)
             (stepNfaChars nfa.instrs chars[idx] curr' 0 emptyBuf) (curr'.shrink 0)) = true) ↔
         LockstepAccepts nfa chars idx seeds.toList) := by
      intro stack hstack_lt hstack_iff
      dsimp only
      let isWB := if nfa.hasWordBoundary then prevIsWord != (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) else false
      have hwb_ok : nfaHasWordBoundary nfa.instrs = true → isWB = isWordBoundaryAt chars idx := by
        intro hwb
        rw [← hinv.hasWB_eq] at hwb
        dsimp only [isWB]
        simp only [hwb, ↓reduceIte]
        exact (isWordBoundaryAt_eq_prev_mid chars idx hidx_lt_c prevIsWord (hprev hwb)).symm
      have heps := epsCloseSmall_spec nfa.instrs chars idx
        (utf8ByteOffset s.toList idx == 0) false isWB stack curr
        hsz128 hinv.targets_in_bounds hatStart (by simp [Nat.ne_of_lt hidx_lt_c]) hwb_ok hstack_lt hcurr0
      rcases heps_eq : epsCloseSmall nfa.instrs (utf8ByteOffset s.toList idx == 0) false isWB
          (stack.size + nfa.instrs.size * 2 + 2) 0 0 stack curr with ⟨accepted, curr', emptyBuf⟩
      rw [heps_eq] at heps
      dsimp only at heps ⊢
      have hlock_split : LockstepAccepts nfa chars idx seeds.toList ↔
          (∃ u ∈ stack.toList, ∃ v, NfaEpsReach nfa.instrs chars idx u v ∧ IsAccept nfa.instrs v) ∨
          (∃ u ∈ stack.toList, ∃ v w, NfaEpsReach nfa.instrs chars idx u v ∧ IsConsuming nfa.instrs v ∧
            NfaCharStep nfa.instrs chars[idx] v w ∧ NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ∨
          (∃ k, idx + 1 ≤ k ∧ k ≤ chars.size ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
            NfaAcceptsFrom nfa.instrs chars nfa.start k) := by
        unfold LockstepAccepts
        constructor
        · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
          · rcases (nfaAcceptsFrom_step_iff hidx_lt_c).mp hacc with ⟨v, hr, hv⟩ | ⟨v, w, hr, hc, hch, hrest⟩
            · exact Or.inl ⟨u, (hstack_iff u).mpr (Or.inl hu), v, hr, hv⟩
            · exact Or.inr (Or.inl ⟨u, (hstack_iff u).mpr (Or.inl hu), v, w, hr, hc, hch, hrest⟩)
          · by_cases hkeq : k = idx
            · subst hkeq
              have hst_start : nfa.start ∈ stack.toList := (hstack_iff nfa.start).mpr (Or.inr ⟨hanc, rfl⟩)
              rcases (nfaAcceptsFrom_step_iff hidx_lt_c).mp hacc with ⟨v, hr, hv⟩ | ⟨v, w, hr, hc, hch, hrest⟩
              · exact Or.inl ⟨nfa.start, hst_start, v, hr, hv⟩
              · exact Or.inr (Or.inl ⟨nfa.start, hst_start, v, w, hr, hc, hch, hrest⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, hk2, hanc, hacc⟩)
        · rintro (⟨u, hu, v, hr, hv⟩ | ⟨u, hu, v, w, hr, hc, hch, hrest⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
          · rcases (hstack_iff u).mp hu with hus | ⟨hanc, rfl⟩
            · exact Or.inl ⟨u, hus, (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inl ⟨v, hr, hv⟩)⟩
            · exact Or.inr ⟨idx, Nat.le_refl _, Nat.le_of_lt hidx_lt_c, hanc,
                (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inl ⟨v, hr, hv⟩)⟩
          · rcases (hstack_iff u).mp hu with hus | ⟨hanc, rfl⟩
            · exact Or.inl ⟨u, hus, (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inr ⟨v, w, hr, hc, hch, hrest⟩)⟩
            · exact Or.inr ⟨idx, Nat.le_refl _, Nat.le_of_lt hidx_lt_c, hanc,
                (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inr ⟨v, w, hr, hc, hch, hrest⟩)⟩
          · exact Or.inr ⟨k, by omega, hk2, hanc, hacc⟩
      rw [hlock_split]
      cases accepted with
      | true =>
        simp only [↓reduceIte, true_iff]
        exact Or.inl (heps.1.mp rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases heps.2 rfl with ⟨hemp0, hcurr'_iff⟩
        have hno_acc : ¬∃ u ∈ stack.toList, ∃ v, NfaEpsReach nfa.instrs chars idx u v ∧ IsAccept nfa.instrs v :=
          fun h => by have := heps.1.mpr h; cases this
        rcases stepNfaChars_zero_spec nfa.instrs chars[idx] curr' emptyBuf hinv.targets_in_bounds hemp0 with
          ⟨hnext_lt, hnext_iff⟩
        have hmid_iff : (∃ u ∈ stack.toList, ∃ v w, NfaEpsReach nfa.instrs chars idx u v ∧
            IsConsuming nfa.instrs v ∧ NfaCharStep nfa.instrs chars[idx] v w ∧
            NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ↔
            ∃ w ∈ (stepNfaChars nfa.instrs chars[idx] curr' 0 emptyBuf).toList,
              NfaAcceptsFrom nfa.instrs chars w (idx + 1) := by
          constructor
          · rintro ⟨u, hu, v, w, hr, hc, hch, hrest⟩
            have hv_mem : v ∈ curr'.toList := (hcurr'_iff v).mpr ⟨hc, u, hu, hr⟩
            exact ⟨w, (hnext_iff w).mpr ⟨v, hv_mem, hch⟩, hrest⟩
          · rintro ⟨w, hw, hrest⟩
            rcases (hnext_iff w).mp hw with ⟨v, hv_mem, hch⟩
            rcases (hcurr'_iff v).mp hv_mem with ⟨hc, u, hu, hr⟩
            exact ⟨u, hu, v, w, hr, hc, hch, hrest⟩
        cases hce : (nfa.anchoredStart && curr'.isEmpty) with
        | true =>
          simp only [↓reduceIte, Bool.false_eq_true, false_iff]
          rcases Bool.and_eq_true _ _ |>.mp hce with ⟨hanc_t, hemp_t⟩
          have hcurr'_sz0 : curr'.size = 0 := by rw [Array.isEmpty_iff.mp hemp_t]; rfl
          have hcurr'_nil : ∀ v, v ∉ curr'.toList := by
            intro v hv
            have hlen : curr'.toList.length = 0 := by rw [Array.length_toList]; exact hcurr'_sz0
            cases htl : curr'.toList with
            | nil => rw [htl] at hv; cases hv
            | cons _ _ => rw [htl] at hlen; cases hlen
          rintro (h1 | h2 | ⟨k, hk1, _, hanc, _⟩)
          · exact hno_acc h1
          · rcases hmid_iff.mp h2 with ⟨w, hw, _⟩
            rcases (hnext_iff w).mp hw with ⟨v, hv, _⟩
            exact hcurr'_nil v hv
          · rcases hanc with ha | h0
            · rw [hanc_t] at ha; cases ha
            · omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hshrink0 : (curr'.shrink 0).size = 0 := by rw [Array.size_shrink]; simp
          rw [ih (idx + 1) (by omega) (by omega)
              (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false)
              (stepNfaChars nfa.instrs chars[idx] curr' 0 emptyBuf) (curr'.shrink 0)
              hnext_prev hnext_lt hshrink0]
          unfold LockstepAccepts
          rw [← hmid_iff]
          constructor
          · rintro (h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
          · rintro (h1 | h2 | h3)
            · exact absurd h1 hno_acc
            · exact Or.inl h2
            · exact Or.inr h3
    by_cases hfast : (nfa.anchoredStart && !(utf8ByteOffset s.toList idx == 0) && (seeds.size == 1)) = true
    · simp only [hfast, ↓reduceIte]
      rcases Bool.and_eq_true _ _ |>.mp hfast with ⟨hanc_ns, hsz1_b⟩
      rcases Bool.and_eq_true _ _ |>.mp hanc_ns with ⟨hanc_t, hns_t⟩
      have hidx_pos : idx ≠ 0 := by
        rw [hatStart] at hns_t
        intro h0; simp [h0] at hns_t
      have hsz1 : seeds.size = 1 := eq_of_beq hsz1_b
      have h0_lt : 0 < seeds.size := by omega
      have hseeds_list : seeds.toList = [seeds[0]'h0_lt] := by
        cases htl : seeds.toList with
        | nil =>
          have : seeds.toList.length = 1 := by rw [Array.length_toList]; exact hsz1
          rw [htl] at this; cases this
        | cons x rest =>
          have hlen : seeds.toList.length = 1 := by rw [Array.length_toList]; exact hsz1
          rw [htl] at hlen
          cases rest with
          | nil =>
            have h0 : seeds[0]'h0_lt = x := by
              rw [← Array.getElem_toList h0_lt]; simp [htl]
            rw [h0]
          | cons _ _ => simp at hlen
      have hid_eq : seeds[0]! = seeds[0]'h0_lt := getElem!_pos seeds 0 h0_lt
      have hid_lt : seeds[0]! < nfa.instrs.size := by
        rw [hid_eq]; exact hseeds _ (Array.getElem_mem_toList h0_lt)
      simp only [hid_lt, ↓reduceDIte]
      have hlock_single : LockstepAccepts nfa chars idx seeds.toList ↔
          NfaAcceptsFrom nfa.instrs chars (seeds[0]!) idx := by
        unfold LockstepAccepts
        rw [hseeds_list, ← hid_eq]
        constructor
        · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, _, hanc, _⟩)
          · simp at hu; subst hu; exact hacc
          · rcases hanc with ha | h0
            · rw [hanc_t] at ha; cases ha
            · omega
        · intro hacc; exact Or.inl ⟨seeds[0]!, by simp, hacc⟩
      have hset0_mem : ∀ (nxt : Nat), (seeds.set! 0 nxt).toList = [nxt] := by
        intro nxt
        have hsz' : (seeds.set! 0 nxt).size = 1 := by rw [Array.size_set!]; exact hsz1
        have h0' : 0 < (seeds.set! 0 nxt).size := by omega
        have hget0 : (seeds.set! 0 nxt)[0]'h0' = nxt := by
          simp [Array.set!, Array.setIfInBounds, h0_lt]
        cases htl : (seeds.set! 0 nxt).toList with
        | nil =>
          have : (seeds.set! 0 nxt).toList.length = 1 := by rw [Array.length_toList]; exact hsz'
          rw [htl] at this; cases this
        | cons x rest =>
          have hlen : (seeds.set! 0 nxt).toList.length = 1 := by rw [Array.length_toList]; exact hsz'
          rw [htl] at hlen
          cases rest with
          | nil =>
            have hx : (seeds.set! 0 nxt)[0]'h0' = x := by
              rw [← Array.getElem_toList (xs := seeds.set! 0 nxt) (i := 0) h0']
              simp only [htl]
              rfl
            rw [← hx, hget0]
          | cons _ _ => simp at hlen
      have hset0_next : ∀ (nxt : Nat) (hnxt : nxt < nfa.instrs.size),
          (runNfaSmall.go nfa s nfa.instrs nfa.hasWordBoundary nfa.anchoredStart
            (String.Pos.Raw.next s ⟨utf8ByteOffset s.toList idx⟩)
            (if nfa.hasWordBoundary then isAsciiWord (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) else false)
            (seeds.set! 0 nxt) curr = true) ↔
          NfaAcceptsFrom nfa.instrs chars nxt (idx + 1) := by
        intro nxt hnxt
        rw [hnext_pos, hget_ch]
        rw [ih (idx + 1) (by omega) (by omega)
            (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false)
            (seeds.set! 0 nxt) curr hnext_prev
            (fun u hu => by rw [hset0_mem] at hu; simp at hu; subst hu; exact hnxt)
            hcurr0]
        unfold LockstepAccepts
        rw [hset0_mem]
        constructor
        · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, _, hanc, _⟩)
          · simp at hu; subst hu; exact hacc
          · rcases hanc with ha | h0
            · rw [hanc_t] at ha; cases ha
            · omega
        · intro hacc; exact Or.inl ⟨nxt, by simp, hacc⟩
      have hhb := hinv.targets_in_bounds (seeds[0]!) hid_lt
      have hfallback :
          (let isWB := if nfa.hasWordBoundary then prevIsWord != (if nfa.hasWordBoundary then isAsciiWord (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) else false) else false
           let (accepted, curr', emptyBuf) := epsCloseSmall nfa.instrs false false isWB
             (seeds.size + nfa.instrs.size * 2 + 2) 0 0 seeds curr
           (if accepted then true
            else if curr'.isEmpty then false
            else runNfaSmall.go nfa s nfa.instrs nfa.hasWordBoundary nfa.anchoredStart
              (String.Pos.Raw.next s ⟨utf8ByteOffset s.toList idx⟩)
              (if nfa.hasWordBoundary then isAsciiWord (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) else false)
              (stepNfaChars nfa.instrs (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) curr' 0 emptyBuf)
              (curr'.shrink 0)) = true) ↔
          LockstepAccepts nfa chars idx seeds.toList := by
        have hatStart_f : (utf8ByteOffset s.toList idx == 0) = false := by
          rw [hatStart]; exact decide_eq_false hidx_pos
        rw [hget_ch, hnext_pos]
        have hg := hgeneral_branch seeds hseeds (fun u => by
          constructor
          · exact Or.inl
          · rintro (h | ⟨hanc, _⟩); exact h
            rcases hanc with ha | h0
            · rw [hanc_t] at ha; cases ha
            · exact absurd h0 hidx_pos)
        simpa [hatStart_f, hanc_t] using hg
      cases hg : nfa.instrs[seeds[0]!] with
      | char c nxt =>
        rw [hg] at hhb
        rw [hlock_single, nfaAcceptsFrom_step_iff hidx_lt_c]
        have hno_eps_acc : ¬∃ v, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsAccept nfa.instrs v := by
          rintro ⟨v, hr, hv⟩
          cases hr with
          | refl _ => rcases hv with ⟨_, ha⟩; rw [hg] at ha; cases ha
          | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
        have hstep_exact : (∃ v w, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsConsuming nfa.instrs v ∧
            NfaCharStep nfa.instrs chars[idx] v w ∧ NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ↔
            chars[idx] = c ∧ NfaAcceptsFrom nfa.instrs chars nxt (idx + 1) := by
          constructor
          · rintro ⟨v, w, hr, _, hch, hrest⟩
            cases hr with
            | refl _ =>
              rcases hch with ⟨_, hs⟩; rw [hg] at hs; rcases hs with ⟨h1, rfl⟩; exact ⟨h1, hrest⟩
            | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
          · rintro ⟨h1, hrest⟩
            exact ⟨seeds[0]!, nxt, .refl _, ⟨hid_lt, by rw [hg]; trivial⟩,
              ⟨hid_lt, by rw [hg]; exact ⟨h1, rfl⟩⟩, hrest⟩
        by_cases hch : chars[idx] = c
        · have hbe : (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩ == c) = true := by
            rw [hget_ch, hch]; exact beq_self_eq_true _
          simp only [hbe, ↓reduceIte]
          rw [hset0_next nxt hhb, hstep_exact]
          constructor
          · intro h; exact Or.inr ⟨hch, h⟩
          · rintro (h | ⟨_, h⟩); exact absurd h hno_eps_acc; exact h
        · have hbe : (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩ == c) = false := by
            rw [hget_ch]; exact beq_false_of_ne hch
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, false_iff]
          rintro (h | h)
          · exact hno_eps_acc h
          · exact hch (hstep_exact.mp h).1
      | charClass cc nxt =>
        rw [hg] at hhb
        rw [hlock_single, nfaAcceptsFrom_step_iff hidx_lt_c]
        have hno_eps_acc : ¬∃ v, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsAccept nfa.instrs v := by
          rintro ⟨v, hr, hv⟩
          cases hr with
          | refl _ => rcases hv with ⟨_, ha⟩; rw [hg] at ha; cases ha
          | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
        have hstep_exact : (∃ v w, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsConsuming nfa.instrs v ∧
            NfaCharStep nfa.instrs chars[idx] v w ∧ NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ↔
            matchCompiledCharClass cc chars[idx] = true ∧ NfaAcceptsFrom nfa.instrs chars nxt (idx + 1) := by
          constructor
          · rintro ⟨v, w, hr, _, hch, hrest⟩
            cases hr with
            | refl _ =>
              rcases hch with ⟨_, hs⟩; rw [hg] at hs; rcases hs with ⟨h1, rfl⟩; exact ⟨h1, hrest⟩
            | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
          · rintro ⟨h1, hrest⟩
            exact ⟨seeds[0]!, nxt, .refl _, ⟨hid_lt, by rw [hg]; trivial⟩,
              ⟨hid_lt, by rw [hg]; exact ⟨h1, rfl⟩⟩, hrest⟩
        cases hmc : matchCompiledCharClass cc chars[idx] with
        | true =>
          have hmc' : matchCompiledCharClass cc (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) = true := by
            rw [hget_ch]; exact hmc
          simp only [hmc', ↓reduceIte]
          rw [hset0_next nxt hhb, hstep_exact]
          constructor
          · intro h; exact Or.inr ⟨hmc, h⟩
          · rintro (h | ⟨_, h⟩); exact absurd h hno_eps_acc; exact h
        | false =>
          have hmc' : matchCompiledCharClass cc (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) = false := by
            rw [hget_ch]; exact hmc
          simp only [hmc', Bool.false_eq_true, ↓reduceIte, false_iff]
          rintro (h | h)
          · exact hno_eps_acc h
          · have h1 := (hstep_exact.mp h).1; rw [hmc] at h1; cases h1
      | any nxt =>
        rw [hg] at hhb
        rw [hlock_single, nfaAcceptsFrom_step_iff hidx_lt_c]
        have hno_eps_acc : ¬∃ v, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsAccept nfa.instrs v := by
          rintro ⟨v, hr, hv⟩
          cases hr with
          | refl _ => rcases hv with ⟨_, ha⟩; rw [hg] at ha; cases ha
          | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
        have hstep_exact : (∃ v w, NfaEpsReach nfa.instrs chars idx (seeds[0]!) v ∧ IsConsuming nfa.instrs v ∧
            NfaCharStep nfa.instrs chars[idx] v w ∧ NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ↔
            isLineTerminator chars[idx] = false ∧ NfaAcceptsFrom nfa.instrs chars nxt (idx + 1) := by
          constructor
          · rintro ⟨v, w, hr, _, hch, hrest⟩
            cases hr with
            | refl _ =>
              rcases hch with ⟨_, hs⟩; rw [hg] at hs; rcases hs with ⟨h1, rfl⟩; exact ⟨h1, hrest⟩
            | step he _ => rcases he with ⟨_, hs⟩; rw [hg] at hs; exact False.elim hs
          · rintro ⟨h1, hrest⟩
            exact ⟨seeds[0]!, nxt, .refl _, ⟨hid_lt, by rw [hg]; trivial⟩,
              ⟨hid_lt, by rw [hg]; exact ⟨h1, rfl⟩⟩, hrest⟩
        cases hnl : isLineTerminator chars[idx] with
        | false =>
          have hnl' : isLineTerminator (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) = false := by
            rw [hget_ch]; exact hnl
          simp only [hnl', Bool.not_false, ↓reduceIte]
          rw [hset0_next nxt hhb, hstep_exact]
          constructor
          · intro h; exact Or.inr ⟨hnl, h⟩
          · rintro (h | ⟨_, h⟩); exact absurd h hno_eps_acc; exact h
        | true =>
          have hnl' : isLineTerminator (String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩) = true := by
            rw [hget_ch]; exact hnl
          simp only [hnl', Bool.not_true, Bool.false_eq_true, ↓reduceIte, false_iff]
          rintro (h | h)
          · exact hno_eps_acc h
          · have h1 := (hstep_exact.mp h).1; rw [hnl] at h1; cases h1
      | accept | jump _ | split _ _ | assertStart _ | assertEnd _ | assertWordBoundary _ _ =>
        exact hfallback
    · have hfast_f : (nfa.anchoredStart && !(utf8ByteOffset s.toList idx == 0) && (seeds.size == 1)) = false :=
        Bool.eq_false_iff.mpr hfast
      simp only [hfast_f, Bool.false_eq_true, ↓reduceIte]
      let stack := if !nfa.anchoredStart || (utf8ByteOffset s.toList idx == 0)
        then seeds.push nfa.start else seeds
      have hstack_lt : ∀ u ∈ stack.toList, u < nfa.instrs.size := by
        intro u hu
        dsimp only [stack] at hu
        split at hu
        · rcases (mem_array_push_iff _ _ _).mp hu with h | rfl
          · exact hseeds u h
          · exact hinv.start_lt
        · exact hseeds u hu
      have hstack_iff : ∀ u, u ∈ stack.toList ↔
          u ∈ seeds.toList ∨ ((nfa.anchoredStart = false ∨ idx = 0) ∧ u = nfa.start) := by
        intro u
        dsimp only [stack]
        rw [hatStart]
        by_cases hcond : (!nfa.anchoredStart || decide (idx = 0)) = true
        · simp only [hcond, ↓reduceIte, mem_array_push_iff]
          have hor : nfa.anchoredStart = false ∨ idx = 0 := by
            rcases Bool.or_eq_true _ _ |>.mp hcond with ha | h0
            · left; cases h : nfa.anchoredStart <;> simp [h] at ha ⊢
            · right; exact of_decide_eq_true h0
          constructor
          · rintro (h | rfl); exact Or.inl h; exact Or.inr ⟨hor, rfl⟩
          · rintro (h | ⟨_, rfl⟩); exact Or.inl h; exact Or.inr rfl
        · have hf : (!nfa.anchoredStart || decide (idx = 0)) = false := Bool.eq_false_iff.mpr hcond
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (h | ⟨hanc, _⟩); exact h
            have hcond' : (!nfa.anchoredStart || decide (idx = 0)) = true := by
              rcases hanc with ha | h0
              · simp [ha]
              · simp [h0]
            rw [hcond'] at hf; cases hf
      rw [hget_ch, hnext_pos]
      exact hgeneral_branch stack hstack_lt hstack_iff

/-- Exactness of `runNfaLarge.go` at every UTF-8 byte position corresponding to character index `idx`. -/
private theorem runNfaLarge_go_iff (nfa : Nfa) (s : String) (hinv : CompiledNfaInv nfa) :
    ∀ (idx : Nat), idx ≤ s.toList.length → ∀ (prevIsWord : Bool) (gen : Nat)
      (seen seeds curr : Array Nat),
      (nfa.hasWordBoundary = true →
        prevIsWord = if idx == 0 then false else isWordAt s.toList.toArray (idx - 1)) →
      seen.size = nfa.instrs.size →
      (∀ k (hk : k < seen.size), seen[k] < gen) →
      (∀ u ∈ seeds.toList, u < nfa.instrs.size) →
      curr.size = 0 →
      (runNfaLarge.go nfa s nfa.instrs nfa.hasWordBoundary nfa.anchoredStart
        ⟨utf8ByteOffset s.toList idx⟩ prevIsWord gen seen seeds curr = true ↔
        LockstepAccepts nfa s.toList.toArray idx seeds.toList) := by
  let chars := s.toList.toArray
  have hchars_sz : chars.size = s.toList.length := List.size_toArray
  intro idx
  induction hrem : s.toList.length - idx generalizing idx with
  | zero =>
    intro hi prevIsWord gen seen seeds curr hprev hseen_sz hseen_lt hseeds hcurr0
    have hidx_eq : idx = s.toList.length := by omega
    subst hidx_eq
    rw [runNfaLarge.go]
    have hatEnd : String.Pos.Raw.atEnd s ⟨utf8ByteOffset s.toList s.toList.length⟩ = true := by
      rw [rawPos_atEnd_iff (Nat.le_refl _)]; simp
    simp only [hatEnd, ↓reduceDIte]
    have hatStart : (utf8ByteOffset s.toList s.toList.length == 0) = decide (s.toList.length = 0) := by
      by_cases h0 : s.toList.length = 0
      · have hbo : utf8ByteOffset s.toList s.toList.length = 0 :=
          (utf8ByteOffset_eq_zero_iff (Nat.le_refl _)).mpr h0
        rw [hbo]; simp [h0]
      · have hne : utf8ByteOffset s.toList s.toList.length ≠ 0 :=
          mt (utf8ByteOffset_eq_zero_iff (Nat.le_refl _)).mp h0
        simp [h0, beq_false_of_ne hne]
    let stack := if !nfa.anchoredStart || (utf8ByteOffset s.toList s.toList.length == 0)
      then seeds.push nfa.start else seeds
    have hstack_lt : ∀ u ∈ stack.toList, u < nfa.instrs.size := by
      intro u hu
      dsimp only [stack] at hu
      split at hu
      · rcases (mem_array_push_iff _ _ _).mp hu with h | rfl
        · exact hseeds u h
        · exact hinv.start_lt
      · exact hseeds u hu
    have hwb_ok : nfaHasWordBoundary nfa.instrs = true →
        (if nfa.hasWordBoundary then prevIsWord else false) = isWordBoundaryAt chars chars.size := by
      intro hwb
      rw [← hinv.hasWB_eq] at hwb
      simp only [hwb, ↓reduceIte]
      have hp := hprev hwb
      rw [← hchars_sz] at hp
      exact (isWordBoundaryAt_eq_prev_end chars prevIsWord hp).symm
    have heps := epsCloseLarge_spec nfa.instrs chars chars.size
      (utf8ByteOffset s.toList s.toList.length == 0) true
      (if nfa.hasWordBoundary then prevIsWord else false) gen seen stack curr
      hinv.targets_in_bounds (by rw [hatStart, hchars_sz]) (by simp) hwb_ok hseen_sz hseen_lt hstack_lt hcurr0
    have hres_eq : (epsCloseLarge nfa.instrs (utf8ByteOffset s.toList s.toList.length == 0) true
        (if nfa.hasWordBoundary then prevIsWord else false) gen (stack.size + nfa.instrs.size * 2 + 2)
        seen stack curr).1 = true ↔
        ∃ u ∈ stack.toList, NfaAcceptsFrom nfa.instrs chars u chars.size := by
      rw [heps.2.2.1]
      constructor
      · rintro ⟨u, hu, v, hr, hv⟩; exact ⟨u, hu, nfaAcceptsFrom_end_iff.mpr ⟨v, hr, hv⟩⟩
      · rintro ⟨u, hu, hacc⟩; rcases nfaAcceptsFrom_end_iff.mp hacc with ⟨v, hr, hv⟩
        exact ⟨u, hu, v, hr, hv⟩
    change (epsCloseLarge nfa.instrs (utf8ByteOffset s.toList s.toList.length == 0) true
        (if nfa.hasWordBoundary then prevIsWord else false) gen (stack.size + nfa.instrs.size * 2 + 2)
        seen stack curr).1 = true ↔ _
    rw [hres_eq]
    unfold LockstepAccepts
    rw [hchars_sz]
    dsimp only [stack]
    rw [hatStart]
    constructor
    · rintro ⟨u, hu, hacc⟩
      by_cases hcond : (!nfa.anchoredStart || decide (s.toList.length = 0)) = true
      · simp only [hcond, ↓reduceIte, mem_array_push_iff] at hu
        rcases hu with hu' | rfl
        · exact Or.inl ⟨u, hu', hacc⟩
        · refine Or.inr ⟨s.toList.length, Nat.le_refl _, Nat.le_refl _, ?_, hacc⟩
          rcases Bool.or_eq_true _ _ |>.mp hcond with ha | h0
          · left; cases h : nfa.anchoredStart <;> simp [h] at ha ⊢
          · right; exact of_decide_eq_true h0
      · have hf : (!nfa.anchoredStart || decide (s.toList.length = 0)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hu
        exact Or.inl ⟨u, hu, hacc⟩
    · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
      · refine ⟨u, ?_, hacc⟩
        cases (!nfa.anchoredStart || decide (s.toList.length = 0))
        · exact hu
        · exact (mem_array_push_iff _ _ _).mpr (Or.inl hu)
      · have hk_eq : k = s.toList.length := by omega
        rw [hk_eq] at hanc hacc
        have hcond : (!nfa.anchoredStart || decide (s.toList.length = 0)) = true := by
          rcases hanc with ha | h0
          · simp [ha]
          · simp [h0]
        exact ⟨nfa.start, by simp only [hcond, ↓reduceIte, mem_array_push_iff]; exact Or.inr trivial, hacc⟩
  | succ rem' ih =>
    intro hi prevIsWord gen seen seeds curr hprev hseen_sz hseen_lt hseeds hcurr0
    have hidx_lt : idx < s.toList.length := by omega
    have hidx_lt_c : idx < chars.size := by rw [hchars_sz]; exact hidx_lt
    rw [runNfaLarge.go]
    have hatEnd : String.Pos.Raw.atEnd s ⟨utf8ByteOffset s.toList idx⟩ = false := by
      rw [rawPos_atEnd_iff hi]; exact decide_eq_false (by omega)
    simp only [hatEnd, Bool.false_eq_true, ↓reduceDIte]
    have hget_ch : String.Pos.Raw.get s ⟨utf8ByteOffset s.toList idx⟩ = chars[idx] := by
      rw [rawPos_get_eq hidx_lt]; rfl
    have hnext_pos : String.Pos.Raw.next s ⟨utf8ByteOffset s.toList idx⟩ =
        ⟨utf8ByteOffset s.toList (idx + 1)⟩ := rawPos_next_eq hidx_lt
    have hatStart : (utf8ByteOffset s.toList idx == 0) = decide (idx = 0) := by
      by_cases h0 : idx = 0
      · have hbo : utf8ByteOffset s.toList idx = 0 := (utf8ByteOffset_eq_zero_iff hi).mpr h0
        rw [hbo]; simp [h0]
      · have hne : utf8ByteOffset s.toList idx ≠ 0 := mt (utf8ByteOffset_eq_zero_iff hi).mp h0
        simp [h0, beq_false_of_ne hne]
    let stack := if !nfa.anchoredStart || (utf8ByteOffset s.toList idx == 0)
      then seeds.push nfa.start else seeds
    have hstack_lt : ∀ u ∈ stack.toList, u < nfa.instrs.size := by
      intro u hu
      dsimp only [stack] at hu
      split at hu
      · rcases (mem_array_push_iff _ _ _).mp hu with h | rfl
        · exact hseeds u h
        · exact hinv.start_lt
      · exact hseeds u hu
    have hstack_iff : ∀ u, u ∈ stack.toList ↔
        u ∈ seeds.toList ∨ ((nfa.anchoredStart = false ∨ idx = 0) ∧ u = nfa.start) := by
      intro u
      dsimp only [stack]
      rw [hatStart]
      by_cases hcond : (!nfa.anchoredStart || decide (idx = 0)) = true
      · simp only [hcond, ↓reduceIte, mem_array_push_iff]
        have hor : nfa.anchoredStart = false ∨ idx = 0 := by
          rcases Bool.or_eq_true _ _ |>.mp hcond with ha | h0
          · left; cases h : nfa.anchoredStart <;> simp [h] at ha ⊢
          · right; exact of_decide_eq_true h0
        constructor
        · rintro (h | rfl); exact Or.inl h; exact Or.inr ⟨hor, rfl⟩
        · rintro (h | ⟨_, rfl⟩); exact Or.inl h; exact Or.inr rfl
      · have hf : (!nfa.anchoredStart || decide (idx = 0)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · exact Or.inl
        · rintro (h | ⟨hanc, _⟩); exact h
          have hcond' : (!nfa.anchoredStart || decide (idx = 0)) = true := by
            rcases hanc with ha | h0
            · simp [ha]
            · simp [h0]
          rw [hcond'] at hf; cases hf
    have hnext_prev : nfa.hasWordBoundary = true →
        (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) =
        if (idx + 1) == 0 then false else isWordAt chars (idx + 1 - 1) := by
      intro hwb
      simp only [hwb, ↓reduceIte, Nat.add_sub_cancel]
      unfold isWordAt
      simp [Array.getElem?_eq_getElem hidx_lt_c]
    let isWB := if nfa.hasWordBoundary then prevIsWord != (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) else false
    have hwb_ok : nfaHasWordBoundary nfa.instrs = true → isWB = isWordBoundaryAt chars idx := by
      intro hwb
      rw [← hinv.hasWB_eq] at hwb
      dsimp only [isWB]
      simp only [hwb, ↓reduceIte]
      exact (isWordBoundaryAt_eq_prev_mid chars idx hidx_lt_c prevIsWord (hprev hwb)).symm
    have heps := epsCloseLarge_spec nfa.instrs chars idx
      (utf8ByteOffset s.toList idx == 0) false isWB gen seen stack curr
      hinv.targets_in_bounds hatStart (by simp [Nat.ne_of_lt hidx_lt_c]) hwb_ok hseen_sz hseen_lt hstack_lt hcurr0
    rw [hget_ch, hnext_pos]
    rcases heps_eq : epsCloseLarge nfa.instrs (utf8ByteOffset s.toList idx == 0) false isWB gen
        (stack.size + nfa.instrs.size * 2 + 2) seen stack curr with ⟨accepted, seen', curr', emptyBuf⟩
    rw [heps_eq] at heps
    dsimp only at heps ⊢
    rcases heps with ⟨hseen'_sz, hseen'_le, hacc_iff, hnot_acc⟩
    have hlock_split : LockstepAccepts nfa chars idx seeds.toList ↔
        (∃ u ∈ stack.toList, ∃ v, NfaEpsReach nfa.instrs chars idx u v ∧ IsAccept nfa.instrs v) ∨
        (∃ u ∈ stack.toList, ∃ v w, NfaEpsReach nfa.instrs chars idx u v ∧ IsConsuming nfa.instrs v ∧
          NfaCharStep nfa.instrs chars[idx] v w ∧ NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ∨
        (∃ k, idx + 1 ≤ k ∧ k ≤ chars.size ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
          NfaAcceptsFrom nfa.instrs chars nfa.start k) := by
      unfold LockstepAccepts
      constructor
      · rintro (⟨u, hu, hacc⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
        · rcases (nfaAcceptsFrom_step_iff hidx_lt_c).mp hacc with ⟨v, hr, hv⟩ | ⟨v, w, hr, hc, hch, hrest⟩
          · exact Or.inl ⟨u, (hstack_iff u).mpr (Or.inl hu), v, hr, hv⟩
          · exact Or.inr (Or.inl ⟨u, (hstack_iff u).mpr (Or.inl hu), v, w, hr, hc, hch, hrest⟩)
        · by_cases hkeq : k = idx
          · subst hkeq
            have hst_start : nfa.start ∈ stack.toList := (hstack_iff nfa.start).mpr (Or.inr ⟨hanc, rfl⟩)
            rcases (nfaAcceptsFrom_step_iff hidx_lt_c).mp hacc with ⟨v, hr, hv⟩ | ⟨v, w, hr, hc, hch, hrest⟩
            · exact Or.inl ⟨nfa.start, hst_start, v, hr, hv⟩
            · exact Or.inr (Or.inl ⟨nfa.start, hst_start, v, w, hr, hc, hch, hrest⟩)
          · exact Or.inr (Or.inr ⟨k, by omega, hk2, hanc, hacc⟩)
      · rintro (⟨u, hu, v, hr, hv⟩ | ⟨u, hu, v, w, hr, hc, hch, hrest⟩ | ⟨k, hk1, hk2, hanc, hacc⟩)
        · rcases (hstack_iff u).mp hu with hus | ⟨hanc, rfl⟩
          · exact Or.inl ⟨u, hus, (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inl ⟨v, hr, hv⟩)⟩
          · exact Or.inr ⟨idx, Nat.le_refl _, Nat.le_of_lt hidx_lt_c, hanc,
              (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inl ⟨v, hr, hv⟩)⟩
        · rcases (hstack_iff u).mp hu with hus | ⟨hanc, rfl⟩
          · exact Or.inl ⟨u, hus, (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inr ⟨v, w, hr, hc, hch, hrest⟩)⟩
          · exact Or.inr ⟨idx, Nat.le_refl _, Nat.le_of_lt hidx_lt_c, hanc,
              (nfaAcceptsFrom_step_iff hidx_lt_c).mpr (Or.inr ⟨v, w, hr, hc, hch, hrest⟩)⟩
        · exact Or.inr ⟨k, by omega, hk2, hanc, hacc⟩
    rw [hlock_split]
    cases accepted with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact Or.inl (hacc_iff.mp rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hnot_acc rfl with ⟨hemp0, hcurr'_iff⟩
      have hno_acc : ¬∃ u ∈ stack.toList, ∃ v, NfaEpsReach nfa.instrs chars idx u v ∧ IsAccept nfa.instrs v :=
        fun h => by have := hacc_iff.mpr h; cases this
      rcases stepNfaChars_zero_spec nfa.instrs chars[idx] curr' emptyBuf hinv.targets_in_bounds hemp0 with
        ⟨hnext_lt, hnext_iff⟩
      have hmid_iff : (∃ u ∈ stack.toList, ∃ v w, NfaEpsReach nfa.instrs chars idx u v ∧
          IsConsuming nfa.instrs v ∧ NfaCharStep nfa.instrs chars[idx] v w ∧
          NfaAcceptsFrom nfa.instrs chars w (idx + 1)) ↔
          ∃ w ∈ (stepNfaChars nfa.instrs chars[idx] curr' 0 emptyBuf).toList,
            NfaAcceptsFrom nfa.instrs chars w (idx + 1) := by
        constructor
        · rintro ⟨u, hu, v, w, hr, hc, hch, hrest⟩
          have hv_mem : v ∈ curr'.toList := (hcurr'_iff v).mpr ⟨hc, u, hu, hr⟩
          exact ⟨w, (hnext_iff w).mpr ⟨v, hv_mem, hch⟩, hrest⟩
        · rintro ⟨w, hw, hrest⟩
          rcases (hnext_iff w).mp hw with ⟨v, hv_mem, hch⟩
          rcases (hcurr'_iff v).mp hv_mem with ⟨hc, u, hu, hr⟩
          exact ⟨u, hu, v, w, hr, hc, hch, hrest⟩
      cases hce : (nfa.anchoredStart && curr'.isEmpty) with
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true, false_iff]
        rcases Bool.and_eq_true _ _ |>.mp hce with ⟨hanc_t, hemp_t⟩
        have hcurr'_sz0 : curr'.size = 0 := by rw [Array.isEmpty_iff.mp hemp_t]; rfl
        have hcurr'_nil : ∀ v, v ∉ curr'.toList := by
          intro v hv
          have hlen : curr'.toList.length = 0 := by rw [Array.length_toList]; exact hcurr'_sz0
          cases htl : curr'.toList with
          | nil => rw [htl] at hv; cases hv
          | cons _ _ => rw [htl] at hlen; cases hlen
        rintro (h1 | h2 | ⟨k, hk1, _, hanc, _⟩)
        · exact hno_acc h1
        · rcases hmid_iff.mp h2 with ⟨w, hw, _⟩
          rcases (hnext_iff w).mp hw with ⟨v, hv, _⟩
          exact hcurr'_nil v hv
        · rcases hanc with ha | h0
          · rw [hanc_t] at ha; cases ha
          · omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hshrink0 : (curr'.shrink 0).size = 0 := by rw [Array.size_shrink]; simp
        rw [ih (idx + 1) (by omega) (by omega)
            (if nfa.hasWordBoundary then isAsciiWord chars[idx] else false) (gen + 1) seen'
            (stepNfaChars nfa.instrs chars[idx] curr' 0 emptyBuf) (curr'.shrink 0)
            hnext_prev hseen'_sz (fun k hk => Nat.lt_succ_of_le (hseen'_le k hk)) hnext_lt hshrink0]
        unfold LockstepAccepts
        rw [← hmid_iff]
        constructor
        · rintro (h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
        · rintro (h1 | h2 | h3)
          · exact absurd h1 hno_acc
          · exact Or.inl h2
          · exact Or.inr h3

/-- Exactness of `runNfaSmall` for any compiled NFA with `≤ 128` states. -/
theorem runNfaSmall_iff (nfa : Nfa) (s : String)
    (hinv : CompiledNfaInv nfa) (hsz128 : nfa.instrs.size ≤ 128) :
    runNfaSmall nfa s = true ↔
      ∃ k, k ≤ s.toList.length ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
        NfaAcceptsFrom nfa.instrs s.toList.toArray nfa.start k := by
  unfold runNfaSmall
  have hz : utf8ByteOffset s.toList 0 = 0 := by cases s.toList <;> rfl
  have hgo := runNfaSmall_go_iff nfa s hinv hsz128 0 (Nat.zero_le _) false
    (Array.mkEmpty 8) (Array.mkEmpty 8) (fun _ => rfl) (fun _ h => by cases h) rfl
  rw [hz] at hgo
  rw [hgo]
  unfold LockstepAccepts
  simp

/-- Exactness of `runNfaLarge` for any compiled NFA. -/
theorem runNfaLarge_iff (nfa : Nfa) (s : String) (hinv : CompiledNfaInv nfa) :
    runNfaLarge nfa s = true ↔
      ∃ k, k ≤ s.toList.length ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
        NfaAcceptsFrom nfa.instrs s.toList.toArray nfa.start k := by
  unfold runNfaLarge
  have hz : utf8ByteOffset s.toList 0 = 0 := by cases s.toList <;> rfl
  have hgo := runNfaLarge_go_iff nfa s hinv 0 (Nat.zero_le _) false 1
    (Array.replicate nfa.instrs.size 0) (Array.mkEmpty 8) (Array.mkEmpty 8)
    (fun _ => rfl) (Array.size_replicate) (fun k hk => by simp)
    (fun _ h => by cases h) rfl
  rw [hz] at hgo
  rw [hgo]
  unfold LockstepAccepts
  simp

/-- **Headline Theorem 1 — Thompson NFA Soundness & Completeness (`runNfa_iff_regexMatches`)**:
Whenever `compileNfa pat (mustStartAtZero pat) = some nfa`, the production lockstep engine
`runNfa nfa s` (dispatching across `runNfaSmall` with its 128-bit bitmask + single-state fast
path and `runNfaLarge` with its generation-stamped `seen` array) returns `true` **if and only if**
`pat` matches some substring `[i, j]` of `s` under the declarative ECMA-262 NFA semantics
`RegexMatches`. -/
theorem runNfa_iff_regexMatches {pat : Pattern} {nfa : Nfa}
    (hc : compileNfa pat (mustStartAtZero pat) = some nfa) (s : String) :
    runNfa nfa s = true ↔
      ∃ i j, i ≤ j ∧ j ≤ s.toList.length ∧ RegexMatches s.toList.toArray pat i j := by
  rcases compileNfa_spec hc with ⟨hinv, hpath_iff⟩
  have hanc_eq : nfa.anchoredStart = mustStartAtZero pat := by
    unfold compileNfa at hc
    cases hest : estimateNfaStates pat with
    | none => simp [hest] at hc
    | some _ =>
      simp only [hest] at hc
      rcases hrun : (compilePatToNfa pat 0).run #[.accept] with ⟨_, _⟩
      rw [hrun] at hc; simp only [Option.some.injEq] at hc; subst hc; rfl
  have hrun_iff : runNfa nfa s = true ↔
      ∃ k, k ≤ s.toList.length ∧ (nfa.anchoredStart = false ∨ k = 0) ∧
        NfaAcceptsFrom nfa.instrs s.toList.toArray nfa.start k := by
    unfold runNfa
    by_cases h128 : nfa.instrs.size ≤ 128
    · simp only [h128, ↓reduceIte]; exact runNfaSmall_iff nfa s hinv h128
    · simp only [h128, ↓reduceIte]; exact runNfaLarge_iff nfa s hinv
  rw [hrun_iff]
  constructor
  · rintro ⟨i, _, _, v, j, hp, hv⟩
    have hm : RegexMatches s.toList.toArray pat i j := (hpath_iff s.toList.toArray i j).mp ⟨v, hp, hv⟩
    have hb := regexMatches_bounds hm
    exact ⟨i, j, hb.1, by simpa using hb.2, hm⟩
  · rintro ⟨i, j, hij, hj, hm⟩
    have hanc_ok : nfa.anchoredStart = false ∨ i = 0 := by
      rw [hanc_eq]
      cases hm0 : mustStartAtZero pat with
      | false => exact Or.inl rfl
      | true => exact Or.inr (mustStartAtZero_sound hm0 hm)
    rcases (hpath_iff s.toList.toArray i j).mpr hm with ⟨v, hp, hv⟩
    exact ⟨i, Nat.le_trans hij hj, hanc_ok, v, j, hp, hv⟩

/-- **Headline Theorem 2 — Compiled Regex NFA Path Verification (`isMatch_nfa_iff_regexMatches`)**:
For any compiled regex `r` whose `compile` call succeeded and produced a Thompson NFA
(`r.nfa? = some nfa`), `isMatch r s = true` **if and only if** `r.pattern` matches some
substring of `s` under `RegexMatches`. -/
theorem isMatch_nfa_iff_regexMatches {source : String} {r : Compiled} {nfa : Nfa}
    (hcomp : compile source = .ok r) (hnfa : r.nfa? = some nfa) (s : String) :
    isMatch r s = true ↔
      ∃ i j, i ≤ j ∧ j ≤ s.toList.length ∧ RegexMatches s.toList.toArray r.pattern i j := by
  have hc : compileNfa r.pattern (mustStartAtZero r.pattern) = some nfa := by
    unfold compile at hcomp
    dsimp only [Bind.bind, Except.bind, StateT.run, Pure.pure, Except.pure] at hcomp
    cases hparse : parseAlt ((source.toList.toArray.size + 2) * 4 + 16)
        { chars := source.toList.toArray, pos := 0, nextGroup := 1 } with
    | error e => rw [hparse] at hcomp; cases hcomp
    | ok pair =>
      rcases pair with ⟨pat, finalSt⟩
      rw [hparse] at hcomp
      dsimp only at hcomp
      split at hcomp
      · cases hcomp
      · simp only [Except.ok.injEq] at hcomp
        subst hcomp
        exact hnfa
  unfold isMatch
  rw [hnfa]
  exact runNfa_iff_regexMatches hc s

/-- **Corollary — End-to-End `Regex.test` Verification on the NFA Fragment**:
Whenever `Regex.compile source = .ok r` compiles to a Thompson NFA, `Regex.test source s = true`
iff `r.pattern` matches some substring of `s` under `RegexMatches`. -/
theorem test_nfa_iff_regexMatches {source : String} {r : Compiled} {nfa : Nfa}
    (hcomp : compile source = .ok r) (hnfa : r.nfa? = some nfa) (s : String) :
    test source s = true ↔
      ∃ i j, i ≤ j ∧ j ≤ s.toList.length ∧ RegexMatches s.toList.toArray r.pattern i j := by
  rw [test_eq_isMatch hcomp s]
  exact isMatch_nfa_iff_regexMatches hcomp hnfa s

end Jsonschema.Regex
