module

public import Lean.Data.Json.Basic
public import Lean.Data.Json.FromToJson

@[expose] public section

namespace Jsonschema

/--
An exact arbitrary-precision decimal number representing `mantissa * 10^(-scale)`.

Using exact base-10 decimals matches the JSON number grammar (`[ - ] int [ frac ] [ exp ]`)
without IEEE-754 rounding or overflow, enabling exact `bignum`, `float-overflow`, `1 == 1.0`,
`type: "integer"`, and `multipleOf` semantics with clean algebraic proofs.
-/
@[ext] structure Decimal where
  mantissa : Int
  scale : Nat
  deriving Repr, DecidableEq, Hashable, Inhabited

namespace Decimal

/-- Power of ten in `Int`: `pow10 k = 10^k`. -/
@[inline] def pow10 (k : Nat) : Int := ((10 ^ k : Nat) : Int)

/-- Static table of `10^0 .. 10^18` avoiding heap/GMP allocation and code-size bloat in callers. -/
def pow10Table : Array Int :=
  #[1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000,
    10000000000, 100000000000, 1000000000000, 10000000000000, 100000000000000,
    1000000000000000, 10000000000000000, 100000000000000000, 1000000000000000000]

/-- Fast power of ten avoiding heap/GMP allocation for all 64-bit exponents (`k ≤ 18`). -/
@[inline] def pow10Fast (k : Nat) : Int :=
  if h : k < pow10Table.size then pow10Table[k]
  else ((10 ^ k : Nat) : Int)

theorem pow10Fast_eq (k : Nat) : pow10Fast k = pow10 k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
  | n + 19 =>
    unfold pow10Fast pow10
    have hge : ¬(n + 19 < pow10Table.size) := by
      change ¬(n + 19 < 19); omega
    simp [hge]

def pow10ModGo (base : Nat) (exp : Nat) (m : Nat) (acc : Nat) : Nat :=
  match exp with
  | 0 => acc
  | exp' + 1 =>
    let e := exp' + 1
    let acc' := if e % 2 == 1 then (acc * base) % m else acc
    pow10ModGo ((base * base) % m) (e / 2) m acc'
termination_by exp
decreasing_by omega

/-- Compute `(10 ^ k) % m` in `O(log k)` time and `O(log m)` space (never materializing `10 ^ k`). -/
def pow10Mod (k m : Nat) : Nat :=
  if m ≤ 1 then 0
  else pow10ModGo (10 % m) k m 1

private theorem pow10ModGo_eq (base exp m acc : Nat) (hm : 1 < m) (hacc : acc < m) :
    pow10ModGo base exp m acc = (acc * base ^ exp) % m := by
  induction exp using Nat.strongRecOn generalizing base acc with
  | ind e ih =>
    cases e with
    | zero => simp [pow10ModGo, Nat.mod_eq_of_lt hacc]
    | succ e' =>
      rw [pow10ModGo]
      dsimp only
      have hlt : (e' + 1) / 2 < e' + 1 := by omega
      have hdiv : e' + 1 = 2 * ((e' + 1) / 2) + (e' + 1) % 2 := (Nat.div_add_mod (e' + 1) 2).symm
      have hsq : (base * base) ^ ((e' + 1) / 2) = base ^ (2 * ((e' + 1) / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : (e' + 1) % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hltacc : (acc * base) % m < m := Nat.mod_lt _ (by omega)
        rw [ih ((e' + 1) / 2) hlt ((base * base) % m) ((acc * base) % m) hltacc]
        calc ((acc * base) % m * ((base * base) % m) ^ ((e' + 1) / 2)) % m
          _ = (acc * base * (base * base) ^ ((e' + 1) / 2)) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * (base ^ (2 * ((e' + 1) / 2)) * base)) % m := by
              rw [hsq]; ac_rfl
          _ = (acc * base ^ (e' + 1)) % m := by
              conv => rhs; rw [hdiv, hodd, Nat.pow_add, Nat.pow_one]
      · have heven : (e' + 1) % 2 = 0 := by omega
        have hb : ((e' + 1) % 2 == 1) = false := by simp [heven]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((e' + 1) / 2) hlt ((base * base) % m) acc hacc]
        calc (acc * ((base * base) % m) ^ ((e' + 1) / 2)) % m
          _ = (acc * (base * base) ^ ((e' + 1) / 2)) % m := by
              rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * base ^ (e' + 1)) % m := by
              rw [hsq]
              conv => rhs; rw [hdiv, heven, Nat.add_zero]

theorem pow10Mod_eq (k m : Nat) (hm : 0 < m) : pow10Mod k m = (10 ^ k) % m := by
  unfold pow10Mod
  by_cases hm1 : m ≤ 1
  · have h1 : m = 1 := by omega
    subst h1; simp [Nat.mod_one]
  · simp only [hm1, ↓reduceIte]
    rw [pow10ModGo_eq (10 % m) k m 1 (by omega) (by omega), Nat.one_mul, ← Nat.pow_mod]

theorem pow10_pos (k : Nat) : (0 : Int) < pow10 k := by
  unfold pow10
  have h : 0 < 10 ^ k := Nat.pow_pos (by decide)
  omega

theorem pow10_ne_zero (k : Nat) : pow10 k ≠ 0 := by
  have h := pow10_pos k
  omega

theorem pow10_zero : pow10 0 = 1 := rfl

theorem pow10_add (a b : Nat) : pow10 (a + b) = pow10 a * pow10 b := by
  unfold pow10
  rw [Nat.pow_add]
  exact Int.natCast_mul _ _

/-- Construct a `Decimal` from an integer. -/
@[inline] def ofInt (n : Int) : Decimal := ⟨n, 0⟩

/-- Construct a `Decimal` from a natural number. -/
@[inline] def ofNat (n : Nat) : Decimal := ⟨n, 0⟩

/-- Construct a `Decimal` from a `Lean.JsonNumber`. -/
@[inline] def ofJsonNumber (n : Lean.JsonNumber) : Decimal := ⟨n.mantissa, n.exponent⟩

/-- Convert a `Decimal` to a `Lean.JsonNumber`. -/
@[inline] def toJsonNumber (d : Decimal) : Lean.JsonNumber := ⟨d.mantissa, d.scale⟩

instance : Coe Int Decimal := ⟨ofInt⟩
instance : Coe Nat Decimal := ⟨ofNat⟩
instance {n : Nat} : OfNat Decimal n := ⟨ofNat n⟩
instance : ToString Decimal := ⟨fun d => toString d.toJsonNumber⟩
instance : Lean.ToJson Decimal := ⟨fun d => .num d.toJsonNumber⟩
instance : Lean.FromJson Decimal where
  fromJson?
    | .num n => .ok (ofJsonNumber n)
    | j => .error s!"expected JSON number, got {j.compress}"

/-- Strip trailing decimal zeros while preserving mathematical value. -/
def normalizeAux (m : Int) : Nat → Decimal
  | 0 => ⟨m, 0⟩
  | s + 1 =>
    if m % 10 == 0 then
      normalizeAux (m / 10) s
    else
      ⟨m, s + 1⟩

def normalize (d : Decimal) : Decimal :=
  if d.mantissa == 0 then
    if d.scale == 0 then d else ⟨0, 0⟩
  else if d.scale == 0 || d.mantissa % 10 != 0 then d
  else normalizeAux (d.mantissa / 10) (d.scale - 1)

/-- Mathematical equality of decimals (`a.mantissa / 10^a.scale = b.mantissa / 10^b.scale`). -/
def eqv (a b : Decimal) : Prop :=
  a.mantissa * pow10 b.scale = b.mantissa * pow10 a.scale

/-- Mathematical `≤` on decimals. -/
def le (a b : Decimal) : Prop :=
  a.mantissa * pow10 b.scale ≤ b.mantissa * pow10 a.scale

/-- Mathematical `<` on decimals. -/
def lt (a b : Decimal) : Prop :=
  a.mantissa * pow10 b.scale < b.mantissa * pow10 a.scale

/-- A decimal represents a mathematical integer iff `10^scale ∣ mantissa`. -/
def isInteger (a : Decimal) : Prop :=
  pow10 a.scale ∣ a.mantissa

/--
`x` is an exact mathematical multiple of a positive decimal `d` iff `(x / d) ∈ ℤ`,
i.e. `(d.mantissa * 10^x.scale) ∣ (x.mantissa * 10^d.scale)`.
-/
def isMultipleOf (x d : Decimal) : Prop :=
  (d.mantissa * pow10 x.scale) ∣ (x.mantissa * pow10 d.scale)

instance : LE Decimal := ⟨le⟩
instance : LT Decimal := ⟨lt⟩

/-! ### Optimized Executable Predicates (Proved Equivalent to Spec) -/

/-- Unboxed borrowed-field mathematical equality: checks `as == bs` first (O(1) single compare on
the 99% same-scale case), then O(1) zero, sign, mod-10, and magnitude short-circuits. -/
def beqFastFields (am : @& Int) (asc : @& Nat) (bm : @& Int) (bsc : @& Nat) : Bool :=
  if asc == bsc then am == bm
  else if am == 0 then bm == 0
  else if bm == 0 then false
  else if decide (am < 0) != decide (bm < 0) then false
  else if asc < bsc then
    let k := bsc - asc
    if bm % 10 != 0 || decide (bm.natAbs.log2 < 3 * k) then false
    else am * pow10Fast k == bm
  else
    let k := asc - bsc
    if am % 10 != 0 || decide (am.natAbs.log2 < 3 * k) then false
    else am == bm * pow10Fast k

/-- Fast mathematical equality with O(1) same-scale, zero, sign, divisibility, and magnitude
short-circuits (preventing `1e-1000000` scientific-notation `pow10` OOM/DoS). -/
@[inline] def beqFast (a b : @& Decimal) : Bool :=
  beqFastFields a.mantissa a.scale b.mantissa b.scale

/-- Unboxed borrowed-field `≤`: checks `as == bs` first, then O(1) zero, sign, and magnitude
short-circuits (no `pow10` allocation on huge scale gaps). -/
def bleFastFields (am : @& Int) (asc : @& Nat) (bm : @& Int) (bsc : @& Nat) : Bool :=
  if asc == bsc then decide (am ≤ bm)
  else if am == 0 then decide (0 ≤ bm)
  else if bm == 0 then decide (am ≤ 0)
  else if decide (am < 0) && decide (0 < bm) then true
  else if decide (0 < am) && decide (bm < 0) then false
  else if asc < bsc then
    let k := bsc - asc
    if decide (bm.natAbs.log2 < 3 * k) then
      decide (am < 0)
    else
      decide (am * pow10Fast k ≤ bm)
  else
    let k := asc - bsc
    if decide (am.natAbs.log2 < 3 * k) then
      decide (0 < bm)
    else
      decide (am ≤ bm * pow10Fast k)

/-- Fast `≤` with O(1) same-scale, zero, sign, and magnitude short-circuits. -/
@[inline] def bleFast (a b : @& Decimal) : Bool :=
  bleFastFields a.mantissa a.scale b.mantissa b.scale

/-- Unboxed borrowed-field `<`: checks `as == bs` first, then O(1) zero, sign, and magnitude
short-circuits (no `pow10` allocation on huge scale gaps). -/
def bltFastFields (am : @& Int) (asc : @& Nat) (bm : @& Int) (bsc : @& Nat) : Bool :=
  if asc == bsc then decide (am < bm)
  else if am == 0 then decide (0 < bm)
  else if bm == 0 then decide (am < 0)
  else if decide (am < 0) && decide (0 < bm) then true
  else if decide (0 < am) && decide (bm < 0) then false
  else if asc < bsc then
    let k := bsc - asc
    if decide (bm.natAbs.log2 < 3 * k) then
      decide (am < 0)
    else
      decide (am * pow10Fast k < bm)
  else
    let k := asc - bsc
    if decide (am.natAbs.log2 < 3 * k) then
      decide (0 < bm)
    else
      decide (am < bm * pow10Fast k)

/-- Fast `<` with O(1) same-scale, zero, sign, and magnitude short-circuits. -/
@[inline] def bltFast (a b : @& Decimal) : Bool :=
  bltFastFields a.mantissa a.scale b.mantissa b.scale

/-- Unboxed borrowed-field integer check with O(1) scale-0, zero, mod-10, and magnitude guards. -/
def isIntegerFields (am : @& Int) (asc : @& Nat) : Bool :=
  if asc == 0 || am == 0 then true
  else if am % 10 != 0 || decide (am.natAbs.log2 < 3 * asc) then false
  else am % pow10Fast asc == 0

/-- Fast check whether a decimal is a mathematical integer, with O(1) mod-10 and magnitude guards. -/
@[inline] def isIntegerB (a : @& Decimal) : Bool :=
  isIntegerFields a.mantissa a.scale

/-- Unboxed borrowed-field exact `multipleOf` check (for `dm > 0`):
- `xs == ds`: direct `xm % dm == 0`
- `xs < ds`: `O(log (ds - xs))` modular exponentiation via `pow10Mod` (zero `10^k` allocation DoS!)
- `xs > ds`: O(1) mod-10 and log2 magnitude short-circuits before computing `dm * pow10Fast k`. -/
def isMultipleOfFields (xm : @& Int) (xsc : @& Nat) (dm : @& Int) (dsc : @& Nat) : Bool :=
  if dm ≤ 0 then false
  else if xm == 0 then true
  else if xsc == dsc then
    xm % dm == 0
  else if xsc < dsc then
    if dm == 1 then true
    else
      let dNat := dm.natAbs
      ((xm.natAbs % dNat) * pow10Mod (dsc - xsc) dNat) % dNat == 0
  else
    let k := xsc - dsc
    if xm % 10 != 0 || decide (xm.natAbs.log2 < 3 * k) then false
    else xm % (dm * pow10Fast k) == 0

/-- Fast exact `multipleOf` check (for `d.mantissa > 0`), DoS-safe for all exponents. -/
@[inline] def isMultipleOfB (x d : @& Decimal) : Bool :=
  isMultipleOfFields x.mantissa x.scale d.mantissa d.scale

/-! ### Algebraic, Order, and Divisibility Proofs -/

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  Int.eq_of_mul_eq_mul_right hc h

private theorem int_mul_le_mul_right_iff {a b c : Int} (hc : 0 < c) :
    a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hba : b < a := Int.not_le.mp hab
      have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hba hc
      omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (by omega)

private theorem int_mul_lt_mul_right_iff {a b c : Int} (hc : 0 < c) :
    a * c < b * c ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · have hba : b ≤ a := Int.not_lt.mp hab
      have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hba (by omega)
      omega
  · intro h
    exact Int.mul_lt_mul_of_pos_right h hc

private theorem int_mul_dvd_mul_right_iff {a b c : Int} (hc : c ≠ 0) :
    (a * c) ∣ (b * c) ↔ a ∣ b := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Int.eq_of_mul_eq_mul_right hc
    calc b * c = a * c * k := hk
      _ = a * k * c := by rw [Int.mul_assoc, Int.mul_comm c k, ← Int.mul_assoc]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc b * c = a * k * c := by rw [hk]
      _ = a * c * k := by rw [Int.mul_assoc, Int.mul_comm k c, ← Int.mul_assoc]

theorem eqv_refl (a : Decimal) : a.eqv a := rfl

theorem eqv_symm {a b : Decimal} (h : a.eqv b) : b.eqv a := h.symm

theorem eqv_trans {a b c : Decimal} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  unfold eqv at *
  apply int_mul_right_cancel (pow10_ne_zero b.scale)
  calc
    a.mantissa * pow10 c.scale * pow10 b.scale
      = (a.mantissa * pow10 b.scale) * pow10 c.scale := by
        rw [Int.mul_assoc, Int.mul_comm (pow10 c.scale) (pow10 b.scale), ← Int.mul_assoc]
    _ = (b.mantissa * pow10 a.scale) * pow10 c.scale := by rw [hab]
    _ = (b.mantissa * pow10 c.scale) * pow10 a.scale := by
        rw [Int.mul_assoc, Int.mul_comm (pow10 a.scale) (pow10 c.scale), ← Int.mul_assoc]
    _ = (c.mantissa * pow10 b.scale) * pow10 a.scale := by rw [hbc]
    _ = c.mantissa * pow10 a.scale * pow10 b.scale := by
        rw [Int.mul_assoc, Int.mul_comm (pow10 b.scale) (pow10 a.scale), ← Int.mul_assoc]

theorem le_refl (a : Decimal) : a.le a := Int.le_refl _

theorem le_trans {a b c : Decimal} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at *
  rw [← int_mul_le_mul_right_iff (pow10_pos b.scale)]
  have h1 : (a.mantissa * pow10 b.scale) * pow10 c.scale ≤
      (b.mantissa * pow10 a.scale) * pow10 c.scale :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (pow10_pos c.scale))
  have h2 : (b.mantissa * pow10 c.scale) * pow10 a.scale ≤
      (c.mantissa * pow10 b.scale) * pow10 a.scale :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (pow10_pos a.scale))
  have eq1 : a.mantissa * pow10 c.scale * pow10 b.scale =
      a.mantissa * pow10 b.scale * pow10 c.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 c.scale) (pow10 b.scale), ← Int.mul_assoc]
  have eq2 : b.mantissa * pow10 a.scale * pow10 c.scale =
      b.mantissa * pow10 c.scale * pow10 a.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 a.scale) (pow10 c.scale), ← Int.mul_assoc]
  have eq3 : c.mantissa * pow10 b.scale * pow10 a.scale =
      c.mantissa * pow10 a.scale * pow10 b.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 b.scale) (pow10 a.scale), ← Int.mul_assoc]
  omega

theorem le_total (a b : Decimal) : a.le b ∨ b.le a := by
  unfold le; omega

theorem le_antisymm_eqv {a b : Decimal} (hab : a.le b) (hba : b.le a) : a.eqv b := by
  unfold le eqv at *; omega

theorem lt_iff_le_not_le {a b : Decimal} : a.lt b ↔ a.le b ∧ ¬b.le a := by
  unfold lt le; omega

theorem lt_irrefl (a : Decimal) : ¬a.lt a := by
  unfold lt; omega

theorem lt_trans {a b c : Decimal} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  unfold lt at *
  rw [← int_mul_lt_mul_right_iff (pow10_pos b.scale)]
  have h1 : (a.mantissa * pow10 b.scale) * pow10 c.scale <
      (b.mantissa * pow10 a.scale) * pow10 c.scale :=
    Int.mul_lt_mul_of_pos_right hab (pow10_pos c.scale)
  have h2 : (b.mantissa * pow10 c.scale) * pow10 a.scale <
      (c.mantissa * pow10 b.scale) * pow10 a.scale :=
    Int.mul_lt_mul_of_pos_right hbc (pow10_pos a.scale)
  have eq1 : a.mantissa * pow10 c.scale * pow10 b.scale =
      a.mantissa * pow10 b.scale * pow10 c.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 c.scale) (pow10 b.scale), ← Int.mul_assoc]
  have eq2 : b.mantissa * pow10 a.scale * pow10 c.scale =
      b.mantissa * pow10 c.scale * pow10 a.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 a.scale) (pow10 c.scale), ← Int.mul_assoc]
  have eq3 : c.mantissa * pow10 b.scale * pow10 a.scale =
      c.mantissa * pow10 a.scale * pow10 b.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 b.scale) (pow10 a.scale), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {a b c : Decimal} (hab : a.lt b) (hbc : b.le c) : a.lt c := by
  unfold lt le at *
  rw [← int_mul_lt_mul_right_iff (pow10_pos b.scale)]
  have h1 : (a.mantissa * pow10 b.scale) * pow10 c.scale <
      (b.mantissa * pow10 a.scale) * pow10 c.scale :=
    Int.mul_lt_mul_of_pos_right hab (pow10_pos c.scale)
  have h2 : (b.mantissa * pow10 c.scale) * pow10 a.scale ≤
      (c.mantissa * pow10 b.scale) * pow10 a.scale :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (pow10_pos a.scale))
  have eq1 : a.mantissa * pow10 c.scale * pow10 b.scale =
      a.mantissa * pow10 b.scale * pow10 c.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 c.scale) (pow10 b.scale), ← Int.mul_assoc]
  have eq2 : b.mantissa * pow10 a.scale * pow10 c.scale =
      b.mantissa * pow10 c.scale * pow10 a.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 a.scale) (pow10 c.scale), ← Int.mul_assoc]
  have eq3 : c.mantissa * pow10 b.scale * pow10 a.scale =
      c.mantissa * pow10 a.scale * pow10 b.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 b.scale) (pow10 a.scale), ← Int.mul_assoc]
  omega

theorem lt_of_le_of_lt {a b c : Decimal} (hab : a.le b) (hbc : b.lt c) : a.lt c := by
  unfold lt le at *
  rw [← int_mul_lt_mul_right_iff (pow10_pos b.scale)]
  have h1 : (a.mantissa * pow10 b.scale) * pow10 c.scale ≤
      (b.mantissa * pow10 a.scale) * pow10 c.scale :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (pow10_pos c.scale))
  have h2 : (b.mantissa * pow10 c.scale) * pow10 a.scale <
      (c.mantissa * pow10 b.scale) * pow10 a.scale :=
    Int.mul_lt_mul_of_pos_right hbc (pow10_pos a.scale)
  have eq1 : a.mantissa * pow10 c.scale * pow10 b.scale =
      a.mantissa * pow10 b.scale * pow10 c.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 c.scale) (pow10 b.scale), ← Int.mul_assoc]
  have eq2 : b.mantissa * pow10 a.scale * pow10 c.scale =
      b.mantissa * pow10 c.scale * pow10 a.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 a.scale) (pow10 c.scale), ← Int.mul_assoc]
  have eq3 : c.mantissa * pow10 b.scale * pow10 a.scale =
      c.mantissa * pow10 a.scale * pow10 b.scale := by
    rw [Int.mul_assoc, Int.mul_comm (pow10 b.scale) (pow10 a.scale), ← Int.mul_assoc]
  omega

theorem le_of_lt {a b : Decimal} (h : a.lt b) : a.le b := by
  unfold lt le at *; omega

theorem eqv_le_left {a b c : Decimal} (hab : a.eqv b) : a.le c ↔ b.le c := by
  have h1 : a.le b := by unfold eqv le at *; omega
  have h2 : b.le a := by unfold eqv le at *; omega
  exact ⟨fun hac => le_trans h2 hac, fun hbc => le_trans h1 hbc⟩

theorem eqv_le_right {a b c : Decimal} (hbc : b.eqv c) : a.le b ↔ a.le c := by
  have h1 : b.le c := by unfold eqv le at *; omega
  have h2 : c.le b := by unfold eqv le at *; omega
  exact ⟨fun hab => le_trans hab h1, fun hac => le_trans hac h2⟩

theorem eqv_lt_left {a b c : Decimal} (hab : a.eqv b) : a.lt c ↔ b.lt c := by
  have h1 : a.le b := by unfold eqv le at *; omega
  have h2 : b.le a := by unfold eqv le at *; omega
  exact ⟨fun hac => lt_of_le_of_lt h2 hac, fun hbc => lt_of_le_of_lt h1 hbc⟩

theorem eqv_lt_right {a b c : Decimal} (hbc : b.eqv c) : a.lt b ↔ a.lt c := by
  have h1 : b.le c := by unfold eqv le at *; omega
  have h2 : c.le b := by unfold eqv le at *; omega
  exact ⟨fun hab => lt_of_lt_of_le hab h1, fun hac => lt_of_lt_of_le hac h2⟩

theorem eqv_isInteger {a b : Decimal} (hab : a.eqv b) : a.isInteger ↔ b.isInteger := by
  unfold isInteger eqv at *
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero a.scale)
    calc b.mantissa * pow10 a.scale = a.mantissa * pow10 b.scale := hab.symm
      _ = (pow10 a.scale * k) * pow10 b.scale := by rw [hk]
      _ = (pow10 b.scale * k) * pow10 a.scale := by
          rw [Int.mul_assoc, Int.mul_comm k (pow10 b.scale), ← Int.mul_assoc,
              Int.mul_comm (pow10 a.scale) (pow10 b.scale), Int.mul_assoc,
              Int.mul_comm (pow10 a.scale) k, ← Int.mul_assoc]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero b.scale)
    calc a.mantissa * pow10 b.scale = b.mantissa * pow10 a.scale := hab
      _ = (pow10 b.scale * k) * pow10 a.scale := by rw [hk]
      _ = (pow10 a.scale * k) * pow10 b.scale := by
          rw [Int.mul_assoc, Int.mul_comm k (pow10 a.scale), ← Int.mul_assoc,
              Int.mul_comm (pow10 b.scale) (pow10 a.scale), Int.mul_assoc,
              Int.mul_comm (pow10 b.scale) k, ← Int.mul_assoc]

theorem isMultipleOf_refl (d : Decimal) : d.isMultipleOf d := Int.dvd_refl _

theorem isMultipleOf_trans {x d1 d2 : Decimal}
    (h1 : x.isMultipleOf d1) (h2 : d1.isMultipleOf d2) : x.isMultipleOf d2 := by
  unfold isMultipleOf at *
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 * k1, ?_⟩
  apply int_mul_right_cancel (pow10_ne_zero d1.scale)
  calc
    x.mantissa * pow10 d2.scale * pow10 d1.scale
      = (x.mantissa * pow10 d1.scale) * pow10 d2.scale := by
        rw [Int.mul_assoc, Int.mul_comm (pow10 d2.scale) (pow10 d1.scale), ← Int.mul_assoc]
    _ = (d1.mantissa * pow10 x.scale * k1) * pow10 d2.scale := by rw [hk1]
    _ = (d1.mantissa * pow10 d2.scale) * (pow10 x.scale * k1) := by ac_rfl
    _ = (d2.mantissa * pow10 d1.scale * k2) * (pow10 x.scale * k1) := by rw [hk2]
    _ = d2.mantissa * pow10 x.scale * (k2 * k1) * pow10 d1.scale := by ac_rfl

theorem eqv_isMultipleOf_left {x y d : Decimal} (hxy : x.eqv y) :
    x.isMultipleOf d ↔ y.isMultipleOf d := by
  unfold isMultipleOf eqv at *
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero x.scale)
    calc
      y.mantissa * pow10 d.scale * pow10 x.scale
        = (y.mantissa * pow10 x.scale) * pow10 d.scale := by ac_rfl
      _ = (x.mantissa * pow10 y.scale) * pow10 d.scale := by rw [hxy]
      _ = (x.mantissa * pow10 d.scale) * pow10 y.scale := by ac_rfl
      _ = (d.mantissa * pow10 x.scale * k) * pow10 y.scale := by rw [hk]
      _ = d.mantissa * pow10 y.scale * k * pow10 x.scale := by ac_rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero y.scale)
    calc
      x.mantissa * pow10 d.scale * pow10 y.scale
        = (x.mantissa * pow10 y.scale) * pow10 d.scale := by ac_rfl
      _ = (y.mantissa * pow10 x.scale) * pow10 d.scale := by rw [hxy]
      _ = (y.mantissa * pow10 d.scale) * pow10 x.scale := by ac_rfl
      _ = (d.mantissa * pow10 y.scale * k) * pow10 x.scale := by rw [hk]
      _ = d.mantissa * pow10 x.scale * k * pow10 y.scale := by ac_rfl

/-! ### Correctness Proofs for Fast Executable Predicates -/

private theorem pow10_split_le {a b : Nat} (h : a ≤ b) :
    pow10 b = pow10 (b - a) * pow10 a := by
  have heq : b - a + a = b := Nat.sub_add_cancel h
  rw [← pow10_add, heq]

private theorem ten_dvd_pow10 {k : Nat} (hk : 0 < k) : (10 : Int) ∣ pow10 k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hp : pow10 (k' + 1) = pow10 1 * pow10 k' := by
      rw [Nat.add_comm]; exact pow10_add 1 k'
    rw [hp]
    exact ⟨pow10 k', rfl⟩

private theorem natAbs_lt_pow10_of_log2_lt {m : Int} {k : Nat}
    (hm : m ≠ 0) (hlog : m.natAbs.log2 < 3 * k) :
    (m.natAbs : Int) < pow10 k := by
  have hne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hlt2 : m.natAbs < 2 ^ (3 * k) := (Nat.log2_lt hne).mp hlog
  have hpow : 2 ^ (3 * k) ≤ 10 ^ k := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 10) k
  unfold pow10
  omega

private theorem mul_pow10_gt_of_log2_lt {m n : Int} {k : Nat}
    (hm : 0 < m) (hn : n ≠ 0) (hlog : n.natAbs.log2 < 3 * k) :
    n < m * pow10 k := by
  have hlt := natAbs_lt_pow10_of_log2_lt hn hlog
  have h1 : pow10 k ≤ m * pow10 k := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ m by omega) (Int.le_of_lt (pow10_pos k))
    simpa using this
  have h2 : n ≤ (n.natAbs : Int) := Int.le_natAbs
  omega

private theorem int_eq_zero_of_mul_right {a b : Int} (hb : b ≠ 0) (h : a * b = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact h1
  · exact absurd h2 hb

private theorem mul_pow10_lt_of_log2_lt {m n : Int} {k : Nat}
    (hm : m < 0) (hn : n ≠ 0) (hlog : n.natAbs.log2 < 3 * k) :
    m * pow10 k < n := by
  have hlt := natAbs_lt_pow10_of_log2_lt hn hlog
  have h1 : m * pow10 k ≤ -pow10 k := by
    have := Int.mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) (Int.le_of_lt (pow10_pos k))
    simpa using this
  have h2 : -(n.natAbs : Int) ≤ n := by cases n <;> omega
  omega

private theorem not_dvd_of_natAbs_lt {a b : Int} (ha : a ≠ 0) (hpos : 0 < b)
    (hlt : (a.natAbs : Int) < b) : ¬(b ∣ a) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro hz; rw [hz, Int.mul_zero] at hq; exact ha hq
  have hqabs : 1 ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq0)
  have habs : a.natAbs = b.natAbs * q.natAbs := by rw [hq, Int.natAbs_mul]
  have hbabs : b.natAbs ≤ a.natAbs := by
    rw [habs]
    calc b.natAbs = b.natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ b.natAbs * q.natAbs := Nat.mul_le_mul_left _ hqabs
  omega

theorem beqFast_iff_eqv (a b : Decimal) : a.beqFast b = true ↔ a.eqv b := by
  unfold beqFast beqFastFields eqv
  by_cases heq : a.scale = b.scale
  · simp only [heq, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => int_mul_right_cancel (pow10_ne_zero b.scale) h⟩
  · have hne : (a.scale == b.scale) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : a.mantissa = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte, beq_iff_eq, Int.zero_mul]
      constructor
      · intro hb0; rw [hb0, Int.zero_mul]
      · intro h; exact int_eq_zero_of_mul_right (pow10_ne_zero a.scale) h.symm
    · have ha0b : (a.mantissa == 0) = false := beq_false_of_ne ha0
      simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hb0 : b.mantissa = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte, Int.zero_mul, Bool.false_eq_true, false_iff]
        intro h; exact ha0 (int_eq_zero_of_mul_right (pow10_ne_zero b.scale) h)
      · have hb0b : (b.mantissa == 0) = false := beq_false_of_ne hb0
        simp only [hb0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hsign : decide (a.mantissa < 0) ≠ decide (b.mantissa < 0)
        · have hsb : (decide (a.mantissa < 0) != decide (b.mantissa < 0)) = true := by
            cases h1 : decide (a.mantissa < 0) <;> cases h2 : decide (b.mantissa < 0) <;> simp_all
          simp only [hsb, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro heqm
          have hpa := pow10_pos a.scale
          have hpb := pow10_pos b.scale
          by_cases han : a.mantissa < 0
          · have hbn : ¬(b.mantissa < 0) := by simp_all
            have h1 : a.mantissa * pow10 b.scale < 0 := Int.mul_neg_of_neg_of_pos han hpb
            have h2 : 0 ≤ b.mantissa * pow10 a.scale := Int.mul_nonneg (by omega) (Int.le_of_lt hpa)
            omega
          · have hbn : b.mantissa < 0 := by simp_all
            have h1 : 0 ≤ a.mantissa * pow10 b.scale := Int.mul_nonneg (by omega) (Int.le_of_lt hpb)
            have h2 : b.mantissa * pow10 a.scale < 0 := Int.mul_neg_of_neg_of_pos hbn hpa
            omega
        · have hsignEq : decide (a.mantissa < 0) = decide (b.mantissa < 0) := Classical.not_not.mp hsign
          simp only [hsignEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : a.scale < b.scale
          · simp only [hlt, ↓reduceIte]
            have hle : a.scale ≤ b.scale := Nat.le_of_lt hlt
            have hkpos : 0 < b.scale - a.scale := by omega
            have hcancel : a.mantissa * pow10 (b.scale - a.scale) = b.mantissa ↔
                a.mantissa * pow10 b.scale = b.mantissa * pow10 a.scale := by
              rw [pow10_split_le hle, ← Int.mul_assoc]
              exact ⟨fun h => by rw [h], fun h => int_mul_right_cancel (pow10_ne_zero a.scale) h⟩
            rw [← hcancel]
            by_cases hguard : (b.mantissa % 10 != 0 || decide (b.mantissa.natAbs.log2 < 3 * (b.scale - a.scale))) = true
            · simp only [hguard, ↓reduceIte, Bool.false_eq_true, false_iff]
              intro heqm
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hguard
              rcases hguard with hmod | hlog
              · have hdvd10 : (10 : Int) ∣ b.mantissa := by
                  rw [← heqm]
                  exact Int.dvd_trans (ten_dvd_pow10 hkpos) (Int.dvd_mul_left _ _)
                exact hmod (Int.dvd_iff_emod_eq_zero.mp hdvd10)
              · by_cases han : a.mantissa < 0
                · have := mul_pow10_lt_of_log2_lt han hb0 hlog; omega
                · have hap : 0 < a.mantissa := by omega
                  have := mul_pow10_gt_of_log2_lt hap hb0 hlog; omega
            · simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, beq_iff_eq]
          · simp only [hlt, ↓reduceIte]
            have hgt : b.scale < a.scale := by omega
            have hle : b.scale ≤ a.scale := Nat.le_of_lt hgt
            have hkpos : 0 < a.scale - b.scale := by omega
            have hcancel : a.mantissa = b.mantissa * pow10 (a.scale - b.scale) ↔
                a.mantissa * pow10 b.scale = b.mantissa * pow10 a.scale := by
              rw [pow10_split_le hle, ← Int.mul_assoc]
              exact ⟨fun h => by rw [h], fun h => int_mul_right_cancel (pow10_ne_zero b.scale) h⟩
            rw [← hcancel]
            by_cases hguard : (a.mantissa % 10 != 0 || decide (a.mantissa.natAbs.log2 < 3 * (a.scale - b.scale))) = true
            · simp only [hguard, ↓reduceIte, Bool.false_eq_true, false_iff]
              intro heqm
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hguard
              rcases hguard with hmod | hlog
              · have hdvd10 : (10 : Int) ∣ a.mantissa := by
                  rw [heqm]
                  exact Int.dvd_trans (ten_dvd_pow10 hkpos) (Int.dvd_mul_left _ _)
                exact hmod (Int.dvd_iff_emod_eq_zero.mp hdvd10)
              · by_cases hbn : b.mantissa < 0
                · have := mul_pow10_lt_of_log2_lt hbn ha0 hlog; omega
                · have hbp : 0 < b.mantissa := by omega
                  have := mul_pow10_gt_of_log2_lt hbp ha0 hlog; omega
            · simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, beq_iff_eq]

theorem bleFast_iff_le (a b : Decimal) : a.bleFast b = true ↔ a.le b := by
  unfold bleFast bleFastFields le
  by_cases heq : a.scale = b.scale
  · simp only [heq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact (int_mul_le_mul_right_iff (pow10_pos b.scale)).symm
  · have hne : (a.scale == b.scale) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : a.mantissa = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte, Int.zero_mul, decide_eq_true_eq]
      have hpa := pow10_pos a.scale
      constructor
      · intro hb; exact Int.mul_nonneg hb (Int.le_of_lt hpa)
      · intro h
        by_cases hb : 0 ≤ b.mantissa
        · exact hb
        · have : b.mantissa * pow10 a.scale < 0 := Int.mul_neg_of_neg_of_pos (by omega) hpa
          omega
    · have ha0b : (a.mantissa == 0) = false := beq_false_of_ne ha0
      simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hb0 : b.mantissa = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte, Int.zero_mul, decide_eq_true_eq]
        have hpb := pow10_pos b.scale
        constructor
        · intro ha; exact Int.mul_nonpos_of_nonpos_of_nonneg ha (Int.le_of_lt hpb)
        · intro h
          by_cases ha : a.mantissa ≤ 0
          · exact ha
          · have : 0 < a.mantissa * pow10 b.scale := Int.mul_pos (by omega) hpb
            omega
      · have hb0b : (b.mantissa == 0) = false := beq_false_of_ne hb0
        simp only [hb0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hnp : a.mantissa < 0 ∧ 0 < b.mantissa
        · have hcond : (decide (a.mantissa < 0) && decide (0 < b.mantissa)) = true := by
            simp [hnp.1, hnp.2]
          simp only [hcond, ↓reduceIte, true_iff]
          have h1 : a.mantissa * pow10 b.scale < 0 := Int.mul_neg_of_neg_of_pos hnp.1 (pow10_pos b.scale)
          have h2 : 0 < b.mantissa * pow10 a.scale := Int.mul_pos hnp.2 (pow10_pos a.scale)
          omega
        · have hnpb : (decide (a.mantissa < 0) && decide (0 < b.mantissa)) = false := by
            cases h1 : decide (a.mantissa < 0) <;> cases h2 : decide (0 < b.mantissa) <;> try rfl
            exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hnp
          simp only [hnpb, Bool.false_eq_true, ↓reduceIte]
          by_cases hpn : 0 < a.mantissa ∧ b.mantissa < 0
          · have hcond : (decide (0 < a.mantissa) && decide (b.mantissa < 0)) = true := by
              simp [hpn.1, hpn.2]
            simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff]
            have h1 : 0 < a.mantissa * pow10 b.scale := Int.mul_pos hpn.1 (pow10_pos b.scale)
            have h2 : b.mantissa * pow10 a.scale < 0 := Int.mul_neg_of_neg_of_pos hpn.2 (pow10_pos a.scale)
            omega
          · have hpnb : (decide (0 < a.mantissa) && decide (b.mantissa < 0)) = false := by
              cases h1 : decide (0 < a.mantissa) <;> cases h2 : decide (b.mantissa < 0) <;> try rfl
              exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hpn
            simp only [hpnb, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : a.scale < b.scale
            · simp only [hlt, ↓reduceIte]
              have hle : a.scale ≤ b.scale := Nat.le_of_lt hlt
              rw [pow10_split_le hle, ← Int.mul_assoc, int_mul_le_mul_right_iff (pow10_pos a.scale)]
              by_cases hlog : b.mantissa.natAbs.log2 < 3 * (b.scale - a.scale)
              · simp only [hlog, decide_true, ↓reduceIte, decide_eq_true_eq]
                by_cases han : a.mantissa < 0
                · have := mul_pow10_lt_of_log2_lt han hb0 hlog; omega
                · have hap : 0 < a.mantissa := by omega
                  have := mul_pow10_gt_of_log2_lt hap hb0 hlog; omega
              · simp only [hlog, decide_false, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, decide_eq_true_eq]
            · simp only [hlt, ↓reduceIte]
              have hle : b.scale ≤ a.scale := by omega
              rw [pow10_split_le hle, ← Int.mul_assoc, int_mul_le_mul_right_iff (pow10_pos b.scale)]
              by_cases hlog : a.mantissa.natAbs.log2 < 3 * (a.scale - b.scale)
              · simp only [hlog, decide_true, ↓reduceIte, decide_eq_true_eq]
                by_cases hbp : 0 < b.mantissa
                · have := mul_pow10_gt_of_log2_lt hbp ha0 hlog; omega
                · have hbn : b.mantissa < 0 := by omega
                  have := mul_pow10_lt_of_log2_lt hbn ha0 hlog; omega
              · simp only [hlog, decide_false, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, decide_eq_true_eq]

theorem bltFast_iff_lt (a b : Decimal) : a.bltFast b = true ↔ a.lt b := by
  unfold bltFast bltFastFields lt
  by_cases heq : a.scale = b.scale
  · simp only [heq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact (int_mul_lt_mul_right_iff (pow10_pos b.scale)).symm
  · have hne : (a.scale == b.scale) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : a.mantissa = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte, Int.zero_mul, decide_eq_true_eq]
      have hpa := pow10_pos a.scale
      constructor
      · intro hb; exact Int.mul_pos hb hpa
      · intro h
        by_cases hb : 0 < b.mantissa
        · exact hb
        · have : b.mantissa * pow10 a.scale ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hpa)
          omega
    · have ha0b : (a.mantissa == 0) = false := beq_false_of_ne ha0
      simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hb0 : b.mantissa = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte, Int.zero_mul, decide_eq_true_eq]
        have hpb := pow10_pos b.scale
        constructor
        · intro ha; exact Int.mul_neg_of_neg_of_pos ha hpb
        · intro h
          by_cases ha : a.mantissa < 0
          · exact ha
          · have : 0 ≤ a.mantissa * pow10 b.scale := Int.mul_nonneg (by omega) (Int.le_of_lt hpb)
            omega
      · have hb0b : (b.mantissa == 0) = false := beq_false_of_ne hb0
        simp only [hb0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hnp : a.mantissa < 0 ∧ 0 < b.mantissa
        · have hcond : (decide (a.mantissa < 0) && decide (0 < b.mantissa)) = true := by
            simp [hnp.1, hnp.2]
          simp only [hcond, ↓reduceIte, true_iff]
          have h1 : a.mantissa * pow10 b.scale < 0 := Int.mul_neg_of_neg_of_pos hnp.1 (pow10_pos b.scale)
          have h2 : 0 < b.mantissa * pow10 a.scale := Int.mul_pos hnp.2 (pow10_pos a.scale)
          omega
        · have hnpb : (decide (a.mantissa < 0) && decide (0 < b.mantissa)) = false := by
            cases h1 : decide (a.mantissa < 0) <;> cases h2 : decide (0 < b.mantissa) <;> try rfl
            exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hnp
          simp only [hnpb, Bool.false_eq_true, ↓reduceIte]
          by_cases hpn : 0 < a.mantissa ∧ b.mantissa < 0
          · have hcond : (decide (0 < a.mantissa) && decide (b.mantissa < 0)) = true := by
              simp [hpn.1, hpn.2]
            simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff]
            have h1 : 0 < a.mantissa * pow10 b.scale := Int.mul_pos hpn.1 (pow10_pos b.scale)
            have h2 : b.mantissa * pow10 a.scale < 0 := Int.mul_neg_of_neg_of_pos hpn.2 (pow10_pos a.scale)
            omega
          · have hpnb : (decide (0 < a.mantissa) && decide (b.mantissa < 0)) = false := by
              cases h1 : decide (0 < a.mantissa) <;> cases h2 : decide (b.mantissa < 0) <;> try rfl
              exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hpn
            simp only [hpnb, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : a.scale < b.scale
            · simp only [hlt, ↓reduceIte]
              have hle : a.scale ≤ b.scale := Nat.le_of_lt hlt
              rw [pow10_split_le hle, ← Int.mul_assoc, int_mul_lt_mul_right_iff (pow10_pos a.scale)]
              by_cases hlog : b.mantissa.natAbs.log2 < 3 * (b.scale - a.scale)
              · simp only [hlog, decide_true, ↓reduceIte, decide_eq_true_eq]
                by_cases han : a.mantissa < 0
                · have := mul_pow10_lt_of_log2_lt han hb0 hlog; omega
                · have hap : 0 < a.mantissa := by omega
                  have := mul_pow10_gt_of_log2_lt hap hb0 hlog; omega
              · simp only [hlog, decide_false, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, decide_eq_true_eq]
            · simp only [hlt, ↓reduceIte]
              have hle : b.scale ≤ a.scale := by omega
              rw [pow10_split_le hle, ← Int.mul_assoc, int_mul_lt_mul_right_iff (pow10_pos b.scale)]
              by_cases hlog : a.mantissa.natAbs.log2 < 3 * (a.scale - b.scale)
              · simp only [hlog, decide_true, ↓reduceIte, decide_eq_true_eq]
                by_cases hbp : 0 < b.mantissa
                · have := mul_pow10_gt_of_log2_lt hbp ha0 hlog; omega
                · have hbn : b.mantissa < 0 := by omega
                  have := mul_pow10_lt_of_log2_lt hbn ha0 hlog; omega
              · simp only [hlog, decide_false, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, decide_eq_true_eq]

theorem isIntegerB_iff (a : Decimal) : a.isIntegerB = true ↔ a.isInteger := by
  unfold isIntegerB isIntegerFields isInteger
  by_cases hs0 : a.scale = 0
  · simp [hs0, pow10_zero]
  · have hs0b : (a.scale == 0) = false := beq_false_of_ne hs0
    simp only [hs0b, Bool.false_or]
    by_cases hm0 : a.mantissa = 0
    · simp [hm0]
    · have hm0b : (a.mantissa == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hguard : (a.mantissa % 10 != 0 || decide (a.mantissa.natAbs.log2 < 3 * a.scale)) = true
      · simp only [hguard, ↓reduceIte, Bool.false_eq_true, false_iff]
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hguard
        rcases hguard with hmod | hlog
        · intro hdvd
          have h10 : (10 : Int) ∣ a.mantissa := Int.dvd_trans (ten_dvd_pow10 (by omega)) hdvd
          exact hmod (Int.dvd_iff_emod_eq_zero.mp h10)
        · exact not_dvd_of_natAbs_lt hm0 (pow10_pos a.scale) (natAbs_lt_pow10_of_log2_lt hm0 hlog)
      · simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, beq_iff_eq]
        exact Int.dvd_iff_emod_eq_zero.symm

theorem isMultipleOfB_iff (x d : Decimal) (hd : 0 < d.mantissa) :
    x.isMultipleOfB d = true ↔ x.isMultipleOf d := by
  unfold isMultipleOfB isMultipleOfFields isMultipleOf
  have hnotle : ¬(d.mantissa ≤ 0) := by omega
  simp only [hnotle, ↓reduceIte]
  by_cases hx0 : x.mantissa = 0
  · simp [hx0]
  · have hx0b : (x.mantissa == 0) = false := beq_false_of_ne hx0
    simp only [hx0b, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : x.scale = d.scale
    · simp only [heq, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      rw [← Int.dvd_iff_emod_eq_zero]
      exact (int_mul_dvd_mul_right_iff (pow10_ne_zero d.scale)).symm
    · have hne : (x.scale == d.scale) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x.scale < d.scale
      · simp only [hlt, ↓reduceIte]
        rw [pow10_split_le (Nat.le_of_lt hlt), ← Int.mul_assoc,
            int_mul_dvd_mul_right_iff (pow10_ne_zero x.scale)]
        by_cases hd1 : d.mantissa = 1
        · simp [hd1]
        · have hd1b : (d.mantissa == 1) = false := beq_false_of_ne hd1
          simp only [hd1b, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          have hdNatPos : 0 < d.mantissa.natAbs := by omega
          have hdEq : (d.mantissa.natAbs : Int) = d.mantissa := Int.natAbs_of_nonneg (by omega)
          rw [pow10Mod_eq (d.scale - x.scale) d.mantissa.natAbs hdNatPos,
              ← Nat.mul_mod, ← Nat.dvd_iff_mod_eq_zero]
          rw [← hdEq, Int.ofNat_dvd_left, Int.natAbs_mul, pow10]
          rfl
      · simp only [hlt, ↓reduceIte]
        have hgt : d.scale < x.scale := by omega
        have hkpos : 0 < x.scale - d.scale := by omega
        rw [pow10_split_le (Nat.le_of_lt hgt), ← Int.mul_assoc,
            int_mul_dvd_mul_right_iff (pow10_ne_zero d.scale)]
        by_cases hguard : (x.mantissa % 10 != 0 || decide (x.mantissa.natAbs.log2 < 3 * (x.scale - d.scale))) = true
        · simp only [hguard, ↓reduceIte, Bool.false_eq_true, false_iff]
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hguard
          rcases hguard with hmod | hlog
          · intro hdvd
            have h10 : (10 : Int) ∣ x.mantissa :=
              Int.dvd_trans (ten_dvd_pow10 hkpos) (Int.dvd_trans (Int.dvd_mul_left _ _) hdvd)
            exact hmod (Int.dvd_iff_emod_eq_zero.mp h10)
          · have hltp := natAbs_lt_pow10_of_log2_lt hx0 hlog
            have hdp : pow10 (x.scale - d.scale) ≤ d.mantissa * pow10 (x.scale - d.scale) := by
              have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ d.mantissa by omega)
                (Int.le_of_lt (pow10_pos (x.scale - d.scale)))
              simpa using this
            exact not_dvd_of_natAbs_lt hx0 (Int.mul_pos hd (pow10_pos _)) (by omega)
        · simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte, pow10Fast_eq, beq_iff_eq]
          exact Int.dvd_iff_emod_eq_zero.symm

theorem normalizeAux_eqv (m : Int) (s : Nat) : (normalizeAux m s).eqv ⟨m, s⟩ := by
  induction s generalizing m with
  | zero => exact eqv_refl _
  | succ s ih =>
    unfold normalizeAux
    split
    · rename_i hmod
      have hdvd : (10 : Int) ∣ m := Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp hmod)
      have hstep : (Decimal.mk (m / 10) s).eqv ⟨m, s + 1⟩ := by
        unfold eqv
        have hmul : m / 10 * 10 = m := Int.ediv_mul_cancel hdvd
        have hp : pow10 (s + 1) = pow10 1 * pow10 s := by
          rw [Nat.add_comm]; exact pow10_add 1 s
        rw [hp]
        have hp1 : pow10 1 = 10 := rfl
        rw [hp1, ← Int.mul_assoc, hmul]
      exact eqv_trans (ih (m / 10)) hstep
    · exact eqv_refl _

private theorem normalize_eq_spec (d : Decimal) :
    d.normalize = (if d.mantissa == 0 then ⟨0, 0⟩ else normalizeAux d.mantissa d.scale) := by
  cases d with
  | mk m s =>
    unfold normalize
    by_cases hm : m = 0
    · subst hm
      cases s <;> rfl
    · have hmb : (m == 0) = false := beq_false_of_ne hm
      simp only [hmb, Bool.false_eq_true, ↓reduceIte]
      cases s with
      | zero => rfl
      | succ s' =>
        simp only [normalizeAux]
        have hsb : (s' + 1 == 0) = false := by simp
        simp only [hsb, Bool.false_or, Nat.add_sub_cancel]
        cases hmod : (m % 10 == 0) with
        | true => simp only [bne, hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        | false => simp only [bne, hmod, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem normalize_eqv (d : Decimal) : d.normalize.eqv d := by
  rw [normalize_eq_spec]
  split
  · rename_i hz
    have hm : d.mantissa = 0 := beq_iff_eq.mp hz
    unfold eqv
    simp [hm]
  · exact normalizeAux_eqv d.mantissa d.scale

/-- Canonical normal-form invariant for `Decimal`: either `⟨0, 0⟩`, or non-zero mantissa with
either `scale = 0` or `¬(10 ∣ mantissa)`. -/
def IsNormalized (d : Decimal) : Prop :=
  (d.mantissa = 0 ∧ d.scale = 0) ∨ (d.mantissa ≠ 0 ∧ (d.scale = 0 ∨ ¬((10 : Int) ∣ d.mantissa)))

private theorem normalizeAux_isNormalized (m : Int) (s : Nat) (hm : m ≠ 0) :
    IsNormalized (normalizeAux m s) := by
  induction s generalizing m with
  | zero => exact Or.inr ⟨hm, Or.inl rfl⟩
  | succ s ih =>
    unfold normalizeAux
    split
    · rename_i hmod
      have hdvd : (10 : Int) ∣ m := Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp hmod)
      have hqne : m / 10 ≠ 0 := by
        intro hz
        have hmul := Int.ediv_mul_cancel hdvd
        rw [hz, Int.zero_mul] at hmul
        exact hm hmul.symm
      exact ih (m / 10) hqne
    · rename_i hmod
      refine Or.inr ⟨hm, Or.inr fun hdvd => ?_⟩
      exact hmod (beq_iff_eq.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd))

theorem normalize_isNormalized (d : Decimal) : IsNormalized d.normalize := by
  rw [normalize_eq_spec]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · rename_i hne
    exact normalizeAux_isNormalized d.mantissa d.scale (fun hm => hne (beq_iff_eq.mpr hm))

theorem eq_of_eqv_of_isNormalized {a b : Decimal}
    (ha : IsNormalized a) (hb : IsNormalized b) (he : a.eqv b) : a = b := by
  unfold eqv at he
  rcases ha with ⟨ham, has⟩ | ⟨ham, haDiv⟩
  · rcases hb with ⟨hbm, hbs⟩ | ⟨hbm, _⟩
    · cases a; cases b; simp_all
    · rw [ham, Int.zero_mul] at he
      exact absurd (int_eq_zero_of_mul_right (pow10_ne_zero a.scale) he.symm) hbm
  · rcases hb with ⟨hbm, _⟩ | ⟨hbm, hbDiv⟩
    · rw [hbm, Int.zero_mul] at he
      exact absurd (int_eq_zero_of_mul_right (pow10_ne_zero b.scale) he) ham
    · by_cases hlt : a.scale < b.scale
      · exfalso
        have hk : 0 < b.scale - a.scale := by omega
        rw [pow10_split_le (Nat.le_of_lt hlt), ← Int.mul_assoc] at he
        have heq := int_mul_right_cancel (pow10_ne_zero a.scale) he
        have h10 : (10 : Int) ∣ b.mantissa := by
          rw [← heq]; exact Int.dvd_trans (ten_dvd_pow10 hk) (Int.dvd_mul_left _ _)
        rcases hbDiv with hbs | hndvd
        · omega
        · exact hndvd h10
      · by_cases hgt : b.scale < a.scale
        · exfalso
          have hk : 0 < a.scale - b.scale := by omega
          rw [pow10_split_le (Nat.le_of_lt hgt), ← Int.mul_assoc] at he
          have heq := int_mul_right_cancel (pow10_ne_zero b.scale) he
          have h10 : (10 : Int) ∣ a.mantissa := by
            rw [heq]; exact Int.dvd_trans (ten_dvd_pow10 hk) (Int.dvd_mul_left _ _)
          rcases haDiv with has | hndvd
          · omega
          · exact hndvd h10
        · have hsc : a.scale = b.scale := by omega
          rw [hsc] at he
          have hm := int_mul_right_cancel (pow10_ne_zero b.scale) he
          cases a; cases b; simp_all

/-- **Canonical Normalization Uniqueness**: mathematically equal decimals have bit-identical
`normalize` representations (enabling sound O(1) `HashSet`/`HashMap` indexing). -/
theorem normalize_eq_of_eqv {a b : Decimal} (h : a.eqv b) : a.normalize = b.normalize :=
  eq_of_eqv_of_isNormalized (normalize_isNormalized a) (normalize_isNormalized b)
    (eqv_trans (normalize_eqv a) (eqv_trans h (eqv_symm (normalize_eqv b))))

theorem eqv_iff_normalize_eq (a b : Decimal) : a.eqv b ↔ a.normalize = b.normalize :=
  ⟨normalize_eq_of_eqv, fun h =>
    eqv_trans (eqv_symm (normalize_eqv a)) (by rw [h]; exact normalize_eqv b)⟩

theorem normalize_idempotent (d : Decimal) : d.normalize.normalize = d.normalize :=
  normalize_eq_of_eqv (normalize_eqv d)

theorem eqv_isMultipleOf_right {x d1 d2 : Decimal} (hd : d1.eqv d2) :
    x.isMultipleOf d1 ↔ x.isMultipleOf d2 := by
  unfold isMultipleOf eqv at *
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero d1.scale)
    calc
      x.mantissa * pow10 d2.scale * pow10 d1.scale
        = (x.mantissa * pow10 d1.scale) * pow10 d2.scale := by ac_rfl
      _ = (d1.mantissa * pow10 x.scale * k) * pow10 d2.scale := by rw [hk]
      _ = (d1.mantissa * pow10 d2.scale) * pow10 x.scale * k := by ac_rfl
      _ = (d2.mantissa * pow10 d1.scale) * pow10 x.scale * k := by rw [hd]
      _ = d2.mantissa * pow10 x.scale * k * pow10 d1.scale := by ac_rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply int_mul_right_cancel (pow10_ne_zero d2.scale)
    calc
      x.mantissa * pow10 d1.scale * pow10 d2.scale
        = (x.mantissa * pow10 d2.scale) * pow10 d1.scale := by ac_rfl
      _ = (d2.mantissa * pow10 x.scale * k) * pow10 d1.scale := by rw [hk]
      _ = (d2.mantissa * pow10 d1.scale) * pow10 x.scale * k := by ac_rfl
      _ = (d1.mantissa * pow10 d2.scale) * pow10 x.scale * k := by rw [hd]
      _ = d1.mantissa * pow10 x.scale * k * pow10 d2.scale := by ac_rfl

theorem eqv_mantissa_pos_iff {a b : Decimal} (h : a.eqv b) :
    0 < a.mantissa ↔ 0 < b.mantissa := by
  unfold eqv at h
  have hpa := pow10_pos a.scale
  have hpb := pow10_pos b.scale
  constructor
  · intro ha
    have h1 : 0 < a.mantissa * pow10 b.scale := Int.mul_pos ha hpb
    rw [h] at h1
    by_cases hb : 0 < b.mantissa
    · exact hb
    · have : b.mantissa * pow10 a.scale ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hpa)
      omega
  · intro hb
    have h1 : 0 < b.mantissa * pow10 a.scale := Int.mul_pos hb hpa
    rw [← h] at h1
    by_cases ha : 0 < a.mantissa
    · exact ha
    · have : a.mantissa * pow10 b.scale ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hpb)
      omega

theorem isMultipleOfB_normalize_right (x d : Decimal) :
    x.isMultipleOfB d.normalize = x.isMultipleOfB d := by
  have heqv := normalize_eqv d
  have hpos := eqv_mantissa_pos_iff heqv
  by_cases hd : 0 < d.mantissa
  · have hdn : 0 < d.normalize.mantissa := hpos.mpr hd
    cases h1 : x.isMultipleOfB d.normalize <;> cases h2 : x.isMultipleOfB d
    · rfl
    · exfalso
      have hm := (eqv_isMultipleOf_right heqv).mpr ((isMultipleOfB_iff x d hd).mp h2)
      have ht := (isMultipleOfB_iff x d.normalize hdn).mpr hm
      rw [ht] at h1; cases h1
    · exfalso
      have hm := (eqv_isMultipleOf_right heqv).mp ((isMultipleOfB_iff x d.normalize hdn).mp h1)
      have ht := (isMultipleOfB_iff x d hd).mpr hm
      rw [ht] at h2; cases h2
    · rfl
  · have hdle : d.mantissa ≤ 0 := by omega
    have hdnle : d.normalize.mantissa ≤ 0 := by
      have : ¬(0 < d.normalize.mantissa) := fun h => hd (hpos.mp h)
      omega
    unfold isMultipleOfB isMultipleOfFields
    simp [hdle, hdnle]

instance (a b : Decimal) : Decidable (a.eqv b) :=
  decidable_of_iff (a.beqFast b = true) (beqFast_iff_eqv a b)

instance (a b : Decimal) : Decidable (a.le b) :=
  decidable_of_iff (a.bleFast b = true) (bleFast_iff_le a b)

instance (a b : Decimal) : Decidable (a.lt b) :=
  decidable_of_iff (a.bltFast b = true) (bltFast_iff_lt a b)

instance (a : Decimal) : Decidable a.isInteger :=
  decidable_of_iff (a.isIntegerB = true) (isIntegerB_iff a)

instance (x d : Decimal) : Decidable (x.isMultipleOf d) :=
  if hd : 0 < d.mantissa then
    decidable_of_iff (x.isMultipleOfB d = true) (isMultipleOfB_iff x d hd)
  else by
    unfold isMultipleOf
    exact inferInstance

end Decimal

end Jsonschema
