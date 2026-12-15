import Jsonschema
import Plausible

/-!
# Executable `Plausible` Property-Based Fuzzing Suite (`interop_fuzz`)

Runs randomized property-based testing (with deterministic seed and shrinking) via `Plausible`
over core `Jsonschema` data structures, parsers, normalizers, the ECMA-262 Thompson NFA regex
engine, typed dialect schemas, and all three tiers of the verified optimizing compiler:

1. **`Decimal` (scales `0..30`, including `pow10Fast` `k ≥ 19` and `pow10Mod`)**:
   - `normalize` preserves `beqFast`
   - `beqFast` / `bleFast` / `bltFast` match exact integer cross-multiplication
   - `isMultipleOfB` matches exact cross-multiplication divisibility across distinct scales
     (`xsc < dsc`, `xsc == dsc`, `xsc > dsc`) for arbitrary dividends and positive divisors
2. **Recursive `Value` & `Lean.Json` (nested arrays/objects, duplicates, wide `≥ 8`-key objects)**:
   - `Value.ofJson v.toJson` is semantically equivalent (`eqvB`) to `v`
   - `Value.eqvB` holds across distinct representations (permuted object keys, rescaled decimals,
     including `≥ 8`-key objects exercising the `HashMap` path) and is symmetric
3. **`Uri` & `JsonPointer` (including `'~'`, `'/'`, `'0'`, `'1'` RFC 6901 escapes)**:
   - `Uri.stripFragment` is idempotent
   - `JsonPointer.parse p.toString = .ok p`
4. **Random ECMA-262 Regex Differential Fuzzing (Thompson NFA vs Reference `matchStep`)**:
   - Randomly generated regexes (literals, `[a-z]`, `[0-9]`, `\d`, `\w`, `|`, `*`, `+`, `?`, `{n,m}`,
     non-capturing groups, optional `^`/`$`) agree identically between `Regex.isMatch` (lockstep
     Thompson NFA) and unanchored `Regex.matchStep` (backtracking matcher)!
5. **Typed Dialect Schema Round-Trip & Multi-Tier Differential Compiler Fuzzing**:
   - Random `Draft202012.Schema` and `V1.Schema` generators covering keywords, `$defs`/`$ref`
     (Tier-2 inlining), `unevaluatedProperties`/`unevaluatedItems` and recursive `#` (Tier-3
     compiled node-table IR)
   - Strict round-trip `fromValue s.toValue = .ok s`
   - Strict differential agreement (`.ok a, .ok b => a == b`, rejecting unexpected `.error`)
     between reference `Validator.isValid`, `CompiledValidator.isValid`, `simplify` + `compile`,
     and direct `CompiledValidator.isValidJson`!
-/

open Jsonschema Jsonschema.Referencing Jsonschema.Eval Jsonschema.Optimize
open Plausible Plausible.Decorations

private def runCheck (name : String) (p : Prop)
    (p' : Decorations.DecorationsOf p := by mk_decorations) [Testable p']
    (cfg : Configuration := { numInst := 200, maxSize := 40, randomSeed := some 20261215, quiet := true }) :
    IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .success _ =>
    IO.println s!"  [PASS] {name}"
    return true
  | .gaveUp n =>
    IO.println s!"  [FAIL] {name}: gave up after {n} discarded inputs"
    return false
  | .failure _ xs n =>
    IO.println s!"  [FAIL] {name}: counterexample found after {n} shrinks: {xs}"
    return false

/-! ### Deterministic PRNG & Rich Generators (Values, Decimals, Strings, Regexes, Schemas) -/

private def nextSeed (s : Nat) : Nat :=
  (s * 1103515245 + 12345) % 2147483648

private def mkWideDec (m : Int) (s : Nat) : Decimal :=
  ⟨m, s % 31⟩

private def okEqBool : Except String Bool → Except String Bool → Bool
  | .ok a, .ok b => a == b
  | _, _ => false

private def specialChars : Array Char :=
  #['a', 'b', 'c', 'z', '0', '1', '9', '_', '-', '~', '/', '#', ' ']

private def genRichString (seed : Nat) (maxLen : Nat) : String :=
  let len := seed % (maxLen + 1)
  let rec go (st : Nat) (acc : List Char) : Nat → String
    | 0 => String.ofList acc.reverse
    | n + 1 =>
      let st' := nextSeed st
      let c := specialChars[st' % specialChars.size]!
      go st' (c :: acc) n
  go (nextSeed seed) [] len

private def genKeyName (seed : Nat) : String :=
  match seed % 12 with
  | 0 => "a" | 1 => "b" | 2 => "c" | 3 => "d"
  | 4 => "e" | 5 => "f" | 6 => "g" | 7 => "h"
  | 8 => "i" | 9 => "flag" | 10 => "head" | _ => "tail"

private def genArrElems (gen : Nat → Value) (elem : Value) (seed : Nat) : Nat → List Value
  | 0 => []
  | k + 1 =>
    let st' := nextSeed seed
    let v := if st' % 3 == 0 then elem else gen st'
    v :: genArrElems gen elem st' k

private def genWideFields (gen : Nat → Value) (seed : Nat) : List String → List (String × Value)
  | [] => []
  | k :: ks =>
    let st' := nextSeed seed
    (k, gen st') :: genWideFields gen st' ks

private def genObjFields (gen : Nat → Value) (seed : Nat) : Nat → List (String × Value)
  | 0 => []
  | k + 1 =>
    let st1 := nextSeed seed
    let st2 := nextSeed st1
    (genKeyName st1, gen st2) :: genObjFields gen st2 k

/-- Recursive depth-bounded JSON `Value` generator producing primitives, empty/duplicate/nested
arrays, duplicate-key objects, and wide (`≥ 8`-key) objects exercising `Value.eqvB`'s `HashMap` path. -/
private def genValue : Nat → Nat → Value
  | 0, seed =>
    match seed % 4 with
    | 0 => .null
    | 1 => .bool ((seed / 4) % 2 == 0)
    | 2 =>
      let s1 := nextSeed seed
      let raw : Int := Int.ofNat (s1 % 200) - 100
      .num (mkWideDec raw (s1 / 200))
    | _ => .str (genRichString seed 8)
  | depth + 1, seed =>
    let tag := seed % 10
    let s1 := nextSeed seed
    if tag == 0 then .null
    else if tag == 1 then .bool (s1 % 2 == 0)
    else if tag == 2 then
      let raw : Int := Int.ofNat (s1 % 200) - 100
      .num (mkWideDec raw (s1 / 200))
    else if tag == 3 then .str (genRichString s1 8)
    else if tag == 4 then
      let len := s1 % 6
      let elem := genValue depth (nextSeed s1)
      .arr (genArrElems (genValue depth) elem (nextSeed s1) len)
    else if tag == 5 then
      let headVal := .num (Decimal.ofInt (Int.ofNat (s1 % 20) - 5))
      if s1 % 3 == 0 then
        .obj [("head", headVal)]
      else
        .obj [("head", headVal), ("tail", genValue depth (nextSeed s1))]
    else if tag == 6 then
      let keys := ["a", "b", "c", "d", "e", "f", "g", "h", "i"]
      .obj (genWideFields (genValue depth) s1 keys)
    else if tag == 7 then
      let s2 := nextSeed s1
      let s3 := nextSeed s2
      .obj [("a", genValue depth s1), ("b", genValue depth s2), ("a", genValue depth s3)]
    else if tag == 8 then
      let len := s1 % 5
      .obj (genObjFields (genValue depth) (nextSeed s1) len)
    else
      .arr [genValue depth s1, genValue depth (nextSeed s1)]

mutual
/-- Structurally recursive helper reversing object key order and rescaling decimals on a
well-formed (duplicate-free) `Value`. -/
private def equivMutateWF : Value → Value
  | .null => .null
  | .bool b => .bool b
  | .num d => .num ⟨d.mantissa * 10, d.scale + 1⟩
  | .str s => .str s
  | .arr xs => .arr (equivMutateArr xs)
  | .obj fs => .obj (equivMutateObj fs).reverse

private def equivMutateArr : List Value → List Value
  | [] => []
  | v :: vs => equivMutateWF v :: equivMutateArr vs

private def equivMutateObj : List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: rest => (k, equivMutateWF v) :: equivMutateObj rest
end

/-- Produce a semantically equivalent `Value` with reversed object keys and rescaled
`Decimal`s (`⟨m, s⟩ ↦ ⟨m * 10, s + 1⟩`). -/
private def equivMutate (v : Value) : Value :=
  equivMutateWF (Value.ofJson v.toJson)

/-- Random ECMA-262 regex pattern generator (supported by both Thompson NFA and `matchStep`). -/
private def genRegexAtom (seed : Nat) : String :=
  match seed % 10 with
  | 0 => "a"
  | 1 => "b"
  | 2 => "0"
  | 3 => "_"
  | 4 => "[a-c]"
  | 5 => "[0-9]"
  | 6 => "\\d"
  | 7 => "\\w"
  | 8 => "(?:ab|cd)"
  | _ => "[a-z0-9_]"

private def genRegexQuant (seed : Nat) : String :=
  match seed % 7 with
  | 0 => ""
  | 1 => "*"
  | 2 => "+"
  | 3 => "?"
  | 4 => "{1,3}"
  | 5 => "{0,2}"
  | _ => "{2}"

private def genRegexString (seed : Nat) : String :=
  let s1 := nextSeed seed
  let s2 := nextSeed s1
  let s3 := nextSeed s2
  let s4 := nextSeed s3
  let p1 := genRegexAtom s1 ++ genRegexQuant s2
  let p2 := genRegexAtom s3 ++ genRegexQuant s4
  let core :=
    match seed % 4 with
    | 0 => p1
    | 1 => p1 ++ p2
    | 2 => p1 ++ "|" ++ p2
    | _ => "(?:" ++ p1 ++ "|" ++ p2 ++ ")" ++ genRegexQuant (nextSeed s4)
  match (seed / 4) % 4 with
  | 0 => core
  | 1 => "^" ++ core
  | 2 => core ++ "$"
  | _ => "^(?:" ++ core ++ ")$"

/-- Reference unanchored execution via `Regex.matchStep` (for differential check against `runNfa`). -/
private def matchStepUnanchored (r : Regex.Compiled) (s : String) : Bool :=
  let chars := s.toList.toArray
  let initCaps : Array (Option (Nat × Nat)) := Array.replicate (r.groupCount + 1) none
  let fuel := (chars.size + r.patSize + 4) * 16 + 256
  if r.anchoredStart then
    !(Regex.matchStep chars fuel r.pattern { pos := 0, captures := initCaps }).isEmpty
  else
    Id.run do
      for start in [:chars.size + 1] do
        if !(Regex.matchStep chars fuel r.pattern { pos := start, captures := initCaps }).isEmpty then
          return true
      return false

/-! ### Random Typed Dialect Schema Generators (Covering Tier-1, Tier-2 `$defs`/`$ref`, Tier-3 NodeTable) -/

private def genDraft202012Schema (seed : Nat) : Draft202012.Schema :=
  let s1 := nextSeed seed
  let s2 := nextSeed s1
  let lo : Decimal := Decimal.ofInt (Int.ofNat (s1 % 60) - 30)
  let hi : Decimal := Decimal.ofInt (Int.ofNat (s2 % 60) + 10)
  let minL : Nat := s1 % 4
  let maxL : Nat := minL + (s2 % 6)
  match seed % 10 with
  | 0 => .bool (s1 % 2 == 0)
  | 1 => .obj {
      «type» := some (.single (if s1 % 2 == 0 then .integer else .number))
      minimum := some lo
      maximum := some hi
      multipleOf := some ⟨Decimal.ofNat ((s2 % 5) + 1), by simp [Decimal.ofNat]; omega⟩
    }
  | 2 => .obj {
      «type» := some (.single .string)
      minLength := some minL
      maxLength := some maxL
      pattern := some (RegexPattern.ofValid "^[a-z0-9_]*$")
    }
  | 3 => .obj {
      «type» := some (.single .array)
      minItems := some (s1 % 3)
      maxItems := some (2 + (s2 % 4))
      uniqueItems := some (s1 % 2 == 0)
      items := some (Draft202012.Schema.obj { «type» := some (.many ⟨.integer, [.string, .boolean]⟩) })
    }
  | 4 => .obj {
      «type» := some (.single .object)
      properties := some [("a", Draft202012.Schema.obj { «type» := some (.single .number), minimum := some lo }),
                          ("b", Draft202012.Schema.obj { «type» := some (.single .string), minLength := some minL })]
      required := some ⟨["a"], by decide⟩
      additionalProperties := some (.bool (s2 % 2 == 0))
      minProperties := some (s1 % 3)
      maxProperties := some (3 + (s2 % 8))
    }
  | 5 =>
    .obj {
      anyOf := some ⟨Draft202012.Schema.obj { «type» := some (.single .integer), minimum := some lo },
                     [Draft202012.Schema.obj { «type» := some (.single .string), maxLength := some maxL },
                      Draft202012.Schema.obj {
                        «not» := some (Draft202012.Schema.obj { «type» := some (.single .null) })
                        «type» := some (.single .boolean) }]⟩
    }
  | 6 =>
    .obj {
      «if» := some (Draft202012.Schema.obj { «type» := some (.single .number) })
      «then» := some (Draft202012.Schema.obj { minimum := some lo })
      «else» := some (Draft202012.Schema.obj { «type» := some (.many ⟨.string, [.boolean, .null]⟩) })
    }
  | 7 =>
    .obj {
      defs := some [("num", Draft202012.Schema.obj { «type» := some (.single .number), minimum := some lo }),
                    ("str", Draft202012.Schema.obj { «type» := some (.single .string), maxLength := some maxL })]
      «type» := some (.single .object)
      properties := some [("a", Draft202012.Schema.obj { ref := some ⟨"#/$defs/num"⟩ }),
                          ("b", Draft202012.Schema.obj { ref := some ⟨"#/$defs/str"⟩ })]
      required := some ⟨["a"], by decide⟩
    }
  | 8 =>
    .obj {
      defs := some [("base", Draft202012.Schema.obj {
                 properties := some [("a", Draft202012.Schema.obj { «type» := some (.single .number) })] })]
      allOf := some ⟨Draft202012.Schema.obj { ref := some ⟨"#/$defs/base"⟩ },
                     [Draft202012.Schema.obj {
                        properties := some [("b", Draft202012.Schema.obj { «type» := some (.single .string) })] }]⟩
      unevaluatedProperties := some (.bool false)
    }
  | _ =>
    .obj {
      «type» := some (.single .object)
      properties := some [("head", Draft202012.Schema.obj { «type» := some (.single .integer), minimum := some lo }),
                          ("tail", Draft202012.Schema.obj { ref := some ⟨"#"⟩ })]
      required := some ⟨["head"], by decide⟩
      additionalProperties := some (.bool false)
    }

private def genV1Schema (seed : Nat) : V1.Schema :=
  let s1 := nextSeed seed
  let s2 := nextSeed s1
  let lo : Decimal := Decimal.ofInt (Int.ofNat (s1 % 60) - 30)
  let hi : Decimal := Decimal.ofInt (Int.ofNat (s2 % 60) + 10)
  match seed % 8 with
  | 0 => .bool (s1 % 2 == 0)
  | 1 => .obj {
      «type» := some (.single .number)
      exclusiveMinimum := some lo
      maximum := some hi
    }
  | 2 => .obj {
      «type» := some (.single .array)
      minItems := some (s1 % 3)
      maxItems := some (2 + (s2 % 4))
      uniqueItems := some true
      prefixItems := some ⟨V1.Schema.obj { «type» := some (.single .number) },
                           [V1.Schema.obj { «type» := some (.single .string) }]⟩
      items := some (.bool (s2 % 2 == 0))
    }
  | 3 => .obj {
      «type» := some (.single .object)
      properties := some [("a", V1.Schema.obj { «type» := some (.single .number) }),
                          ("flag", V1.Schema.obj { «type» := some (.single .boolean) })]
      dependentRequired := some [("flag", UniqueStrings.mk ["a"] (by decide))]
    }
  | 4 => .obj {
      oneOf := some ⟨V1.Schema.obj { «type» := some (.single .integer), minimum := some lo },
                     [V1.Schema.obj { «type» := some (.single .number), maximum := some hi }]⟩
    }
  | 5 =>
    .obj {
      defs := some [("item", V1.Schema.obj { «type» := some (.many ⟨.integer, [.string]⟩) })]
      «type» := some (.single .array)
      items := some (V1.Schema.obj { ref := some ⟨"#/$defs/item"⟩ })
      minItems := some 1
    }
  | 6 =>
    .obj {
      prefixItems := some ⟨V1.Schema.obj { «type» := some (.single .number) }, []⟩
      unevaluatedItems := some (V1.Schema.obj { «type» := some (.single .string) })
    }
  | _ =>
    .obj {
      «type» := some (.single .object)
      properties := some [("head", V1.Schema.obj { «type» := some (.single .integer) }),
                          ("tail", V1.Schema.obj { ref := some ⟨"#"⟩ })]
      required := some ⟨["head"], by decide⟩
    }

/-! ### Property Suites -/

private def checkDecimalSuite : IO Bool := do
  let r1 ← runCheck "Decimal.normalize preserves beqFast (scales 0..30)"
    (∀ (m : Int) (s : Nat),
      let d := mkWideDec m s
      d.normalize.beqFast d = true)
  let r2 ← runCheck "Decimal.beqFast matches exact cross-multiplication (scales 0..30)"
    (∀ (m1 m2 : Int) (s1 s2 : Nat),
      let d1 := mkWideDec m1 s1
      let d2 := mkWideDec m2 s2
      d1.beqFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale = d2.mantissa * Decimal.pow10 d1.scale))
  let r3 ← runCheck "Decimal.bleFast matches exact cross-multiplication order (scales 0..30)"
    (∀ (m1 m2 : Int) (s1 s2 : Nat),
      let d1 := mkWideDec m1 s1
      let d2 := mkWideDec m2 s2
      d1.bleFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale ≤ d2.mantissa * Decimal.pow10 d1.scale))
  let r4 ← runCheck "Decimal.bltFast matches exact cross-multiplication strict order (scales 0..30)"
    (∀ (m1 m2 : Int) (s1 s2 : Nat),
      let d1 := mkWideDec m1 s1
      let d2 := mkWideDec m2 s2
      d1.bltFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale < d2.mantissa * Decimal.pow10 d1.scale))
  let r5 ← runCheck "Decimal.isMultipleOfB matches exact divisibility across distinct scales (xsc <, =, > dsc)"
    (∀ (m1 m2 : Int) (s1 s2 : Nat),
      let d1 := mkWideDec m1 s1
      let d2 : Decimal := ⟨Int.ofNat (m2.natAbs % 25 + 1), s2 % 31⟩
      let lhs := d1.mantissa * Decimal.pow10 d2.scale
      let rhs := d2.mantissa * Decimal.pow10 d1.scale
      d1.isMultipleOfB d2 = decide (lhs % rhs = 0))
  return r1 && r2 && r3 && r4 && r5

private def checkDataSuite : IO Bool := do
  let r1 ← runCheck "Value.ofJson (v.toJson) eqvB v on recursive/wide/duplicate-key Values"
    (∀ (seed : Nat),
      let v := genValue 3 seed
      (Value.ofJson v.toJson).eqvB v = true)
  let r2 ← runCheck "Value.eqvB holds across key-permuted & decimal-rescaled Values (incl. ≥8-key HashMap)"
    (∀ (s1 s2 : Nat),
      let v1 := genValue 3 s1
      let v1' := equivMutate v1
      let v2 := genValue 3 s2
      v1.eqvB v1' = true ∧ v1'.eqvB v1 = true ∧ v1.eqvB v2 = v2.eqvB v1)
  let r3 ← runCheck "Uri.stripFragment idempotent"
    (∀ (s1 s2 : Nat),
      let u := genRichString s1 12 ++ "#" ++ genRichString s2 8
      Uri.stripFragment (Uri.stripFragment u) = Uri.stripFragment u)
  let r4 ← runCheck "JsonPointer.parse (p.toString) round-trip with '~', '/', '0', '1' tokens"
    (∀ (s1 s2 s3 : Nat),
      let p : JsonPointer := ⟨[genRichString s1 6, genRichString s2 6, genRichString s3 6]⟩
      (match JsonPointer.parse p.toString with | .ok q => q == p | .error _ => false) = true)
  let r5 ← runCheck "Regex Thompson NFA (isMatch) agrees identically with matchStep on random regexes"
    (∀ (rSeed sSeed : Nat),
      let pat := genRegexString rSeed
      let input := genRichString sSeed 12
      (match Regex.compile pat with
      | .ok r => Regex.isMatch r input == matchStepUnanchored r input
      | .error _ => false) = true)
  return r1 && r2 && r3 && r4 && r5

private def checkDifferentialSuite : IO Bool := do
  let r1 ← runCheck "Draft202012.Schema strict round-trip (fromValue s.toValue == .ok s)"
    (∀ (schemaSeed : Nat),
      let s := genDraft202012Schema schemaSeed
      (match Draft202012.fromValue s.toValue with | .ok s' => s' == s | .error _ => false) = true)
  let r2 ← runCheck "V1.Schema strict round-trip (fromValue s.toValue == .ok s)"
    (∀ (schemaSeed : Nat),
      let s := genV1Schema schemaSeed
      (match V1.fromValue s.toValue with | .ok s' => s' == s | .error _ => false) = true)
  let r3 ← runCheck "Draft202012 random schemas (Tiers 1-3): compile & simplify agree with reference Validator"
    (∀ (schemaSeed valSeed : Nat),
      let s := genDraft202012Schema schemaSeed
      let dVal := Draft202012.validator s
      let dComp := Draft202012.compile s
      let dSimpComp := Draft202012.compile (Draft202012.simplify s)
      let v := Value.ofJson (genValue 3 valSeed).toJson
      (okEqBool (dVal.isValid v) (dComp.isValid v) &&
       okEqBool (dComp.isValid v) (dSimpComp.isValid v) &&
       okEqBool (dComp.isValidJson v.toJson) (dComp.isValid v)) = true)
  let r4 ← runCheck "V1 random schemas (Tiers 1-3): compile & simplify agree with reference Validator"
    (∀ (schemaSeed valSeed : Nat),
      let s := genV1Schema schemaSeed
      let v1Val := V1.validator s
      let v1Comp := V1.compile s
      let v1SimpComp := V1.compile (V1.simplify s)
      let v := Value.ofJson (genValue 3 valSeed).toJson
      (okEqBool (v1Val.isValid v) (v1Comp.isValid v) &&
       okEqBool (v1Comp.isValid v) (v1SimpComp.isValid v) &&
       okEqBool (v1Comp.isValidJson v.toJson) (v1Comp.isValid v)) = true)
  return r1 && r2 && r3 && r4

def main : IO UInt32 := do
  IO.println "=== Plausible Property-Based Fuzzing Suite ==="
  let ok1 ← checkDecimalSuite
  let ok2 ← checkDataSuite
  let ok3 ← checkDifferentialSuite
  if ok1 && ok2 && ok3 then
    IO.println "ALL 14 PLAUSIBLE FUZZING PROPERTIES PASSED!"
    return 0
  else
    IO.println "SOME PLAUSIBLE FUZZING PROPERTIES FAILED!"
    return 1
