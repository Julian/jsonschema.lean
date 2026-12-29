module

public import JsonschemaInterop.Plausible.Data

/-!
# Schema-Directed `Plausible` Instance Generation (`hypothesis-jsonschema` for Lean 4)

Synthesizes JSON `Value`s directly from any JSON Schema (`Draft202012.Schema`, `V1.Schema`, or
core `Schema`) by inspecting its constraints—mirroring and formally verifying the architecture of
`hypothesis-jsonschema`:

- **Exact rational-grid numeric synthesis** (`genNumberForObj`) supporting `integer` / `number`,
  `minimum` / `exclusiveMinimum`, `maximum` / `exclusiveMaximum`, exact integer or fractional
  `multipleOf` (including rational LCM when combining multiple `multipleOf`s), automatic decimal
  scale refinement for tight exclusive fractional bounds, and balanced window sampling
- **Regex-directed string synthesis** (`genStringForPattern` / `genStringForRegex`) directly from
  parsed `Jsonschema.Regex.Pattern` ASTs over full printable ASCII + Unicode samples, with
  length-budget-aware repetition bounds and left/right padding for partially-anchored patterns
- **Lossless conjunction IR (`MergedConstraints`)**: preserves sibling `anyOf`, `oneOf`,
  `if`/`then`/`else`, `not`, `pattern`, `contains` (`minContains`/`maxContains`), and `multipleOf`
  clauses without cross-splicing; preserves exact JSON Schema scoping for `prefixItems`+`items`
  and `properties`/`patternProperties`+`additionalProperties`; actively handles `not` (contradiction
  detection, type subtraction, and `const`/`enum` avoidance)
- **Full `Registry`-aware `$ref` / `$dynamicRef` / `$anchor` resolution** plus local `#` /
  `#/$defs/<name>` / percent-decoded JSON Pointer fallback, supporting guarded recursive schemas
- **Structured container synthesis**: `prefixItems`, `items`, `contains` (`minContains`/`maxContains`
  with compatible-slot selection and `unevaluatedItems: false`), `uniqueItems`, `required`,
  `dependentRequired`, `dependentSchemas` fixed-point closure, `properties`, all `patternProperties`,
  `additionalProperties`, `propertyNames`, and `unevaluatedProperties`
- **Proof-carrying generation, `SampleableExt`, and formal soundness theorems**:
  `lowerIndexBound_sound`, `upperIndexBound_sound`, `genStringOfLen_sound`,
  `genStringForRegex_sound`, `fromCompiledValidator_sound`, `fromCoreSchema_sound`,
  `fromSchema_sound`, `fromV1Schema_sound`, `fromSchemaJson_sound`, and `genForSimpleType_sound`.
-/

@[expose] public section

namespace JsonschemaInterop.PlausibleBridge

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize
open Plausible

/-! ### 1. Exact Integer Floor/Ceiling Division & Numeric Grid Synthesis -/

/-- Exact integer floor division `⌊b / a⌋` for `a > 0`. -/
def floorDivInt (b a : Int) : Int :=
  Int.fdiv b a

/-- Exact integer ceiling division `⌈b / a⌉` for `a > 0`. -/
def ceilDivInt (b a : Int) : Int :=
  -(Int.fdiv (-b) a)

/-- Lower bound on integer multiplier `k` so `k * stepNum / stepDen ≥ d` (or `>` when `strict`),
assuming `0 < stepNum` and `0 < stepDen`. -/
def lowerIndexBound (stepNum stepDen : Nat) (d : Decimal) (strict : Bool) : Int :=
  let a : Int := (stepNum : Int) * Decimal.pow10 d.scale
  let b : Int := d.mantissa * (stepDen : Int)
  ceilDivInt (if strict then b + 1 else b) a

/-- Upper bound on integer multiplier `k` so `k * stepNum / stepDen ≤ d` (or `<` when `strict`),
assuming `0 < stepNum` and `0 < stepDen`. -/
def upperIndexBound (stepNum stepDen : Nat) (d : Decimal) (strict : Bool) : Int :=
  let a : Int := (stepNum : Int) * Decimal.pow10 d.scale
  let b : Int := d.mantissa * (stepDen : Int)
  floorDivInt (if strict then b - 1 else b) a

/-- Tighten an optional lower bound `(bound, strict)` with a new bound (normalizing decimals). -/
def tightenLower (cur : Option (Decimal × Bool)) (d0 : Decimal) (strict : Bool) :
    Option (Decimal × Bool) :=
  let d := d0.normalize
  match cur with
  | none => some (d, strict)
  | some (c, cs) =>
    if c.bltFast d then some (d, strict)
    else if d.bltFast c then some (c, cs)
    else some (c, cs || strict)

/-- Tighten an optional upper bound `(bound, strict)` with a new bound (normalizing decimals). -/
def tightenUpper (cur : Option (Decimal × Bool)) (d0 : Decimal) (strict : Bool) :
    Option (Decimal × Bool) :=
  let d := d0.normalize
  match cur with
  | none => some (d, strict)
  | some (c, cs) =>
    if d.bltFast c then some (d, strict)
    else if c.bltFast d then some (c, cs)
    else some (c, cs || strict)

/-- Compute exact rational LCM of two positive normalized `Decimal`s when the result fits in
scale `≤ 12`, returning `none` if the combined scale would overflow. -/
def lcmPosDecimal (a0 b0 : Decimal) : Option Decimal :=
  let a := a0.normalize
  let b := b0.normalize
  if a.mantissa ≤ 0 || b.mantissa ≤ 0 then none
  else
    let sc := max a.scale b.scale
    if sc > 12 then none
    else
      let na := a.mantissa.natAbs * (Decimal.pow10 (sc - a.scale)).natAbs
      let nb := b.mantissa.natAbs * (Decimal.pow10 (sc - b.scale)).natAbs
      let g := Nat.gcd na nb
      if g == 0 then none
      else some (Decimal.mk ((na / g * nb : Nat) : Int) sc).normalize

/-- Check whether candidate decimal `x` satisfies all bounds, integrality, and `multipleOf`s. -/
def checkDecimalConstraints (loBound hiBound : Option (Decimal × Bool)) (isInt : Bool)
    (mults : List Decimal) (x : Decimal) : Bool :=
  let okInt := !isInt || x.isIntegerB
  let okLo := match loBound with
    | none => true
    | some (lo, false) => lo.bleFast x
    | some (lo, true) => lo.bltFast x
  let okHi := match hiBound with
    | none => true
    | some (hi, false) => x.bleFast hi
    | some (hi, true) => x.bltFast hi
  let okMult := mults.all fun m => m.mantissa > 0 && x.isMultipleOfB m
  okInt && okLo && okHi && okMult

/-- Find the smallest scale `sc ∈ [startSc, 18]` where the decimal grid `10^(-sc)` contains at
least one point in `(loBound, hiBound)`. -/
def refineFractionalScale (loBound hiBound : Option (Decimal × Bool)) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, sc =>
    if sc > 18 then none
    else
      let den := (Decimal.pow10 sc).natAbs
      let ok : Bool :=
        match loBound, hiBound with
        | some (lo, ls), some (hi, hs) =>
          decide (lowerIndexBound 1 den lo ls ≤ upperIndexBound 1 den hi hs)
        | _, _ => true
      if ok then some sc
      else refineFractionalScale loBound hiBound rem (sc + 1)

/-- Sample an integer grid index inside `[lo, hi]` with balanced coverage near `lo`, `hi`, and `0`
when the interval is wider than `2 * span`. -/
def sampleIntWindow (lo hi span : Int) (h : lo ≤ hi) (hspan : 0 ≤ span) : Gen Int := do
  if hi - lo ≤ span * 2 then
    let ⟨k, _⟩ ← Gen.choose Int lo hi h
    return k
  else
    let ⟨zone, _⟩ ← Gen.choose Nat 0 2 (by omega)
    if zone == 0 then
      let hi1 := min hi (lo + span)
      let ⟨k, _⟩ ← Gen.choose Int lo hi1 (by omega)
      return k
    else if zone == 1 then
      let lo1 := max lo (hi - span)
      let ⟨k, _⟩ ← Gen.choose Int lo1 hi (by omega)
      return k
    else if _ : lo ≤ 0 ∧ 0 ≤ hi then
      let lo1 := max lo (-span)
      let hi1 := min hi span
      let ⟨k, _⟩ ← Gen.choose Int lo1 hi1 (by omega)
      return k
    else
      let mid := lo + (hi - lo) / 2
      let lo1 := max lo (mid - span)
      let hi1 := min hi (mid + span)
      let ⟨k, _⟩ ← Gen.choose Int lo1 hi1 (by omega)
      return k

/-- Synthesize a `Decimal` satisfying numeric bounds (`minimum`, `exclusiveMinimum`, `maximum`,
`exclusiveMaximum`, all `multipleOf`s) and integrality (`isInt`). Fails cleanly via `GenError`
when the interval is empty so `Gen.backtrack` can explore other branches. -/
def genNumberForObj (o : SchemaObj) (isInt : Bool) (extraMults : List Decimal := []) : Gen Decimal := do
  let sz ← Gen.getSize
  let loBound :=
    let b1 := match o.minimum with | some d => tightenLower none d false | none => none
    match o.exclusiveMinimum with | some d => tightenLower b1 d true | none => b1
  let hiBound :=
    let b1 := match o.maximum with | some d => tightenUpper none d false | none => none
    match o.exclusiveMaximum with | some d => tightenUpper b1 d true | none => b1
  -- Quick unsatisfiability check on normalized bounds
  match loBound, hiBound with
  | some (lo, ls), some (hi, hs) =>
    if hi.bltFast lo || ((ls || hs) && lo.beqFast hi) then
      throw (GenError.genError "empty numeric interval")
  | _, _ => pure ()
  let allMults : List Decimal :=
    (match o.multipleOf with | some m => [m.normalize] | none => []) ++
    extraMults.map Decimal.normalize
  if allMults.any fun m => decide (m.mantissa ≤ 0) then
    throw (GenError.genError "non-positive multipleOf")
  -- Combine all `multipleOf` constraints via exact rational LCM when feasible
  let combinedMult? : Option (Option Decimal) :=
    allMults.foldl (fun acc m =>
      match acc with
      | none => none
      | some none => some (some m)
      | some (some cur) =>
        match lcmPosDecimal cur m with
        | some l => some (some l)
        | none => none
    ) (some none)
  let loScaleOk := match loBound with | some (d, _) => d.scale ≤ 18 | none => true
  let hiScaleOk := match hiBound with | some (d, _) => d.scale ≤ 18 | none => true
  let multScaleOk := match combinedMult? with
    | some (some m) => m.scale ≤ 12
    | some none => true
    | none => false
  if !loScaleOk || !hiScaleOk || !multScaleOk then
    -- High-scale fallback: only return a verified witness (0 or inclusive bound), else fail cleanly
    let cands : List Decimal :=
      [Decimal.ofInt 0] ++
      (match loBound with | some (d, false) => [d] | _ => []) ++
      (match hiBound with | some (d, false) => [d] | _ => [])
    match cands.find? (checkDecimalConstraints loBound hiBound isInt allMults) with
    | some w => return w
    | none => throw (GenError.genError "no exact grid witness for extreme-scale numeric constraints")
  -- Determine exact grid step `(stepNum, stepDen, stepScale)`
  let (stepNum, stepDen, stepScale) ←
    match combinedMult? with
    | some (some m) =>
      let num := m.mantissa.natAbs
      let den := (Decimal.pow10 m.scale).natAbs
      if isInt then
        let g := Nat.gcd num den
        pure (max 1 (num / g), 1, 0)
      else
        pure (num, den, m.scale)
    | _ =>
      if isInt then
        pure (1, 1, 0)
      else
        let baseScale :=
          max (match loBound with | some (d, _) => min d.scale 18 | none => 0)
              (match hiBound with | some (d, _) => min d.scale 18 | none => 0)
        let ⟨extra, _⟩ ← Gen.choose Nat 0 2 (by omega)
        let startSc := min 18 (baseScale + extra)
        match refineFractionalScale loBound hiBound (19 - startSc) startSc with
        | some sc => pure (1, (Decimal.pow10 sc).natAbs, sc)
        | none => throw (GenError.genError "empty fractional numeric interval")
  let span : Int := (max 20 (sz * 4) : Nat)
  have hspan : 0 ≤ span := Int.natCast_nonneg _
  let kLoOpt := loBound.map fun (d, s) => lowerIndexBound stepNum stepDen d s
  let kHiOpt := hiBound.map fun (d, s) => upperIndexBound stepNum stepDen d s
  let k ←
    match kLoOpt, kHiOpt with
    | some lo, some hi =>
      if h : lo ≤ hi then sampleIntWindow lo hi span h hspan
      else throw (GenError.genError "empty numeric grid interval")
    | some lo, none =>
      let ⟨k, _⟩ ← Gen.choose Int lo (lo + span) (by omega)
      pure k
    | none, some hi =>
      let ⟨k, _⟩ ← Gen.choose Int (hi - span) hi (by omega)
      pure k
    | none, none =>
      have hsp : -span ≤ span := by omega
      let ⟨k, _⟩ ← Gen.choose Int (-span) span hsp
      pure k
  let cand := Decimal.mk (k * (stepNum : Int)) stepScale
  if checkDecimalConstraints loBound hiBound isInt allMults cand then
    return cand
  else
    throw (GenError.genError "numeric candidate failed post-check")

/-! ### 2. Regex-Directed String Synthesis (`Jsonschema.Regex.Pattern → Gen String`) -/

/-- Full printable ASCII range `0x20..0x7E` (all 95 non-control, non-line-terminator ASCII chars)
for `.` (`.any`) and negated character classes. -/
def printableAscii : Array Char :=
  (List.range 95).toArray.map fun i => Char.ofNat (32 + i)

/-- Extended printable ASCII + curated non-ASCII Unicode characters (Greek, Cyrillic, Han, currency,
math symbols, accented Latin, emoji) for Unicode property `\p{...}` and negated classes. -/
def unicodeWitnessPool : Array Char :=
  printableAscii ++ #['é', 'ñ', 'ü', 'α', 'λ', 'Ω', 'д', 'Ж', '中', '日', '€', '£', '¥', '∑', '≤', '😀', '🚀']

/-- Synthesize a single character matching a positive `Regex.CharAtom`. -/
def genCharForAtom : Regex.CharAtom → Gen Char
  | .single c => return c
  | .range lo hi =>
    if h : lo.toNat ≤ hi.toNat then do
      let hiClamp := min hi.toNat (lo.toNat + 128)
      let ⟨cp, _⟩ ← Gen.choose Nat lo.toNat hiClamp (by omega)
      if Nat.IsValidChar cp then return Char.ofNat cp else return lo
    else
      throw (GenError.genError "empty character range")
  | .digit false =>
    let digits : Array Char := #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']
    genCharFrom digits
  | .digit true =>
    let nonDigits : Array Char := #['a', 'b', 'z', 'A', '_', '-', ' ', '$', '!']
    genCharFrom nonDigits
  | .word false =>
    genCharFrom identChars
  | .word true =>
    let nonWord : Array Char := #['-', '.', ' ', '!', '/', '~', ':', '$', '@', '#']
    genCharFrom nonWord
  | .space false =>
    let spaces : Array Char := #[' ', '\t', '\n']
    genCharFrom spaces
  | .space true =>
    genCharFrom identChars
  | .unicodeProp prop neg =>
    let matching := unicodeWitnessPool.toList.filter fun c =>
      match Unicode.matchProperty prop c with
      | some b => xor b neg
      | none => false
    if h : 0 < matching.length then
      Gen.elements matching h
    else
      throw (GenError.genError s!"no witness for Unicode property {prop}")

/-- Synthesize a single character matching `Regex.CharClass neg atoms`. -/
def genCharForClass (neg : Bool) (atoms : List Regex.CharAtom) : Gen Char := do
  if !neg then
    match atoms with
    | [] => throw (GenError.genError "empty positive character class")
    | _ =>
      let gens := atoms.map fun a => (1, genCharForAtom a)
      Gen.backtrack gens
  else
    let matching := unicodeWitnessPool.toList.filter (Regex.matchCharClass true atoms)
    if h : 0 < matching.length then
      Gen.elements matching h
    else
      throw (GenError.genError "no printable witness for negated character class")

/-- Repeat generator `g` `k` times and concatenate the resulting strings. -/
def genRepeatString (g : Gen String) : Nat → Gen String
  | 0 => return ""
  | k + 1 => do
    let s1 ← g
    let s2 ← genRepeatString g k
    return s1 ++ s2

mutual
/-- Structurally recursive string synthesizer driven directly by a parsed `Jsonschema.Regex.Pattern`
AST (no artificial fuel on finite regex trees), using `repBudget` to scale unbounded/wide
repetition counts to satisfy surrounding `minLength` / `maxLength` bounds. -/
def genStringForPattern (repBudget : Nat) : Regex.Pattern → Gen String
  | .empty => return ""
  | .char c => return String.singleton c
  | .any => genCharFrom printableAscii |>.map String.singleton
  | .charClass neg atoms => (genCharForClass neg atoms).map String.singleton
  | .anchorStart => return ""
  | .anchorEnd => return ""
  | .wordBoundary _ => return ""
  | .seq ps => genStringForPatternList repBudget ps
  | .alt l r =>
    Gen.backtrack [(1, genStringForPattern repBudget l), (1, genStringForPattern repBudget r)]
  | .group _ body => genStringForPattern repBudget body
  | .repeat body rMin rMax _ => do
    if rMin > 256 then
      throw (GenError.genError "regex repeat minimum too large")
    let cap := min repBudget 48
    let hiOpt :=
      match rMax with
      | some m =>
        if rMin > m then none
        else some (min m (max rMin (min (rMin + cap) (max rMin 48))))
      | none => some (min (rMin + cap) (max rMin 48))
    match hiOpt with
    | none => throw (GenError.genError "impossible repeat bounds (min > max)")
    | some hi =>
      if h : rMin ≤ hi then
        let ⟨k, _⟩ ← Gen.choose Nat rMin hi h
        genRepeatString (genStringForPattern (repBudget / 2) body) k
      else
        throw (GenError.genError "impossible repeat bounds")
  | .backref _ => return ""
  | .lookahead _ _ => return ""
  | .lookbehind _ _ => return ""

/-- Concatenate strings generated for each element of a regex `.seq`. -/
def genStringForPatternList (repBudget : Nat) : List Regex.Pattern → Gen String
  | [] => return ""
  | p :: ps => do
    let s1 ← genStringForPattern repBudget p
    let s2 ← genStringForPatternList repBudget ps
    return s1 ++ s2
end

mutual
/-- Conservatively detect whether a `Regex.Pattern` enforces an end-of-string anchor `$`. -/
def hasEndAnchor : Regex.Pattern → Bool
  | .anchorEnd => true
  | .group _ body => hasEndAnchor body
  | .alt l r => hasEndAnchor l && hasEndAnchor r
  | .seq ps => hasEndAnchorList ps
  | _ => false

/-- Check whether the last element of a regex `.seq` enforces `$`. -/
def hasEndAnchorList : List Regex.Pattern → Bool
  | [] => false
  | [p] => hasEndAnchor p
  | _ :: ps => hasEndAnchorList ps
end

/-- Check length bounds `[minLen, maxLen]` on string `s`. -/
def checkStrLen (minLen : Nat) (maxLen : Option Nat) (s : String) : Bool :=
  minLen ≤ s.length && (match maxLen with | some hi => s.length ≤ hi | none => true)

/-- Repetition budget heuristic for `genStringForRegexAux`. -/
def regexRepBudget (minLen : Nat) (maxLen : Option Nat) (attempts : Nat) : Nat :=
  match maxLen with
  | some hi =>
    if attempts % 2 == 0 then min hi (max minLen 3) else min hi (max (minLen + 2) 4)
  | none => max (minLen + 2) 4

/-- Optionally pad a synthesized regex witness on the right or left when shorter than `minLen`,
trying both sides when the first padded candidate fails `Regex.isMatch` (handles mixed-anchor
alternations such as `^a|b$`). -/
def padRegexCandidate (r : Regex.Compiled) (minLen : Nat) (maxLen : Option Nat) (base : String) :
    Gen String := do
  if checkStrLen minLen maxLen base && Regex.isMatch r base then
    pure base
  else if base.length < minLen then
    let need := minLen - base.length
    let pad ← genStringOfLen identChars need need (by omega)
    let rightCand := base ++ pad
    let leftCand := pad ++ base
    if !hasEndAnchor r.pattern then
      if Regex.isMatch r rightCand then pure rightCand
      else if Regex.isMatch r leftCand then pure leftCand
      else pure base
    else if !r.anchoredStart then
      if Regex.isMatch r leftCand then pure leftCand
      else if Regex.isMatch r rightCand then pure rightCand
      else pure base
    else
      pure base
  else
    pure base

/-- Retry loop for `genStringForRegex` attempting up to `attempts` pattern-AST syntheses,
scaling repetition budgets to `[minLen, maxLen]` and padding left/right when unanchored. -/
def genStringForRegexAux (r : Regex.Compiled) (minLen : Nat) (maxLen : Option Nat) :
    Nat → Gen String
  | 0 => throw (GenError.genError s!"could not synthesize string matching regex '{r.source}'")
  | attempts + 1 => do
    let base ← genStringForPattern (regexRepBudget minLen maxLen attempts) r.pattern
    let cand ← padRegexCandidate r minLen maxLen base
    if checkStrLen minLen maxLen cand && Regex.isMatch r cand then
      return cand
    else
      genStringForRegexAux r minLen maxLen attempts

/-- Synthesize a string matching compiled ECMA-262 regex `r` (respecting optional `minLength` /
`maxLength` bounds when provided). -/
def genStringForRegex (r : Regex.Compiled) (minLen : Nat := 0) (maxLen : Option Nat := none) :
    Gen String :=
  genStringForRegexAux r minLen maxLen 20

/-- Retry generating a string matching a primary compiled regex plus all extra regex patterns. -/
def genStringForAllPatternsAux (primary : Regex.Compiled) (extras : List Regex.Compiled)
    (minLen : Nat) (maxLen : Option Nat) : Nat → Gen String
  | 0 => throw (GenError.genError "could not satisfy multiple regex patterns simultaneously")
  | attempts + 1 => do
    let cand ← genStringForRegex primary minLen maxLen
    if extras.all (Regex.isMatch · cand) then
      return cand
    else
      genStringForAllPatternsAux primary extras minLen maxLen attempts

/-- Synthesize a string satisfying `minLength`, `maxLength`, and all `pattern` constraints. -/
def genStringForObj (o : SchemaObj) (extraPats : List String := []) : Gen String := do
  let sz ← Gen.getSize
  let lo := o.minLength.getD 0
  let hiOpt := o.maxLength
  match hiOpt with
  | some hi =>
    if lo > hi then throw (GenError.genError "empty string length interval (minLength > maxLength)")
  | none => pure ()
  let allPatStrs :=
    (match o.pattern with | some p => [p] | none => []) ++ extraPats
  match allPatStrs with
  | [] =>
    let hi := match hiOpt with | some h => min h (lo + min sz 10) | none => lo + min sz 10
    if h : lo ≤ hi then
      let ⟨tag, _⟩ ← Gen.choose Nat 0 5 (by omega)
      if tag == 0 && lo > 0 then
        let extras : Array Char := #['a', 'é', 'λ', '中', '😀']
        genStringOfLen extras lo hi h
      else if tag ≤ 3 then
        genStringOfLen identChars lo hi h
      else
        genStringOfLen richAlphabet lo hi h
    else
      throw (GenError.genError "empty string length window")
  | p0 :: restPats =>
    let compiledAll ← (p0 :: restPats).mapM fun patStr =>
      match Regex.compile patStr with
      | .ok c => pure c
      | .error e => throw (GenError.genError s!"invalid regex pattern '{patStr}': {e}")
    match compiledAll with
    | [] => throw (GenError.genError "empty pattern list")
    | [c0] => genStringForRegex c0 lo hiOpt
    | c0 :: cs => genStringForAllPatternsAux c0 cs lo hiOpt 10

/-! ### 3. Lossless Conjunction IR (`MergedConstraints`), Scoping-Preserving Merge & `$ref` Resolution -/

/-- Intersect two JSON Schema `type` lists, respecting `integer ⊆ number`. -/
def intersectTypeLists (t1 t2 : List SimpleType) : List SimpleType :=
  let allows (ts : List SimpleType) (t : SimpleType) : Bool :=
    ts.any (· == t) || (t == .integer && ts.any (· == .number))
  allSimpleTypes.filter fun t => allows t1 t && allows t2 t

/-- Combine two optional schemas conjunctively (`allOf`). -/
def andSchemaOpt : Option Schema → Option Schema → Option Schema
  | none, s => s
  | s, none => s
  | some (.bool true), s => s
  | s, some (.bool true) => s
  | some (.bool false), _ => some (.bool false)
  | _, some (.bool false) => some (.bool false)
  | some s1, some s2 => some (.obj { allOf := some [s1, s2] })

/-- Intersect a fallback schema `extra?` into every property `(k, s)` of `props` that is NOT
covered by `coveredProps` or `coveredPats` (preserving JSON Schema `additionalProperties` scoping). -/
def scopePropertiesWithAddl (props : List (String × Schema)) (coveredProps : List (String × Schema))
    (coveredPats : List (String × Schema)) (addl? : Option Schema) : List (String × Schema) :=
  match addl? with
  | none | some (.bool true) => props
  | some addl =>
    props.map fun (k, s) =>
      let covered :=
        coveredProps.any (fun p => p.1 == k) ||
        coveredPats.any (fun p => Regex.test p.1 k)
      if covered then (k, s)
      else (k, (andSchemaOpt (some s) (some addl)).getD s)

/-- Intersect `otherItems?` into every `prefixItems[i]` at `i ≥ otherPrefLen` (preserving JSON
Schema `prefixItems` + `items` scoping). -/
def scopePrefixWithItems (pref : List Schema) (otherPrefLen : Nat) (otherItems? : Option Schema) :
    List Schema :=
  match otherItems? with
  | none | some (.bool true) => pref
  | some it =>
    pref.mapIdx fun i s =>
      if i ≥ otherPrefLen then (andSchemaOpt (some s) (some it)).getD s
      else s

/-- Merge two property maps conjunctively (shared keys get their subschemas combined via `allOf`). -/
def mergeSchemaAssoc (xs ys : List (String × Schema)) : List (String × Schema) :=
  let mergedXs := xs.map fun (k, s1) =>
    match ys.find? (fun p => p.1 == k) with
    | some (_, s2) => (k, (andSchemaOpt (some s1) (some s2)).getD s1)
    | none => (k, s1)
  let onlyYs := ys.filter fun (k, _) => !(xs.any fun p => p.1 == k)
  mergedXs ++ onlyYs

/-- Merge two `prefixItems` lists position-by-position conjunctively. -/
def mergePrefixLists : List Schema → List Schema → List Schema
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    ((andSchemaOpt (some x) (some y)).getD x) :: mergePrefixLists xs ys

/-- Lossless conjunction representation for flattened schemas: keeps base structural keywords
alongside lists of sibling `anyOf`, `oneOf`, `if`/`then`/`else`, `not`, `pattern`, `contains`,
per-object scoped `additionalProperties`, and `multipleOf` clauses so merging never silently drops
or cross-splices constraints. Tracks `incomplete` when `$ref`/`allOf` expansion hits fuel `0` or
fails to resolve so `not`-analysis never falsely treats unexpanded schemas as `{}`. -/
structure MergedConstraints where
  /-- Merged base `SchemaObj` keywords (types, bounds, properties, items, etc.). -/
  base : SchemaObj := {}
  /-- Set to `true` when merging detects an immediate contradiction (e.g. `.bool false`,
  conflicting `const`s, empty `type` intersection). -/
  unsat : Bool := false
  /-- Set to `true` when flattening stopped early at `fuel = 0` or encountered an unresolved `$ref`,
  preventing false-positive tautology/type-subtraction conclusions in `hasImpossibleNot` and
  `weightedEffectiveTypes`. -/
  incomplete : Bool := false
  /-- Target `EvalCtx` after following any external `$ref`/`$dynamicRef` or embedded `$id`. -/
  ctx? : Option EvalCtx := none
  /-- All accumulated `anyOf` branch lists. -/
  anyOfs : List (List Schema) := []
  /-- All accumulated `oneOf` branch lists. -/
  oneOfs : List (List Schema) := []
  /-- All accumulated `(if, then?, else?)` conditional triples (atomic, never cross-spliced!). -/
  conds : List (Schema × Option Schema × Option Schema) := []
  /-- All accumulated `not` subschemas. -/
  nots : List Schema := []
  /-- Extra regex `pattern` strings beyond `base.pattern`. -/
  extraPatterns : List String := []
  /-- Extra `multipleOf` divisors beyond `base.multipleOf`. -/
  extraMultiples : List Decimal := []
  /-- All accumulated `(containsSchema, minContains, maxContains?)` clauses. -/
  containsClauses : List (Schema × Nat × Option Nat) := []
  /-- Per-object scoped `additionalProperties` rules `(propNames, patRegexes, addlSchema)` so
  sibling `patternProperties` can never bypass another branch's `additionalProperties`. -/
  scopedAddlProps : List (List String × List String × Schema) := []
  deriving Inhabited

/-- Lift a single `SchemaObj` (with `ref`/`dynamicRef`/`allOf` already stripped) into
`MergedConstraints`. -/
def mergedOfSchemaObj (o : SchemaObj) (ctx? : Option EvalCtx := none)
    (incomplete : Bool := false) : MergedConstraints :=
  let anyOfs := match o.anyOf with | some bs => [bs] | none => []
  let oneOfs := match o.oneOf with | some bs => [bs] | none => []
  let conds := match o.«if» with | some c => [(c, o.«then», o.«else»)] | none => []
  let nots := match o.«not» with | some n => [n] | none => []
  let containsClauses :=
    match o.contains with
    | some cs => [(cs, o.minContains.getD 1, o.maxContains)]
    | none => []
  let scopedAddlProps :=
    match o.additionalProperties with
    | none | some (.bool true) => []
    | some addl =>
      [((o.properties.getD []).map Prod.fst, (o.patternProperties.getD []).map Prod.fst, addl)]
  let cleanBase : SchemaObj :=
    { o with
      ref := none, dynamicRef := none, allOf := none,
      anyOf := none, oneOf := none, «if» := none, «then» := none, «else» := none,
      «not» := none }
  { base := cleanBase, unsat := false, incomplete, ctx?, anyOfs, oneOfs, conds, nots,
    extraPatterns := [], extraMultiples := [], containsClauses, scopedAddlProps }

/-- Scoping-preserving conjunctive merge of two `SchemaObj`s (handling `prefixItems`+`items` and
`properties`/`patternProperties`+`additionalProperties` scoping accurately). -/
def mergeSchemaObjScoped (a b : SchemaObj) : SchemaObj × Bool :=
  let mergedTypes :=
    match a.«type», b.«type» with
    | none, t => t
    | t, none => t
    | some t1, some t2 => some (intersectTypeLists t1 t2)
  let typeUnsat := match mergedTypes with | some [] => true | _ => false
  let (mergedConst, constUnsat) :=
    match a.«const», b.«const» with
    | none, c => (c, false)
    | c, none => (c, false)
    | some c1, some c2 => if c1.eqvB c2 then (some c1, false) else (some c1, true)
  let mergedEnum :=
    match a.«enum», b.«enum» with
    | none, e => e
    | e, none => e
    | some e1, some e2 => some (e1.filter fun v => e2.any (v.eqvB ·))
  let enumUnsat := match mergedEnum with | some [] => true | _ => false
  let mergedMin :=
    match a.minimum, b.minimum with
    | none, m => m | m, none => m
    | some m1, some m2 => some (if m1.bleFast m2 then m2 else m1)
  let mergedExMin :=
    match a.exclusiveMinimum, b.exclusiveMinimum with
    | none, m => m | m, none => m
    | some m1, some m2 => some (if m1.bleFast m2 then m2 else m1)
  let mergedMax :=
    match a.maximum, b.maximum with
    | none, m => m | m, none => m
    | some m1, some m2 => some (if m1.bleFast m2 then m1 else m2)
  let mergedExMax :=
    match a.exclusiveMaximum, b.exclusiveMaximum with
    | none, m => m | m, none => m
    | some m1, some m2 => some (if m1.bleFast m2 then m1 else m2)
  let mergedMinLen :=
    match a.minLength, b.minLength with
    | none, n => n | n, none => n | some n1, some n2 => some (max n1 n2)
  let mergedMaxLen :=
    match a.maxLength, b.maxLength with
    | none, n => n | n, none => n | some n1, some n2 => some (min n1 n2)
  let mergedMinItems :=
    match a.minItems, b.minItems with
    | none, n => n | n, none => n | some n1, some n2 => some (max n1 n2)
  let mergedMaxItems :=
    match a.maxItems, b.maxItems with
    | none, n => n | n, none => n | some n1, some n2 => some (min n1 n2)
  let mergedMinProps :=
    match a.minProperties, b.minProperties with
    | none, n => n | n, none => n | some n1, some n2 => some (max n1 n2)
  let mergedMaxProps :=
    match a.maxProperties, b.maxProperties with
    | none, n => n | n, none => n | some n1, some n2 => some (min n1 n2)
  let mergedReq :=
    match a.required, b.required with
    | none, r => r | r, none => r | some r1, some r2 => some (dedupList (r1 ++ r2))
  -- Preserve `additionalProperties` scoping before merging `properties` & `patternProperties`!
  let aProps0 := a.properties.getD []
  let bProps0 := b.properties.getD []
  let aPats0 := a.patternProperties.getD []
  let bPats0 := b.patternProperties.getD []
  let aPropsScoped := scopePropertiesWithAddl aProps0 bProps0 bPats0 b.additionalProperties
  let bPropsScoped := scopePropertiesWithAddl bProps0 aProps0 aPats0 a.additionalProperties
  let mergedProps :=
    if a.properties.isNone && b.properties.isNone then none
    else some (mergeSchemaAssoc aPropsScoped bPropsScoped)
  let mergedPatProps :=
    match a.patternProperties, b.patternProperties with
    | none, p => p | p, none => p | some p1, some p2 => some (p1 ++ p2)
  let mergedDepReq :=
    match a.dependentRequired, b.dependentRequired with
    | none, d => d | d, none => d | some d1, some d2 => some (d1 ++ d2)
  let mergedDepSch :=
    match a.dependentSchemas, b.dependentSchemas with
    | none, d => d | d, none => d | some d1, some d2 => some (mergeSchemaAssoc d1 d2)
  -- Preserve `items` scoping before merging `prefixItems`!
  let aPref0 := a.prefixItems.getD []
  let bPref0 := b.prefixItems.getD []
  let aPrefScoped := scopePrefixWithItems aPref0 bPref0.length b.items
  let bPrefScoped := scopePrefixWithItems bPref0 aPref0.length a.items
  let mergedPrefix :=
    if a.prefixItems.isNone && b.prefixItems.isNone then none
    else some (mergePrefixLists aPrefScoped bPrefScoped)
  let mergedUnique :=
    match a.uniqueItems, b.uniqueItems with
    | some true, _ | _, some true => some true
    | some false, _ => some false
    | none, u => u
  let obj : SchemaObj := {
    «type» := mergedTypes
    «const» := mergedConst
    «enum» := mergedEnum
    minimum := mergedMin
    exclusiveMinimum := mergedExMin
    maximum := mergedMax
    exclusiveMaximum := mergedExMax
    multipleOf := a.multipleOf.orElse fun _ => b.multipleOf
    minLength := mergedMinLen
    maxLength := mergedMaxLen
    pattern := a.pattern.orElse fun _ => b.pattern
    minItems := mergedMinItems
    maxItems := mergedMaxItems
    uniqueItems := mergedUnique
    prefixItems := mergedPrefix
    items := andSchemaOpt a.items b.items
    contains := a.contains.orElse fun _ => b.contains
    minContains := if a.contains.isSome then a.minContains else b.minContains
    maxContains := if a.contains.isSome then a.maxContains else b.maxContains
    unevaluatedItems := andSchemaOpt a.unevaluatedItems b.unevaluatedItems
    minProperties := mergedMinProps
    maxProperties := mergedMaxProps
    required := mergedReq
    properties := mergedProps
    patternProperties := mergedPatProps
    additionalProperties := andSchemaOpt a.additionalProperties b.additionalProperties
    propertyNames := andSchemaOpt a.propertyNames b.propertyNames
    dependentRequired := mergedDepReq
    dependentSchemas := mergedDepSch
    unevaluatedProperties := andSchemaOpt a.unevaluatedProperties b.unevaluatedProperties
    defs := a.defs ++ b.defs
  }
  (obj, typeUnsat || constUnsat || enumUnsat)

/-- Conjunctively merge two `MergedConstraints` losslessly. -/
def mergeConstraints (a b : MergedConstraints) : MergedConstraints :=
  if a.unsat || b.unsat then { unsat := true }
  else
    let (baseObj, baseUnsat) := mergeSchemaObjScoped a.base b.base
    let extraPats :=
      a.extraPatterns ++ b.extraPatterns ++
      (match a.base.pattern, b.base.pattern with
      | some _, some p2 => [p2]
      | _, _ => [])
    let extraMults :=
      a.extraMultiples ++ b.extraMultiples ++
      (match a.base.multipleOf, b.base.multipleOf with
      | some _, some m2 => [m2]
      | _, _ => [])
    {
      base := baseObj
      unsat := baseUnsat
      incomplete := a.incomplete || b.incomplete
      ctx? := b.ctx?.orElse fun _ => a.ctx?
      anyOfs := a.anyOfs ++ b.anyOfs
      oneOfs := a.oneOfs ++ b.oneOfs
      conds := a.conds ++ b.conds
      nots := a.nots ++ b.nots
      extraPatterns := dedupList extraPats
      extraMultiples := extraMults
      containsClauses := a.containsClauses ++ b.containsClauses
      scopedAddlProps := a.scopedAddlProps ++ b.scopedAddlProps
    }

/-- Walk a JSON Pointer token list directly through a core `Schema` AST. -/
def resolveSchemaPointer : Schema → List String → Option Schema
  | s, [] => some s
  | .bool _, _ :: _ => none
  | .obj o, tok :: rest =>
    match tok, rest with
    | "$defs", name :: tail =>
      (o.defs.find? (fun p => p.1 == name)).bind fun (_, sub) => resolveSchemaPointer sub tail
    | "properties", name :: tail =>
      o.properties.bind fun ps =>
        (ps.find? (fun p => p.1 == name)).bind fun (_, sub) => resolveSchemaPointer sub tail
    | "patternProperties", pat :: tail =>
      o.patternProperties.bind fun ps =>
        (ps.find? (fun p => p.1 == pat)).bind fun (_, sub) => resolveSchemaPointer sub tail
    | "items", tail => o.items.bind (resolveSchemaPointer · tail)
    | "additionalProperties", tail => o.additionalProperties.bind (resolveSchemaPointer · tail)
    | "unevaluatedProperties", tail => o.unevaluatedProperties.bind (resolveSchemaPointer · tail)
    | "unevaluatedItems", tail => o.unevaluatedItems.bind (resolveSchemaPointer · tail)
    | "contains", tail => o.contains.bind (resolveSchemaPointer · tail)
    | "not", tail => o.«not».bind (resolveSchemaPointer · tail)
    | "if", tail => o.«if».bind (resolveSchemaPointer · tail)
    | "then", tail => o.«then».bind (resolveSchemaPointer · tail)
    | "else", tail => o.«else».bind (resolveSchemaPointer · tail)
    | "propertyNames", tail => o.propertyNames.bind (resolveSchemaPointer · tail)
    | "prefixItems", idxStr :: tail =>
      o.prefixItems.bind fun ps =>
        idxStr.toNat?.bind fun idx => (ps[idx]?).bind (resolveSchemaPointer · tail)
    | "allOf", idxStr :: tail =>
      o.allOf.bind fun ps =>
        idxStr.toNat?.bind fun idx => (ps[idx]?).bind (resolveSchemaPointer · tail)
    | "anyOf", idxStr :: tail =>
      o.anyOf.bind fun ps =>
        idxStr.toNat?.bind fun idx => (ps[idx]?).bind (resolveSchemaPointer · tail)
    | "oneOf", idxStr :: tail =>
      o.oneOf.bind fun ps =>
        idxStr.toNat?.bind fun idx => (ps[idx]?).bind (resolveSchemaPointer · tail)
    | "dependentSchemas", name :: tail =>
      o.dependentSchemas.bind fun ps =>
        (ps.find? (fun p => p.1 == name)).bind fun (_, sub) => resolveSchemaPointer sub tail
    | _, _ => none

/-- Resolve a local `$ref` (`"#"`, `"#/$defs/<name>"`, or percent-decoded `"#/<json-pointer>"`)
against `root`. -/
def resolveLocalSchemaRef (root : Schema) (refStr : String) : Option Schema :=
  match Registry.localRefLookup root refStr with
  | some s => some s
  | none =>
    if refStr.startsWith "#" then
      match JsonPointer.fromUriFragment refStr with
      | .ok ptr => resolveSchemaPointer root ptr.tokens
      | .error _ => none
    else none

/-- Resolve `$ref` or `$dynamicRef` using the full `Registry` & `EvalCtx` first, falling back to
`resolveLocalSchemaRef` when `reg` has no entry. -/
def resolveSchemaRefInCtx (reg : Registry) (ctx : EvalCtx) (root : Schema)
    (refStr : String) (isDynamic : Bool := false) : Option (Schema × EvalCtx) :=
  let fromReg :=
    if isDynamic then
      reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect refStr
    else
      reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr
  match fromReg with
  | some tgt =>
    let ctx' : EvalCtx := {
      ctx with
      baseUri := tgt.baseUri
      schemaPointer := tgt.pointer
      spec := tgt.spec
      dynamicScope := tgt.dynamicScope
    }
    some (tgt.schema, ctx')
  | none =>
    if !isDynamic then
      (resolveLocalSchemaRef root refStr).map (·, ctx)
    else none

/-- Update `EvalCtx` when entering a schema object with an embedded `$id`. -/
def ctxWithEmbeddedId (ctx : EvalCtx) (o : SchemaObj) : EvalCtx :=
  match o.id with
  | none => ctx
  | some idStr =>
    let newBase := Url.RFC3986.stripFragment (Url.RFC3986.resolve ctx.baseUri idStr)
    { ctx with baseUri := newBase, dynamicScope := ctx.dynamicScope.push newBase ctx.spec }

/-- Flatten `$ref`, `$dynamicRef`, and `allOf` subschemas into `MergedConstraints`, propagating
switched `EvalCtx`s across external `$ref` / embedded `$id` boundaries and marking `incomplete`
whenever expansion stops at `fuel = 0` or an unresolved reference. -/
def flattenConstraints (reg : Registry) (root : Schema) :
    Nat → EvalCtx → Schema → MergedConstraints
  | 0, ctx, .bool false => { unsat := true, ctx? := some ctx }
  | 0, ctx, .bool true => { ctx? := some ctx }
  | 0, ctx, .obj o =>
    let ctx' := ctxWithEmbeddedId ctx o
    let inc := o.ref.isSome || o.dynamicRef.isSome || o.allOf.isSome
    mergedOfSchemaObj o (some ctx') inc
  | _, ctx, .bool false => { unsat := true, ctx? := some ctx }
  | _, ctx, .bool true => { ctx? := some ctx }
  | fuel + 1, ctx, .obj o =>
    let ctx0 := ctxWithEmbeddedId ctx o
    let baseM := mergedOfSchemaObj o (some ctx0) false
    let afterRef :=
      match o.ref with
      | none => baseM
      | some r =>
        match resolveSchemaRefInCtx reg ctx0 root r false with
        | some (rs, ctx') => mergeConstraints baseM (flattenConstraints reg root fuel ctx' rs)
        | none => { baseM with incomplete := true }
    let afterDyn :=
      match o.dynamicRef with
      | none => afterRef
      | some dr =>
        match resolveSchemaRefInCtx reg ctx0 root dr true with
        | some (rs, ctx') => mergeConstraints afterRef (flattenConstraints reg root fuel ctx' rs)
        | none => { afterRef with incomplete := true }
    match o.allOf with
    | none => afterDyn
    | some subs =>
      subs.foldl (fun acc sub =>
        if acc.unsat then acc
        else mergeConstraints acc (flattenConstraints reg root fuel ctx0 sub)
      ) afterDyn

/-- Detect whether a `Schema` is unconditionally tautological (`.bool true` or empty `.obj {}`). -/
def isTriviallyTrueSchema : Schema → Bool
  | .bool true => true
  | .bool false => false
  | .obj o =>
    o.ref.isNone && o.dynamicRef.isNone && o.allOf.isNone && o.anyOf.isNone && o.oneOf.isNone &&
    o.«not».isNone && o.«if».isNone && o.«type».isNone && o.«const».isNone && o.«enum».isNone &&
    o.minimum.isNone && o.exclusiveMinimum.isNone && o.maximum.isNone && o.exclusiveMaximum.isNone &&
    o.multipleOf.isNone && o.minLength.isNone && o.maxLength.isNone && o.pattern.isNone &&
    o.minItems.isNone && o.maxItems.isNone && o.uniqueItems != some true &&
    o.prefixItems.isNone && o.items.isNone && o.contains.isNone && o.unevaluatedItems.isNone &&
    o.minProperties.isNone && o.maxProperties.isNone && o.required.isNone &&
    o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
    o.propertyNames.isNone && o.dependentRequired.isNone && o.dependentSchemas.isNone &&
    o.unevaluatedProperties.isNone

/-- If a `Schema` is a pure `type` constraint (only `«type»` set, no other validation keywords),
return its forbidden `SimpleType`s for `not`-subtraction. -/
def pureTypeOnly : Schema → Option (List SimpleType)
  | .bool _ => none
  | .obj o =>
    match o.«type» with
    | none => none
    | some ts =>
      let onlyType :=
        o.ref.isNone && o.dynamicRef.isNone && o.allOf.isNone && o.anyOf.isNone && o.oneOf.isNone &&
        o.«not».isNone && o.«if».isNone && o.«const».isNone && o.«enum».isNone &&
        o.minimum.isNone && o.exclusiveMinimum.isNone && o.maximum.isNone && o.exclusiveMaximum.isNone &&
        o.multipleOf.isNone && o.minLength.isNone && o.maxLength.isNone && o.pattern.isNone &&
        o.minItems.isNone && o.maxItems.isNone && o.uniqueItems != some true &&
        o.prefixItems.isNone && o.items.isNone && o.contains.isNone && o.unevaluatedItems.isNone &&
        o.minProperties.isNone && o.maxProperties.isNone && o.required.isNone &&
        o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
        o.propertyNames.isNone && o.dependentRequired.isNone && o.dependentSchemas.isNone &&
        o.unevaluatedProperties.isNone
      if onlyType then some ts else none

/-- Compute weighted candidate `SimpleType`s for `mc`, respecting explicit `type`, biasing toward
inferred keyword types (weight 4) while still keeping non-inferred types (weight 1) when `type` is
omitted, and subtracting pure `not: { type: ... }` constraints. -/
def weightedEffectiveTypes (reg : Registry) (ctx : EvalCtx) (root : Schema)
    (mc : MergedConstraints) : List (Nat × SimpleType) :=
  let o := mc.base
  let baseWeighted : List (Nat × SimpleType) :=
    match o.«type» with
    | some ts => (dedupList ts).map (1, ·)
    | none =>
      let hasNum := o.minimum.isSome || o.exclusiveMinimum.isSome ||
                    o.maximum.isSome || o.exclusiveMaximum.isSome ||
                    o.multipleOf.isSome || !mc.extraMultiples.isEmpty
      let hasStr := o.minLength.isSome || o.maxLength.isSome ||
                    o.pattern.isSome || !mc.extraPatterns.isEmpty
      let hasArr := o.minItems.isSome || o.maxItems.isSome || o.prefixItems.isSome ||
                    o.items.isSome || o.contains.isSome || !mc.containsClauses.isEmpty ||
                    o.uniqueItems == some true || o.unevaluatedItems.isSome
      let hasObj := o.minProperties.isSome || o.maxProperties.isSome || o.required.isSome ||
                    o.properties.isSome || o.patternProperties.isSome ||
                    o.additionalProperties.isSome || o.propertyNames.isSome ||
                    o.dependentRequired.isSome || o.dependentSchemas.isSome ||
                    o.unevaluatedProperties.isSome
      let inferred :=
        (if hasNum then [.integer, .number] else []) ++
        (if hasStr then [.string] else []) ++
        (if hasArr then [.array] else []) ++
        (if hasObj then [.object] else [])
      if inferred.isEmpty then
        allSimpleTypes.map (1, ·)
      else
        let rest := allSimpleTypes.filter fun t => !(inferred.any (· == t))
        (inferred.map (4, ·)) ++ (rest.map (1, ·))
  -- Collect forbidden pure-type exclusions from `mc.nots` (only when completely expanded!)
  let forbiddenTypes : List SimpleType :=
    mc.nots.foldl (fun acc ns =>
      match pureTypeOnly ns with
      | some ts => acc ++ ts
      | none =>
        let flat := flattenConstraints reg root 4 ctx ns
        if !flat.incomplete && !flat.unsat &&
           flat.anyOfs.isEmpty && flat.oneOfs.isEmpty && flat.conds.isEmpty && flat.nots.isEmpty &&
           flat.extraPatterns.isEmpty && flat.extraMultiples.isEmpty &&
           flat.containsClauses.isEmpty && flat.scopedAddlProps.isEmpty then
          match pureTypeOnly (.obj flat.base) with
          | some ts => acc ++ ts
          | none => acc
        else acc
    ) []
  baseWeighted.filter fun (_, t) =>
    !(forbiddenTypes.any (· == t)) &&
    !(t == .integer && forbiddenTypes.any (· == .number))

/-- Check if any `not` subschema in `mc.nots` is provably tautological (`not: true` / `not: {}`),
requiring complete expansion (`!fn.incomplete`) so deep `$ref`/`allOf` chains are never misclassified. -/
def hasImpossibleNot (reg : Registry) (ctx : EvalCtx) (root : Schema) (mc : MergedConstraints) :
    Bool :=
  mc.nots.any fun ns =>
    if isTriviallyTrueSchema ns then true
    else
      let fn := flattenConstraints reg root 4 ctx ns
      !fn.incomplete && !fn.unsat &&
        fn.anyOfs.isEmpty && fn.oneOfs.isEmpty && fn.conds.isEmpty && fn.nots.isEmpty &&
        fn.extraPatterns.isEmpty && fn.extraMultiples.isEmpty &&
        fn.containsClauses.isEmpty && fn.scopedAddlProps.isEmpty &&
        isTriviallyTrueSchema (.obj fn.base)

/-- Quick local check whether a `Value` satisfies a `Schema` using bounded `evalFuel` (used to
filter `const`/`enum`, `propertyNames`, and `not` candidates locally during synthesis). -/
def quickCheckSchema (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) : Bool :=
  match evalFuel reg 48 ctx s v with
  | .ok out => out.valid
  | .outOfFuel => true
  | .err _ => false

/-- Re-encode remaining `MergedConstraints` back into a `Schema` after popping a combinator,
preserving ALL remaining `anyOfs`, `oneOfs`, `conds`, `nots`, `extraPatterns`, `extraMultiples`,
`scopedAddlProps`, and `containsClauses`. -/
def mergedToSchema (mc : MergedConstraints) : Schema :=
  if mc.unsat then .bool false
  else
    let baseNoAddl : SchemaObj :=
      { mc.base with additionalProperties := none, contains := none, minContains := none, maxContains := none }
    let parts : List Schema :=
      [.obj baseNoAddl] ++
      (mc.anyOfs.map fun bs => .obj { anyOf := some bs }) ++
      (mc.oneOfs.map fun bs => .obj { oneOf := some bs }) ++
      (mc.conds.map fun (c, t?, e?) => .obj { «if» := some c, «then» := t?, «else» := e? }) ++
      (mc.nots.map fun n => .obj { «not» := some n }) ++
      (mc.extraPatterns.map fun p => .obj { pattern := some p }) ++
      (mc.extraMultiples.map fun m => .obj { multipleOf := some m }) ++
      (mc.containsClauses.map fun (cs, mn, mx) =>
        .obj { contains := some cs, minContains := some mn, maxContains := mx }) ++
      (mc.scopedAddlProps.map fun (pNames, pats, addl) =>
        .obj {
          properties := if pNames.isEmpty then none else some (pNames.map (·, .bool true))
          patternProperties := if pats.isEmpty then none else some (pats.map (·, .bool true))
          additionalProperties := some addl
        })
    match parts with
    | [s] => s
    | ss => .obj { allOf := some ss }

/-- Check whether `v` locally satisfies all constraints in `mc` (including `anyOfs`, `oneOfs`,
`conds`, `nots`, `containsClauses`, and `scopedAddlProps`). -/
def quickCheckMerged (reg : Registry) (ctx : EvalCtx) (mc : MergedConstraints) (v : Value) : Bool :=
  quickCheckSchema reg ctx (mergedToSchema mc) v

/-- Retry generator `g` up to `tries` times to avoid violating any `not` subschema in `nots`,
throwing `GenError` if all attempts fail so `Gen.backtrack` can explore other types/branches. -/
def genAvoidingNots (reg : Registry) (ctx : EvalCtx) (nots : List Schema) (g : Gen Value) :
    Nat → Gen Value
  | 0 => do
    let v ← g
    if nots.all fun ns => !(quickCheckSchema reg ctx ns v) then return v
    else throw (GenError.genError "generated value violated 'not' constraint")
  | tries + 1 => do
    let v ← g
    if nots.all fun ns => !(quickCheckSchema reg ctx ns v) then return v
    else genAvoidingNots reg ctx nots g tries

/-- Fixed-point iteration step for `closeDependentRequired`. -/
def closeDependentRequiredStep (deps : List (String × List String)) (acc : List String) :
    Nat → List String
  | 0 => acc
  | n + 1 =>
    let added := deps.foldl (fun cur (k, reqs) =>
      if cur.any (· == k) then dedupList (cur ++ reqs) else cur) acc
    if added.length == acc.length then acc else closeDependentRequiredStep deps added n

/-- Close a set of object keys under `dependentRequired` transitively. -/
def closeDependentRequired (deps : List (String × List String)) (keys : List String) :
    List String :=
  closeDependentRequiredStep deps (dedupList keys) (deps.length + 1)

/-- Compute the effective value schema for property key `k` inside an object schema `o`,
honoring per-object scoped `additionalProperties` rules so sibling `patternProperties` can never
bypass another branch's `additionalProperties`. -/
def schemaForKeyScoped (o : SchemaObj) (scopedAddl : List (List String × List String × Schema))
    (k : String) : Schema :=
  let fromProp : List Schema :=
    match o.properties with
    | some ps => match ps.find? (fun p => p.1 == k) with | some (_, s) => [s] | none => []
    | none => []
  let fromPat : List Schema :=
    match o.patternProperties with
    | some pps =>
      pps.filterMap fun (pat, sub) =>
        if Regex.test pat k then some sub else none
    | none => []
  let fromScoped : List Schema :=
    scopedAddl.filterMap fun (pNames, pats, addl) =>
      if pNames.any (· == k) || pats.any (Regex.test · k) then none
      else some addl
  let all := fromProp ++ fromPat ++ fromScoped
  if !all.isEmpty then
    match all with
    | [s] => s
    | ss => .obj { allOf := some ss }
  else
    match o.additionalProperties with
    | some s => s
    | none =>
      match o.unevaluatedProperties with
      | some s => s
      | none => .bool true

/-- Compute the effective value schema for property key `k` inside a single `SchemaObj`. -/
def schemaForKey (o : SchemaObj) (k : String) : Schema :=
  schemaForKeyScoped o [] k

/-- Compute the effective element schema at array index `idx` inside an array schema `o`. -/
def schemaForIndex (o : SchemaObj) (idx : Nat) : Schema :=
  let pref := o.prefixItems.getD []
  match pref[idx]? with
  | some s => s
  | none =>
    match o.items with
    | some s => s
    | none =>
      match o.unevaluatedItems with
      | some s => s
      | none => .bool true

/-! ### 4. Core Recursive Schema-Directed Synthesizer -/

/-- Generate a single key-value entry with depth-1 JSON value. -/
def genPropertyEntry : Gen (String × Value) := do
  let k ← genPropertyKey
  let v ← genValueFueled 1
  return (k, v)

/-- Generate a single `Value` matching a concrete `SimpleType` (without extra keyword bounds). -/
def genForSimpleType (t : SimpleType) : Gen Value := do
  match t with
  | .null => return .null
  | .boolean => return .bool (← Gen.chooseAny Bool)
  | .integer =>
    let sz ← Gen.getSize
    let b : Int := (max 10 (sz * 2) : Nat)
    have hb : -b ≤ b := by
      have h0 : (0 : Int) ≤ b := Int.natCast_nonneg _
      omega
    let ⟨m, _⟩ ← Gen.choose Int (-b) b hb
    return .num (Decimal.ofInt m)
  | .number => return .num (← genDecimal)
  | .string => return .str (← genJsonString)
  | .array =>
    let sz ← Gen.getSize
    let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 4) (by omega)
    let xs ← Gen.resize (· / 2) (genListOfLen (genValueFueled 1) len)
    return .arr xs
  | .object =>
    let sz ← Gen.getSize
    let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 4) (by omega)
    let pairs ← Gen.resize (· / 2) (genListOfLen genPropertyEntry len)
    return .obj (dedupAssoc pairs)

/-- Retry generating a subschema element until distinct from `acc` (when `uniq = true`),
throwing `GenError` if no distinct witness can be found. -/
def genDistinctElem (genSub : Schema → Gen Value) (effSchema : Schema) (uniq : Bool)
    (acc : List Value) : Nat → Gen Value
  | 0 => do
    let cand ← genSub effSchema
    if !uniq || !(acc.any (cand.eqvB ·)) then
      return cand
    else
      throw (GenError.genError "could not synthesize distinct array element")
  | tries + 1 => do
    let cand ← genSub effSchema
    if !uniq || !(acc.any (cand.eqvB ·)) then
      return cand
    else
      genDistinctElem genSub effSchema uniq acc tries

/-- Check whether `s1 ∧ s2` flattens cleanly without immediate unsatisfiability. -/
def schemasCompatible (reg : Registry) (ctx : EvalCtx) (root : Schema) (s1 s2 : Schema) : Bool :=
  let mc := flattenConstraints reg root 3 ctx (.obj { allOf := some [s1, s2] })
  !mc.unsat

/-- Per-slot constraint assignment for array synthesis: pairs each `contains` clause with its
assigned matching indices `slots` and optional `maxContains` cap. -/
abbrev ContainsPlan := List (Schema × List Nat × Option Nat)

/-- Compute the effective element schema at index `idx` given base `SchemaObj`, all active
`contains` slot plans (conjoining `cs` on assigned indices and `not: cs` on unassigned indices when
`maxContains` is set), and `postPrefixNeedsContains`. -/
def arraySlotSchema (o : SchemaObj) (plan : ContainsPlan) (postPrefixNeedsContains : Bool)
    (fallbackContains? : Option Schema) (idx : Nat) : Schema :=
  let prefLen := (o.prefixItems.getD []).length
  let baseS :=
    if postPrefixNeedsContains && idx ≥ prefLen then
      match fallbackContains? with
      | some cs => cs
      | none => schemaForIndex o idx
    else
      schemaForIndex o idx
  let extras : List Schema :=
    plan.filterMap fun (cs, slots, mx?) =>
      if slots.any (· == idx) then some cs
      else if mx?.isSome then some (.obj { «not» := some cs })
      else none
  match extras with
  | [] => baseS
  | es =>
    match baseS with
    | .bool true => match es with | [s] => s | ss => .obj { allOf := some ss }
    | _ => .obj { allOf := some (baseS :: es) }

/-- Generate `rem` array elements starting at index `idx`, honoring `prefixItems`, `items`,
`unevaluatedItems`, `uniqueItems`, and all `contains` (`minContains`/`maxContains`) clauses. -/
def genArrayElems (genSub : Schema → Gen Value) (o : SchemaObj) (uniq : Bool)
    (plan : ContainsPlan) (postPrefixNeedsContains : Bool) (fallbackContains? : Option Schema) :
    Nat → Nat → List Value → Gen (List Value)
  | 0, _, acc => return acc.reverse
  | rem + 1, idx, acc => do
    let effSchema := arraySlotSchema o plan postPrefixNeedsContains fallbackContains? idx
    let v ← genDistinctElem genSub effSchema uniq acc (if uniq then 10 else 0)
    genArrayElems genSub o uniq plan postPrefixNeedsContains fallbackContains?
      rem (idx + 1) (v :: acc)

/-- Check whether candidate key `k` is compatible with `propertyNames`, `schemaForKeyScoped`, and
`dependentSchemas` (rejecting keys whose property or dependent schema is unsatisfiable or has an
impossible `not`). -/
def keyAllowedForObj (reg : Registry) (ctx : EvalCtx) (root : Schema) (o : SchemaObj)
    (scopedAddl : List (List String × List String × Schema)) (k : String) : Bool :=
  let okPN := match o.propertyNames with
    | none => true
    | some pn => quickCheckSchema reg ctx pn (.str k)
  let valFlat := flattenConstraints reg root 3 ctx (schemaForKeyScoped o scopedAddl k)
  let okVal := !(valFlat.unsat || hasImpossibleNot reg ctx root valFlat)
  let okDep :=
    match o.dependentSchemas with
    | none => true
    | some dss =>
      dss.all fun (dk, dsub) =>
        if dk == k then
          let df := flattenConstraints reg root 3 ctx dsub
          !(df.unsat || hasImpossibleNot reg ctx root df)
        else true
  okPN && okVal && okDep

/-- Try synthesizing a fresh fallback key using `propertyNames` or `genPropertyKey`. -/
def tryFallbackObjectKey (reg : Registry) (ctx : EvalCtx) (root : Schema)
    (genSub : Schema → Gen Value) (o : SchemaObj)
    (scopedAddl : List (List String × List String × Schema)) : Gen (Option String) := do
  if let some pn := o.propertyNames then
    tryCatch (do
      match ← genSub (.obj { allOf := some [.obj { «type» := some [.string] }, pn] }) with
      | .str k =>
        if keyAllowedForObj reg ctx root o scopedAddl k then pure (some k) else pure none
      | _ => pure none)
      (fun _ => pure none)
  else
    let k ← genPropertyKey
    if keyAllowedForObj reg ctx root o scopedAddl k then pure (some k) else pure none

/-- Collect up to `targetCount` object property keys respecting `properties`, all `patternProperties`,
scoped `additionalProperties`, `propertyNames`, `dependentRequired`, `dependentSchemas`, and
`maxProperties` — without retry starvation when `properties` or `patternProperties` are exhausted
or blocked by `maxProperties`. -/
def genObjectKeys (reg : Registry) (ctx : EvalCtx) (root : Schema)
    (genSub : Schema → Gen Value) (o : SchemaObj)
    (scopedAddl : List (List String × List String × Schema)) (propKeys : List String)
    (depReqs : List (String × List String)) (addlFalse : Bool) (targetCount : Nat)
    (maxP? : Option Nat) : List String → Nat → Gen (List String)
  | cur, 0 => return cur
  | cur, tries + 1 => do
    if cur.length ≥ targetCount then
      return cur
    else
      -- Pre-filter `availProp` so keys blocked by `dependentRequired` + `maxProperties` never starve!
      let availProp := propKeys.filter fun k =>
        if cur.any (· == k) || !(keyAllowedForObj reg ctx root o scopedAddl k) then false
        else
          let closed := closeDependentRequired depReqs (cur ++ [k])
          let okClosed := closed.all (keyAllowedForObj reg ctx root o scopedAddl)
          let okMax : Bool := match maxP? with | some m => decide (closed.length ≤ m) | none => true
          okClosed && okMax
      let validPatProps : List (String × Schema) :=
        (o.patternProperties.getD []).filter fun (_, sub) =>
          let sf := flattenConstraints reg root 2 ctx sub
          !(sf.unsat || hasImpossibleNot reg ctx root sf)
      let newKey? : Option String ←
        if h : 0 < availProp.length then
          some <$> Gen.elements availProp h
        else if hpp : 0 < validPatProps.length then
          let (pat, _) ← Gen.elements validPatProps hpp
          let patCand? ←
            match Regex.compile pat with
            | .ok comp =>
              tryCatch (do
                let k ← genStringForRegex comp
                if !(cur.any (· == k)) && keyAllowedForObj reg ctx root o scopedAddl k then
                  pure (some k)
                else pure none)
                (fun _ => pure none)
            | .error _ => pure none
          match patCand? with
          | some k => pure (some k)
          | none =>
            -- Fall through to `propertyNames` / `genPropertyKey` when `!addlFalse` so single-key
            -- patterns like `^x_$` never starve `minProperties`!
            if !addlFalse then tryFallbackObjectKey reg ctx root genSub o scopedAddl
            else pure none
        else if addlFalse then
          return cur
        else
          tryFallbackObjectKey reg ctx root genSub o scopedAddl
      match newKey? with
      | none =>
        genObjectKeys reg ctx root genSub o scopedAddl propKeys depReqs addlFalse targetCount maxP? cur tries
      | some newKey =>
        if cur.any (· == newKey) then
          genObjectKeys reg ctx root genSub o scopedAddl propKeys depReqs addlFalse targetCount maxP? cur tries
        else
          let closed := closeDependentRequired depReqs (cur ++ [newKey])
          let okClosed := closed.all (keyAllowedForObj reg ctx root o scopedAddl)
          let okMax : Bool := match maxP? with | some m => decide (closed.length ≤ m) | none => true
          if okClosed && okMax then
            genObjectKeys reg ctx root genSub o scopedAddl propKeys depReqs addlFalse targetCount maxP? closed tries
          else
            genObjectKeys reg ctx root genSub o scopedAddl propKeys depReqs addlFalse targetCount maxP? cur tries

/-- Apply triggered `dependentSchemas` up to `steps` rounds into a full `MergedConstraints`
(preserving any triggered `anyOf`/`oneOf`/`if`/`not`/scoped `additionalProperties`, removing
already-applied triggers to avoid double-merging, and rejecting `.bool false` / impossible `not`). -/
def closeDependentSchemas (reg : Registry) (ctx : EvalCtx) (root : Schema) :
    Nat → MergedConstraints → List String → Option (MergedConstraints × List String)
  | 0, mc, keys => some (mc, keys)
  | steps + 1, mc, keys =>
    match mc.base.dependentSchemas with
    | none => some (mc, keys)
    | some dss =>
      let (triggered, remaining) := dss.partition fun (dk, _) => keys.any (· == dk)
      if triggered.isEmpty then
        some (mc, keys)
      else
        let baseNoTrig : MergedConstraints :=
          { mc with base := { mc.base with dependentSchemas := if remaining.isEmpty then none else some remaining } }
        let merged? := triggered.foldl (fun acc (_, dsub) =>
          match acc with
          | none => none
          | some curMc =>
            let fm := flattenConstraints reg root 4 ctx dsub
            if fm.unsat || hasImpossibleNot reg ctx root fm then none
            else
              let m := mergeConstraints curMc fm
              if m.unsat || hasImpossibleNot reg ctx root m then none else some m
        ) (some baseNoTrig)
        match merged? with
        | none => none
        | some mc' =>
          let newReq := mc'.base.required.getD []
          let newDepReqs := mc'.base.dependentRequired.getD []
          let keys' := closeDependentRequired newDepReqs (keys ++ newReq)
          closeDependentSchemas reg ctx root steps mc' keys'

/-- Generate values for each selected object key using its effective scoped property schema. -/
def genObjectFields (genSub : Schema → Gen Value) (effObj : SchemaObj)
    (scopedAddl : List (List String × List String × Schema)) :
    List String → Gen (List (String × Value))
  | [] => return []
  | k :: ks => do
    let sub := schemaForKeyScoped effObj scopedAddl k
    let v ← genSub sub
    let rest ← genObjectFields genSub effObj scopedAddl ks
    return (k, v) :: rest

/-- Generate a leaf `Value` for `mc` without further schema recursion (used at `fuel = 0`).
Throws `GenError` if unexpanded combinators remain, and enforces `mc.nots` locally so
`Gen.backtrack` can explore other branches cleanly. -/
def genLeafForMerged (reg : Registry) (ctx : EvalCtx) (root : Schema) (mc : MergedConstraints) :
    Gen Value := do
  if mc.unsat || hasImpossibleNot reg ctx root mc then
    throw (GenError.genError "unsatisfiable schema at leaf")
  if !mc.anyOfs.isEmpty || !mc.oneOfs.isEmpty || !mc.conds.isEmpty then
    throw (GenError.genError "out of fuel for combinator schema")
  let effCtx := mc.ctx?.getD ctx
  let o := mc.base
  if let some c := o.«const» then
    if quickCheckMerged reg effCtx mc c then return c
    else throw (GenError.genError "const incompatible with sibling constraints")
  if let some es := o.«enum» then
    let validEs := es.filter (quickCheckMerged reg effCtx mc)
    match validEs with
    | [] => throw (GenError.genError "no compatible enum value")
    | _ => return ← Gen.backtrack (validEs.map fun v => (1, pure v))
  let wTypes := weightedEffectiveTypes reg effCtx root mc
  if wTypes.isEmpty then
    throw (GenError.genError "empty effective type intersection")
  let genType (t : SimpleType) : Gen Value := do
    let rawGen : Gen Value :=
      match t with
      | .null => return .null
      | .boolean => return .bool (← Gen.chooseAny Bool)
      | .integer => return .num (← genNumberForObj o true mc.extraMultiples)
      | .number => return .num (← genNumberForObj o false mc.extraMultiples)
      | .string => return .str (← genStringForObj o mc.extraPatterns)
      | .array =>
        let minI := max (o.minItems.getD 0)
          (mc.containsClauses.foldl (fun acc (_, mn, _) => max acc mn) 0)
        if minI == 0 then return .arr []
        else throw (GenError.genError "out of fuel for non-empty array")
      | .object =>
        let req0 := o.required.getD []
        let minP := o.minProperties.getD 0
        if req0.isEmpty && minP == 0 then return .obj []
        else throw (GenError.genError "out of fuel for non-empty object")
    if mc.nots.isEmpty then rawGen
    else genAvoidingNots reg effCtx mc.nots rawGen 6
  Gen.backtrack (wTypes.map fun (w, t) => (w, genType t))

/-- Build a `ContainsPlan` assigning compatible array indices to every clause in `clauses`
(choosing `k ∈ [mn, min mx compat.length]` slots when `maxContains = some mx` and `mn` slots
otherwise). Returns `none` if any clause cannot find enough compatible slots. -/
def buildContainsPlan (reg : Registry) (ctx : EvalCtx) (root : Schema) (o : SchemaObj)
    (len : Nat) (postPrefixNeedsContains : Bool) (fallbackContains? : Option Schema) :
    List (Schema × Nat × Option Nat) → Option ContainsPlan
  | [] => some []
  | (cs, mn, mx?) :: rest =>
    match buildContainsPlan reg ctx root o len postPrefixNeedsContains fallbackContains? rest with
    | none => none
    | some restPlan =>
      let prefLen := (o.prefixItems.getD []).length
      let compat := (List.range len).filter fun idx =>
        let slotS :=
          if postPrefixNeedsContains && idx ≥ prefLen then
            match fallbackContains? with | some fc => fc | none => cs
          else schemaForIndex o idx
        schemasCompatible reg ctx root slotS cs
      match mx? with
      | some 0 => some ((cs, [], some 0) :: restPlan)
      | some mx =>
        if compat.length < mn then none
        else
          -- Prefer slots not already excluded by earlier clauses
          some ((cs, compat.take (min mx mn), some mx) :: restPlan)
      | none =>
        if compat.length < mn then none
        else some ((cs, compat.take mn, none) :: restPlan)

/-- Generate candidate `Value`s directed by a core `Schema` with full `Registry`/`EvalCtx`,
local root `root`, and strictly decreasing structural recursion `fuel`. -/
def genForSchemaAux (reg : Registry) (root : Schema) : Nat → EvalCtx → Schema → Gen Value
  | _, _, .bool false => throw (GenError.genError "unsatisfiable schema: false")
  | 0, _, .bool true => genPrimitiveValue
  | _ + 1, _, .bool true => genValueFueled 2
  | 0, ctx, s => do
    let mc := flattenConstraints reg root 4 ctx s
    genLeafForMerged reg ctx root mc
  | fuel + 1, ctx, s => do
    let mc := flattenConstraints reg root 6 ctx s
    let effCtx := mc.ctx?.getD ctx
    if mc.unsat || hasImpossibleNot reg effCtx root mc then
      throw (GenError.genError "unsatisfiable merged schema")
    let o := mc.base
    let genSub := genForSchemaAux reg root fuel effCtx
    -- 1. `const`: verify compatibility with ALL sibling constraints & combinators before returning
    if let some c := o.«const» then
      if quickCheckMerged reg effCtx mc c then return c
      else throw (GenError.genError "const incompatible with sibling constraints")
    -- 2. `enum`: backtrack over locally compatible enum entries
    if let some es := o.«enum» then
      let validEs := es.filter (quickCheckMerged reg effCtx mc)
      match validEs with
      | [] => throw (GenError.genError "no compatible enum value")
      | _ => return ← Gen.backtrack (validEs.map fun v => (1, pure v))
    -- 3. Pop ONE combinator at a time (never dropping sibling `anyOf`/`oneOf`/`if`!)
    match mc.anyOfs with
    | branches :: restAnyOf =>
      let restSchema := mergedToSchema { mc with anyOfs := restAnyOf }
      let cands := branches.map fun b =>
        (1, genSub (.obj { allOf := some [restSchema, b] }))
      Gen.backtrack cands
    | [] =>
      match mc.oneOfs with
      | branches :: restOneOf =>
        let restSchema := mergedToSchema { mc with oneOfs := restOneOf }
        let cands := branches.mapIdx fun i b =>
          -- Enforce `oneOf` exclusivity by conjoining `not` of sibling branches (for `≤ 8` branches)
          let siblingNots : List Schema :=
            if branches.length ≤ 8 then
              branches.mapIdx (fun j other => if i == j then none else some (Schema.obj { «not» := some other }))
                |>.filterMap (fun x => x)
            else []
          (1, genSub (.obj { allOf := some (restSchema :: b :: siblingNots) }))
        Gen.backtrack cands
      | [] =>
        match mc.conds with
        | (cond, t?, e?) :: restConds =>
          let restSchema := mergedToSchema { mc with conds := restConds }
          let thenBranch :=
            match t? with
            | some t => .obj { allOf := some [restSchema, cond, t] }
            | none => .obj { allOf := some [restSchema, cond] }
          let elseBranch :=
            match e? with
            | some e => .obj { allOf := some [restSchema, .obj { «not» := some cond }, e] }
            | none => .obj { allOf := some [restSchema, .obj { «not» := some cond }] }
          Gen.backtrack [(1, genSub thenBranch), (1, genSub elseBranch)]
        | [] =>
          -- 4. Type-directed synthesis over weighted allowed `SimpleType`s
          let wTypes := weightedEffectiveTypes reg effCtx root mc
          if wTypes.isEmpty then
            throw (GenError.genError "empty effective type intersection")
          let genForType (t : SimpleType) : Gen Value := do
            let rawGen : Gen Value :=
              match t with
              | .null => return .null
              | .boolean => return .bool (← Gen.chooseAny Bool)
              | .integer => return .num (← genNumberForObj o true mc.extraMultiples)
              | .number => return .num (← genNumberForObj o false mc.extraMultiples)
              | .string => return .str (← genStringForObj o mc.extraPatterns)
              | .array => do
                -- Check `minContains ≤ maxContains` across ALL `contains` clauses
                for (_, mn, mx?) in mc.containsClauses do
                  match mx? with
                  | some mx =>
                    if mn > mx then throw (GenError.genError "impossible minContains > maxContains")
                  | none => pure ()
                let pref := o.prefixItems.getD []
                let activeContains := mc.containsClauses.filter fun (_, _, mx?) => mx? != some 0
                let fallbackContains? := activeContains.head?.map Prod.fst
                let hasActiveContains := !activeContains.isEmpty
                -- `unevaluatedItems: false` allows post-prefix elements matching an active `contains`
                let postPrefixNeedsContains :=
                  o.items.isNone && o.unevaluatedItems == some (.bool false) && hasActiveContains
                let extraDisallowed :=
                  o.items == some (.bool false) ||
                  (o.items.isNone && o.unevaluatedItems == some (.bool false) && !hasActiveContains)
                -- Raise `minI` whenever incompatible `prefixItems` force post-prefix `contains` slots!
                let minFromContains :=
                  mc.containsClauses.foldl (fun acc (cs, mn, _) =>
                    if mn == 0 then acc
                    else
                      let prefCompat := (pref.filter fun ps => schemasCompatible reg effCtx root ps cs).length
                      let needLen :=
                        if prefCompat ≥ mn then mn
                        else pref.length + (mn - prefCompat)
                      max acc needLen
                  ) 0
                let minI := max (o.minItems.getD 0) minFromContains
                let baseMaxCap? : Option Nat :=
                  match o.maxItems, extraDisallowed with
                  | some m, true => some (min m pref.length)
                  | some m, false => some m
                  | none, true => some pref.length
                  | none, false => none
                -- If post-prefix elements must match `contains`, cap length by `pref.length + mx` too!
                let maxCapOpt : Option Nat :=
                  if postPrefixNeedsContains then
                    mc.containsClauses.foldl (fun acc (_, _, mx?) =>
                      match mx? with
                      | none => acc
                      | some mx =>
                        let cap := pref.length + mx
                        match acc with | some cur => some (min cur cap) | none => some cap
                    ) baseMaxCap?
                  else baseMaxCap?
                match maxCapOpt with
                | some hi =>
                  if minI > hi then throw (GenError.genError "empty array length bounds")
                | none => pure ()
                let extraSpan := if fuel == 0 then 0 else 3
                let hi :=
                  match maxCapOpt with
                  | some m => min m (minI + extraSpan)
                  | none => minI + extraSpan
                let len ←
                  if h : minI ≤ hi then
                    let ⟨n, _⟩ ← Gen.choose Nat minI hi h
                    pure n
                  else
                    throw (GenError.genError "empty array length window")
                let uniq := o.uniqueItems == some true
                let plan ←
                  match buildContainsPlan reg effCtx root o len postPrefixNeedsContains fallbackContains?
                      mc.containsClauses with
                  | some p => pure p
                  | none => throw (GenError.genError "insufficient compatible array slots for contains")
                let elems ← genArrayElems genSub o uniq plan postPrefixNeedsContains fallbackContains?
                  len 0 []
                return .arr elems
              | .object => do
                let req0 := o.required.getD []
                let depReqs := o.dependentRequired.getD []
                let baseKeys0 := closeDependentRequired depReqs req0
                -- Close any `dependentSchemas` already triggered by required keys
                let (mc1, baseKeys) ←
                  match closeDependentSchemas reg effCtx root 4 mc baseKeys0 with
                  | some res => pure res
                  | none => throw (GenError.genError "required keys trigger unsatisfiable dependentSchemas")
                -- If triggered `dependentSchemas` introduced combinators (`anyOf`/`oneOf`/`if`), re-dispatch!
                if (!mc1.anyOfs.isEmpty || !mc1.oneOfs.isEmpty || !mc1.conds.isEmpty) && fuel > 0 then
                  let mcLocked : MergedConstraints :=
                    { mc1 with base := { mc1.base with required := some baseKeys } }
                  return ← genSub (mergedToSchema mcLocked)
                let o1 := mc1.base
                if !(baseKeys.all (keyAllowedForObj reg effCtx root o1 mc1.scopedAddlProps)) then
                  throw (GenError.genError "required key violates propertyNames or forbidden schema")
                let minP := o1.minProperties.getD 0
                let maxP? := o1.maxProperties
                match maxP? with
                | some hi =>
                  if baseKeys.length > hi || minP > hi then
                    throw (GenError.genError "impossible object property count bounds")
                | none => pure ()
                let addlFalse :=
                  o1.additionalProperties == some (.bool false) ||
                  (mc1.scopedAddlProps.any fun (_, _, a) => match a with | .bool false => true | _ => false) ||
                  (o1.additionalProperties.isNone && o1.unevaluatedProperties == some (.bool false))
                let propKeys := (o1.properties.getD []).map Prod.fst
                let extraBudget := if fuel == 0 then 0 else 2
                let targetHi :=
                  let raw := max minP (baseKeys.length + extraBudget)
                  match maxP? with | some m => min m raw | none => raw
                let targetLo := max minP baseKeys.length
                let targetCount ←
                  if h : targetLo ≤ targetHi then
                    let ⟨n, _⟩ ← Gen.choose Nat targetLo targetHi h
                    pure n
                  else
                    pure baseKeys.length
                let depReqs1 := o1.dependentRequired.getD []
                let keys1 ← genObjectKeys reg effCtx root genSub o1 mc1.scopedAddlProps propKeys
                  depReqs1 addlFalse targetCount maxP? baseKeys (targetCount * 2 + 6)
                -- Final `dependentSchemas` fixed point on chosen keys
                let (effMc, finalKeys) ←
                  match closeDependentSchemas reg effCtx root 4 mc1 keys1 with
                  | some res => pure res
                  | none => throw (GenError.genError "selected keys trigger unsatisfiable dependentSchemas")
                if (!effMc.anyOfs.isEmpty || !effMc.oneOfs.isEmpty || !effMc.conds.isEmpty) && fuel > 0 then
                  let mcLocked : MergedConstraints :=
                    { effMc with base := { effMc.base with required := some finalKeys } }
                  return ← genSub (mergedToSchema mcLocked)
                let effObj := effMc.base
                if !(finalKeys.all (keyAllowedForObj reg effCtx root effObj effMc.scopedAddlProps)) then
                  throw (GenError.genError "dependentSchemas introduced disallowed key")
                let effMinP := effObj.minProperties.getD 0
                let effMaxP? := effObj.maxProperties
                if finalKeys.length < effMinP then
                  throw (GenError.genError "could not reach minProperties with allowed keys")
                match effMaxP? with
                | some hi =>
                  if finalKeys.length > hi then
                    throw (GenError.genError "dependentSchemas exceeded maxProperties")
                | none => pure ()
                let fields ← genObjectFields genSub effObj effMc.scopedAddlProps finalKeys
                return .obj (dedupAssoc fields)
            if mc.nots.isEmpty then rawGen
            else genAvoidingNots reg effCtx mc.nots rawGen 6
          Gen.backtrack (wTypes.map fun (w, t) => (w, genForType t))

/-! ### 5. Core `Schema` Serialization & Validated Entrypoints -/

mutual
/-- Serialize a core `Schema` AST back to a JSON `Value` (so `validatorFromCoreSchema` can crawl
`$id`, `$schema`, `$anchor`, `$dynamicAnchor`, and JSON Pointer targets via `Registry.prepareRoot`). -/
def coreSchemaToValue : Schema → Value
  | .bool b => .bool b
  | .obj o => coreSchemaObjToValue o

/-- Serialize a core `SchemaObj` back to a `Value.obj`. -/
def coreSchemaObjToValue : SchemaObj → Value
  | { id, schemaUri, anchor, dynamicAnchor, ref, dynamicRef, defs, vocabulary, comment,
      allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, maxContains, minContains,
      properties, patternProperties, additionalProperties, propertyNames,
      unevaluatedItems, unevaluatedProperties, «type», «enum», «const»,
      multipleOf, maximum, exclusiveMaximum, minimum, exclusiveMinimum,
      maxLength, minLength, pattern, maxItems, minItems, uniqueItems,
      maxProperties, minProperties, required, dependentRequired,
      format, contentEncoding, contentMediaType, contentSchema,
      title, description, default, deprecated, readOnly, writeOnly, examples, unknown } =>
    let opt {α : Type} (k : String) (f : α → Value) : Option α → List (String × Value)
      | none => []
      | some a => [(k, f a)]
    let natVal (n : Nat) : Value := .num (Decimal.ofInt (n : Int))
    let fields : List (String × Value) :=
      opt "$id" Value.str id ++
      opt "$schema" Value.str schemaUri ++
      opt "$anchor" Value.str anchor ++
      opt "$dynamicAnchor" Value.str dynamicAnchor ++
      opt "$ref" Value.str ref ++
      opt "$dynamicRef" Value.str dynamicRef ++
      (if defs.isEmpty then [] else [("$defs", .obj (coreSchemaAssocToValue defs))]) ++
      opt "$vocabulary" (fun vs => .obj (vs.map fun (k, b) => (k, .bool b))) vocabulary ++
      opt "$comment" Value.str comment ++
      (match allOf with | some ss => [("allOf", .arr (coreSchemaListToValue ss))] | none => []) ++
      (match anyOf with | some ss => [("anyOf", .arr (coreSchemaListToValue ss))] | none => []) ++
      (match oneOf with | some ss => [("oneOf", .arr (coreSchemaListToValue ss))] | none => []) ++
      (match «not» with | some s => [("not", coreSchemaToValue s)] | none => []) ++
      (match «if» with | some s => [("if", coreSchemaToValue s)] | none => []) ++
      (match «then» with | some s => [("then", coreSchemaToValue s)] | none => []) ++
      (match «else» with | some s => [("else", coreSchemaToValue s)] | none => []) ++
      (match dependentSchemas with | some ds => [("dependentSchemas", .obj (coreSchemaAssocToValue ds))] | none => []) ++
      (match prefixItems with | some ss => [("prefixItems", .arr (coreSchemaListToValue ss))] | none => []) ++
      (match items with | some s => [("items", coreSchemaToValue s)] | none => []) ++
      (match contains with | some s => [("contains", coreSchemaToValue s)] | none => []) ++
      opt "maxContains" natVal maxContains ++
      opt "minContains" natVal minContains ++
      (match properties with | some ps => [("properties", .obj (coreSchemaAssocToValue ps))] | none => []) ++
      (match patternProperties with | some ps => [("patternProperties", .obj (coreSchemaAssocToValue ps))] | none => []) ++
      (match additionalProperties with | some s => [("additionalProperties", coreSchemaToValue s)] | none => []) ++
      (match propertyNames with | some s => [("propertyNames", coreSchemaToValue s)] | none => []) ++
      (match unevaluatedItems with | some s => [("unevaluatedItems", coreSchemaToValue s)] | none => []) ++
      (match unevaluatedProperties with | some s => [("unevaluatedProperties", coreSchemaToValue s)] | none => []) ++
      opt "type" (fun ts =>
        match ts with
        | [t] => .str t.toString
        | _ => .arr (ts.map fun t => .str t.toString)) «type» ++
      opt "enum" Value.arr «enum» ++
      opt "const" (fun v => v) «const» ++
      opt "multipleOf" Value.num multipleOf ++
      opt "maximum" Value.num maximum ++
      opt "exclusiveMaximum" Value.num exclusiveMaximum ++
      opt "minimum" Value.num minimum ++
      opt "exclusiveMinimum" Value.num exclusiveMinimum ++
      opt "maxLength" natVal maxLength ++
      opt "minLength" natVal minLength ++
      opt "pattern" Value.str pattern ++
      opt "maxItems" natVal maxItems ++
      opt "minItems" natVal minItems ++
      opt "uniqueItems" Value.bool uniqueItems ++
      opt "maxProperties" natVal maxProperties ++
      opt "minProperties" natVal minProperties ++
      opt "required" (fun rs => .arr (rs.map Value.str)) required ++
      opt "dependentRequired" (fun dr =>
        .obj (dr.map fun (k, rs) => (k, .arr (rs.map Value.str)))) dependentRequired ++
      opt "format" Value.str format ++
      opt "contentEncoding" Value.str contentEncoding ++
      opt "contentMediaType" Value.str contentMediaType ++
      opt "contentSchema" (fun v => v) contentSchema ++
      opt "title" Value.str title ++
      opt "description" Value.str description ++
      opt "default" (fun v => v) default ++
      opt "deprecated" Value.bool deprecated ++
      opt "readOnly" Value.bool readOnly ++
      opt "writeOnly" Value.bool writeOnly ++
      opt "examples" Value.arr examples ++
      unknown
    .obj fields

/-- Serialize a list of core `Schema`s to `Value`s. -/
def coreSchemaListToValue : List Schema → List Value
  | [] => []
  | s :: ss => coreSchemaToValue s :: coreSchemaListToValue ss

/-- Serialize a keyed map of core `Schema`s to `Value` pairs. -/
def coreSchemaAssocToValue : List (String × Schema) → List (String × Value)
  | [] => []
  | (k, s) :: rest => (k, coreSchemaToValue s) :: coreSchemaAssocToValue rest
end

/-- Retry loop for `fromCompiledValidator`: synthesizes schema-directed candidates using the full
`Registry`/`EvalCtx` and accepts only values passing `cv.isValid v = .ok true`. -/
def fromCompiledValidatorLoop (cv : CompiledValidator) (reg : Registry) (ctx : EvalCtx)
    (root : Schema) : Nat → Gen Value
  | 0 => throw (GenError.genError "fromCompiledValidator: exhausted attempts to satisfy schema")
  | n + 1 => do
    let sz ← Gen.getSize
    let depth := min (sz / 8 + 3) 6
    let cand? ←
      tryCatch (some <$> genForSchemaAux reg root depth ctx root) (fun _ => pure none)
    match cand? with
    | some v =>
      match cv.isValid v with
      | .ok true => return v
      | _ => fromCompiledValidatorLoop cv reg ctx root n
    | none =>
      let v ← genValueFueled 2
      match cv.isValid v with
      | .ok true => return v
      | _ => fromCompiledValidatorLoop cv reg ctx root n

/-- Generate a JSON `Value` valid under a compiled `CompiledValidator` using schema-directed
synthesis (`genForSchemaAux`), short-circuiting `.bool false` immediately and validating every
candidate against `cv.isValid`. -/
def fromCompiledValidator (cv : CompiledValidator) (maxAttempts : Nat := 16) : Gen Value :=
  let val := cv.fallback
  match val.rootResource.schema with
  | .bool false => throw (GenError.genError "fromCompiledValidator: unsatisfiable schema 'false'")
  | root => fromCompiledValidatorLoop cv val.registry val.rootCtx root maxAttempts

/-- Construct a `Validator` from a core `Schema` AST by serializing via `coreSchemaToValue` and
crawling `$id`, `$schema`, `$anchor`, `$dynamicAnchor`, and embedded subresources via
`Registry.prepareRoot`. -/
def validatorFromCoreSchema (s : Schema) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas) (rootUri : String := "") : Validator :=
  let raw := coreSchemaToValue s
  match registry.prepareRoot rootUri spec raw with
  | some (reg', rootRes, scope) =>
    let ctx : EvalCtx :=
      { instanceLocation := JsonPointer.empty
        baseUri := rootRes.baseUri
        schemaPointer := JsonPointer.empty
        spec := rootRes.spec
        dynamicScope := scope }
    { registry := reg', rootResource := rootRes, rootCtx := ctx }
  | none =>
    let cleanUri := Url.RFC3986.stripFragment rootUri
    let rootRes : Resource :=
      { baseUri := cleanUri, spec := spec, contents := raw, schema := s,
        anchors := {}, dynamicAnchors := {} }
    let reg' : Registry := { resources := registry.resources.insert cleanUri rootRes }
    let ctx : EvalCtx :=
      { instanceLocation := JsonPointer.empty
        baseUri := cleanUri
        schemaPointer := JsonPointer.empty
        spec := spec
        dynamicScope := DynamicScope.singleton cleanUri spec }
    { registry := reg', rootResource := rootRes, rootCtx := ctx }

/-- Generate a JSON `Value` valid under core `Schema` (using `spec` and `registry`). -/
def fromCoreSchema (s : Schema) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas) (maxAttempts : Nat := 16) : Gen Value :=
  let val := validatorFromCoreSchema s spec registry
  fromCompiledValidator (CompiledValidator.fromValidator val) maxAttempts

/-- **`hypothesis-jsonschema`-style Draft 2020-12 generator**: synthesize a `Value` guaranteed
valid under `s : Draft202012.Schema`! -/
def fromSchema (s : Draft202012.Schema) (registry : Registry := Draft202012.defaultRegistry)
    (maxAttempts : Nat := 16) : Gen Value :=
  fromCompiledValidator (Draft202012.compile s registry) maxAttempts

/-- **`hypothesis-jsonschema`-style JSON Schema v1 generator**: synthesize a `Value` guaranteed
valid under `s : V1.Schema`! -/
def fromV1Schema (s : V1.Schema) (registry : Registry := V1.defaultRegistry)
    (maxAttempts : Nat := 16) : Gen Value :=
  fromCompiledValidator (V1.compile s registry) maxAttempts

/-- Retry loop for `fromSchemaJson`: synthesizes schema-directed candidates, serializes to
`Lean.Json` via `Value.toJson`, and retries until `cv.isValidJson j = .ok true`. -/
def fromSchemaJsonLoop (cv : CompiledValidator) (reg : Registry) (ctx : EvalCtx)
    (root : Schema) : Nat → Gen Lean.Json
  | 0 => throw (GenError.genError "fromSchemaJson: exhausted attempts to satisfy schema")
  | n + 1 => do
    let sz ← Gen.getSize
    let depth := min (sz / 8 + 3) 6
    let cand? ←
      tryCatch (some <$> genForSchemaAux reg root depth ctx root) (fun _ => pure none)
    match cand? with
    | some v =>
      let j := v.toJson
      match cv.isValidJson j with
      | .ok true => return j
      | _ => fromSchemaJsonLoop cv reg ctx root n
    | none =>
      let v ← genValueFueled 2
      let j := v.toJson
      match cv.isValidJson j with
      | .ok true => return j
      | _ => fromSchemaJsonLoop cv reg ctx root n

/-- Generate a well-formed `Lean.Json` valid under `s : Draft202012.Schema`, retrying up to
`maxAttempts` times and verifying `isValidJson` on every serialized candidate. -/
def fromSchemaJson (s : Draft202012.Schema) (registry : Registry := Draft202012.defaultRegistry)
    (maxAttempts : Nat := 16) : Gen Lean.Json :=
  let cv := Draft202012.compile s registry
  let val := cv.fallback
  match val.rootResource.schema with
  | .bool false => throw (GenError.genError "fromSchemaJson: unsatisfiable schema 'false'")
  | root => fromSchemaJsonLoop cv val.registry val.rootCtx root maxAttempts

/-! ### 6. Proof-Carrying Generation, `SampleableExt` & Validity-Preserving Shrinking -/

/-- Typeclass carrying a `Spec.Guarded reg ctx s` witness so `Plausible` can automatically
synthesize `Arbitrary`, `Shrinkable`, and `SampleableExt` for `ValidatedInstance reg ctx s`,
`{ v : Value // Draft202012.ValidatesClosed s v }`, and `{ v : Value // V1.ValidatesClosed s v }`! -/
class HasGuarded (reg : Registry) (ctx : EvalCtx) (s : Schema) where
  /-- Termination & guardedness certificate for `(reg, ctx, s)`. -/
  guarded : Spec.Guarded reg ctx s

/-- Retry loop for `fromSchemaCertified`: synthesizes schema-directed candidates and certifies
each with `cv.decide`. -/
def fromSchemaCertifiedLoop {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (cv : CertifiedCompiledValidator reg ctx s) : Nat → Gen (ValidatedInstance reg ctx s)
  | 0 => throw (GenError.genError "fromSchemaCertified: exhausted attempts to satisfy schema")
  | n + 1 => do
    let sz ← Gen.getSize
    let depth := min (sz / 8 + 3) 6
    let cand? ←
      tryCatch (some <$> genForSchemaAux reg s depth ctx s) (fun _ => pure none)
    match cand? with
    | some v =>
      match cv.decide v with
      | isTrue hv => return ⟨v, hv⟩
      | isFalse _ => fromSchemaCertifiedLoop cv n
    | none =>
      let v ← genValueFueled 2
      match cv.decide v with
      | isTrue hv => return ⟨v, hv⟩
      | isFalse _ => fromSchemaCertifiedLoop cv n

/-- Proof-carrying schema-directed generator: synthesizes a `Value` paired with a real Lean kernel
proof of `Spec.Validates reg ctx s v` using `CertifiedCompiledValidator.compile`! -/
def fromSchemaCertified (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (h : Spec.Guarded reg ctx s := by jsonschema_wf) (maxAttempts : Nat := 16) :
    Gen (ValidatedInstance reg ctx s) :=
  if s.structEq (.bool false) then
    throw (GenError.genError "fromSchemaCertified: unsatisfiable schema 'false'")
  else
    fromSchemaCertifiedLoop (CertifiedCompiledValidator.compile reg ctx s h) maxAttempts

/-- Proof-carrying generator for any guarded closed `Draft202012.Schema`! -/
def fromDraft202012Certified (s : Draft202012.Schema)
    (h : Spec.Guarded Registry.empty Draft202012.defaultCtx s.toCore := by jsonschema_wf)
    (maxAttempts : Nat := 16) :
    Gen { v : Value // Draft202012.ValidatesClosed s v } :=
  fromSchemaCertified Registry.empty Draft202012.defaultCtx s.toCore h maxAttempts

/-- Proof-carrying generator for any guarded recursive `Draft202012.Schema` (supporting `#` and
`#/$defs/<name>` recursion via `Draft202012.singletonRegistry`)! -/
def fromDraft202012CertifiedRec (s : Draft202012.Schema) (baseUri : String := "")
    (h : Spec.Guarded (Draft202012.singletonRegistry baseUri s) (Draft202012.singletonCtx baseUri) s.toCore := by jsonschema_wf)
    (maxAttempts : Nat := 16) :
    Gen (ValidatedInstance (Draft202012.singletonRegistry baseUri s) (Draft202012.singletonCtx baseUri) s.toCore) :=
  fromSchemaCertified (Draft202012.singletonRegistry baseUri s) (Draft202012.singletonCtx baseUri) s.toCore h maxAttempts

/-- Proof-carrying generator for any guarded closed `V1.Schema`! -/
def fromV1Certified (s : V1.Schema)
    (h : Spec.Guarded Registry.empty V1.defaultCtx s.toCore := by jsonschema_wf)
    (maxAttempts : Nat := 16) :
    Gen { v : Value // V1.ValidatesClosed s v } :=
  fromSchemaCertified Registry.empty V1.defaultCtx s.toCore h maxAttempts

/-- Proof-carrying generator for any guarded recursive `V1.Schema` (supporting `#` and
`#/$defs/<name>` recursion via `V1.singletonRegistry`)! -/
def fromV1CertifiedRec (s : V1.Schema) (baseUri : String := "")
    (h : Spec.Guarded (V1.singletonRegistry baseUri s) (V1.singletonCtx baseUri) s.toCore := by jsonschema_wf)
    (maxAttempts : Nat := 16) :
    Gen (ValidatedInstance (V1.singletonRegistry baseUri s) (V1.singletonCtx baseUri) s.toCore) :=
  fromSchemaCertified (V1.singletonRegistry baseUri s) (V1.singletonCtx baseUri) s.toCore h maxAttempts

/-- Schema-aware numeric step shrinks: when `s` specifies `multipleOf = m`, aligns `d` and `m`
to a common scale (`≤ 12`) and offers both a halved-multiple step (for `O(log k)` minimization on
large multiples) and a single `±m` step toward `0` (strictly decreasing `|d|`). -/
def schemaAwareExtraShrinks (s : Schema) (v : Value) : List Value :=
  match s, v with
  | .obj o, .num d =>
    match o.multipleOf with
    | some m0 =>
      let m := m0.normalize
      let dn := d.normalize
      let sc := max dn.scale m.scale
      if m.mantissa > 0 && sc ≤ 12 then
        let dm : Int := dn.mantissa * Decimal.pow10 (sc - dn.scale)
        let mm : Int := m.mantissa * Decimal.pow10 (sc - m.scale)
        if dm ≥ mm then
          let step1 := (Decimal.mk (dm - mm) sc).normalize
          let halfStep :=
            if dm ≥ mm * 2 then
              let q := dm / mm
              [(Decimal.mk ((q / 2) * mm) sc).normalize]
            else []
          (halfStep ++ [step1]).map Value.num
        else if dm ≤ -mm then
          let step1 := (Decimal.mk (dm + mm) sc).normalize
          let halfStep :=
            if dm ≤ -(mm * 2) then
              let q := (-dm) / mm
              [(Decimal.mk (-((q / 2) * mm)) sc).normalize]
            else []
          (halfStep ++ [step1]).map Value.num
        else []
      else []
    | none => []
  | _, _ => []

instance instReprValidatedInstance {reg : Registry} {ctx : EvalCtx} {s : Schema} :
    Repr (ValidatedInstance reg ctx s) where
  reprPrec x p := reprPrec x.val p

instance instReprDraft202012ValidatesClosed {s : Draft202012.Schema} :
    Repr { v : Value // Draft202012.ValidatesClosed s v } where
  reprPrec x p := reprPrec x.val p

instance instReprV1ValidatesClosed {s : V1.Schema} :
    Repr { v : Value // V1.ValidatesClosed s v } where
  reprPrec x p := reprPrec x.val p

instance instArbitraryValidatedInstance {reg : Registry} {ctx : EvalCtx} {s : Schema}
    [hg : HasGuarded reg ctx s] : Arbitrary (ValidatedInstance reg ctx s) where
  arbitrary := fromSchemaCertified reg ctx s hg.guarded

instance instArbitraryDraft202012ValidatesClosed {s : Draft202012.Schema}
    [hg : HasGuarded Registry.empty Draft202012.defaultCtx s.toCore] :
    Arbitrary { v : Value // Draft202012.ValidatesClosed s v } where
  arbitrary := fromDraft202012Certified s hg.guarded

instance instArbitraryV1ValidatesClosed {s : V1.Schema}
    [hg : HasGuarded Registry.empty V1.defaultCtx s.toCore] :
    Arbitrary { v : Value // V1.ValidatesClosed s v } where
  arbitrary := fromV1Certified s hg.guarded

/-- Validity-preserving shrinker on `ValidatedInstance reg ctx s` (high priority to take
precedence over generic `Plausible.Subtype.shrinkable`, hoisting `CertifiedCompiledValidator.compile`
once per instance rather than per shrink call, with `multipleOf`-aware numeric steps). -/
instance (priority := high) instShrinkableValidatedInstance {reg : Registry} {ctx : EvalCtx}
    {s : Schema} [hg : HasGuarded reg ctx s] : Shrinkable (ValidatedInstance reg ctx s) :=
  let cv := CertifiedCompiledValidator.compile reg ctx s hg.guarded
  { shrink := fun x =>
      let cands := schemaAwareExtraShrinks s x.val ++ Shrinkable.shrink x.val
      cands.filterMap fun v' =>
        match cv.decide v' with
        | isTrue hv' => some ⟨v', hv'⟩
        | isFalse _ => none }

instance (priority := high) instShrinkableDraft202012ValidatesClosed {s : Draft202012.Schema}
    [hg : HasGuarded Registry.empty Draft202012.defaultCtx s.toCore] :
    Shrinkable { v : Value // Draft202012.ValidatesClosed s v } :=
  @instShrinkableValidatedInstance Registry.empty Draft202012.defaultCtx s.toCore hg

instance (priority := high) instShrinkableV1ValidatesClosed {s : V1.Schema}
    [hg : HasGuarded Registry.empty V1.defaultCtx s.toCore] :
    Shrinkable { v : Value // V1.ValidatesClosed s v } :=
  @instShrinkableValidatedInstance Registry.empty V1.defaultCtx s.toCore hg

instance instPrintablePropValidates {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value} :
    PrintableProp (Spec.Validates reg ctx s v) where
  printProp := s!"Validates schema ({repr v})"

instance instPrintablePropDraft202012ValidatesClosed {s : Draft202012.Schema} {v : Value} :
    PrintableProp (Draft202012.ValidatesClosed s v) where
  printProp := s!"Draft202012.ValidatesClosed ({repr v})"

instance instPrintablePropV1ValidatesClosed {s : V1.Schema} {v : Value} :
    PrintableProp (V1.ValidatesClosed s v) where
  printProp := s!"V1.ValidatesClosed ({repr v})"

/-- Unlocks `Plausible`'s `subtypeVarTestable` directly for `∀ v : Value, Validates reg ctx s v → P v`! -/
instance instSampleableExtValidatedInstance {reg : Registry} {ctx : EvalCtx} {s : Schema}
    [HasGuarded reg ctx s] : SampleableExt (ValidatedInstance reg ctx s) :=
  SampleableExt.selfContained

/-- Unlocks `Plausible`'s `subtypeVarTestable` directly for
`∀ v : Value, Draft202012.ValidatesClosed s v → P v`! -/
instance instSampleableExtDraft202012ValidatesClosed {s : Draft202012.Schema}
    [hg : HasGuarded Registry.empty Draft202012.defaultCtx s.toCore] :
    SampleableExt { v : Value // Draft202012.ValidatesClosed s v } :=
  @instSampleableExtValidatedInstance Registry.empty Draft202012.defaultCtx s.toCore hg

/-- Unlocks `Plausible`'s `subtypeVarTestable` directly for
`∀ v : Value, V1.ValidatesClosed s v → P v`! -/
instance instSampleableExtV1ValidatesClosed {s : V1.Schema}
    [hg : HasGuarded Registry.empty V1.defaultCtx s.toCore] :
    SampleableExt { v : Value // V1.ValidatesClosed s v } :=
  @instSampleableExtValidatedInstance Registry.empty V1.defaultCtx s.toCore hg

/-! ### 7. Formal Soundness Theorems for Schema-Directed Generators -/

/-- Support predicate: value `a` can be produced by running generator `g` at some size and PRNG state. -/
def GenProduces {α : Type} (g : Gen α) (a : α) : Prop :=
  ∃ (sz : Nat) (st st' : ULift StdGen),
    ReaderT.run (StateT.run g st) ⟨sz⟩ = Except.ok (a, st')

/-- Exact integer arithmetic lemma: `a * floorDivInt b a ≤ b` for `0 < a`. -/
theorem mul_floorDivInt_le (b a : Int) (ha : 0 < a) :
    a * floorDivInt b a ≤ b := by
  unfold floorDivInt
  have heq : Int.fdiv b a = b / a := Int.fdiv_eq_ediv_of_nonneg b (by omega)
  rw [heq]
  have hdiv := Int.mul_ediv_add_emod b a
  have hmod : 0 ≤ b % a := Int.emod_nonneg b (by omega)
  omega

/-- Exact integer arithmetic lemma: `b ≤ a * ceilDivInt b a` for `0 < a`. -/
theorem le_mul_ceilDivInt (b a : Int) (ha : 0 < a) :
    b ≤ a * ceilDivInt b a := by
  unfold ceilDivInt
  have h := mul_floorDivInt_le (-b) a ha
  unfold floorDivInt at h
  have hmul : a * -Int.fdiv (-b) a = -(a * Int.fdiv (-b) a) := Int.mul_neg a _
  omega

/-- **Exact Constructive Soundness of `lowerIndexBound`**: for any positive grid step
`stepNum / 10^stepScale` (`stepDen = 10^stepScale`) and any integer multiplier
`k ≥ lowerIndexBound stepNum stepDen d strict`, the synthesized decimal
`x = Decimal.mk (k * stepNum) stepScale` mathematically satisfies `d ≤ x` (and `d < x` when
`strict = true`)! -/
theorem lowerIndexBound_sound (stepNum stepScale : Nat) (hstep : 0 < stepNum)
    (d : Decimal) (strict : Bool) (k : Int)
    (hk : lowerIndexBound stepNum (Decimal.pow10 stepScale).natAbs d strict ≤ k) :
    let x := Decimal.mk (k * (stepNum : Int)) stepScale
    if strict then d.lt x else d.le x := by
  dsimp only
  have hp1 : 0 < Decimal.pow10 d.scale := Decimal.pow10_pos d.scale
  have hp2 : 0 < Decimal.pow10 stepScale := Decimal.pow10_pos stepScale
  have hden : ((Decimal.pow10 stepScale).natAbs : Int) = Decimal.pow10 stepScale :=
    Int.natAbs_of_nonneg (by omega)
  have ha : 0 < (stepNum : Int) * Decimal.pow10 d.scale := Int.mul_pos (by omega) hp1
  have hceil := le_mul_ceilDivInt
    (if strict then d.mantissa * Decimal.pow10 stepScale + 1 else d.mantissa * Decimal.pow10 stepScale)
    ((stepNum : Int) * Decimal.pow10 d.scale) ha
  have hlb : lowerIndexBound stepNum (Decimal.pow10 stepScale).natAbs d strict =
      ceilDivInt
        (if strict then d.mantissa * Decimal.pow10 stepScale + 1 else d.mantissa * Decimal.pow10 stepScale)
        ((stepNum : Int) * Decimal.pow10 d.scale) := by
    simp only [lowerIndexBound, hden]
  rw [hlb] at hk
  have hmul_le : ((stepNum : Int) * Decimal.pow10 d.scale) *
      ceilDivInt
        (if strict then d.mantissa * Decimal.pow10 stepScale + 1 else d.mantissa * Decimal.pow10 stepScale)
        ((stepNum : Int) * Decimal.pow10 d.scale) ≤
      ((stepNum : Int) * Decimal.pow10 d.scale) * k :=
    Int.mul_le_mul_of_nonneg_left hk (by omega)
  have hrearr : ((stepNum : Int) * Decimal.pow10 d.scale) * k =
      (k * (stepNum : Int)) * Decimal.pow10 d.scale := by
    rw [Int.mul_comm ((stepNum : Int) * Decimal.pow10 d.scale) k, Int.mul_assoc]
  cases strict with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Decimal.le] at hceil hmul_le ⊢
    omega
  | true =>
    simp only [↓reduceIte, Decimal.lt] at hceil hmul_le ⊢
    omega

/-- **Exact Constructive Soundness of `upperIndexBound`**: for any positive grid step
`stepNum / 10^stepScale` and any integer multiplier `k ≤ upperIndexBound stepNum stepDen d strict`,
the synthesized decimal `x = Decimal.mk (k * stepNum) stepScale` mathematically satisfies
`x ≤ d` (and `x < d` when `strict = true`)! -/
theorem upperIndexBound_sound (stepNum stepScale : Nat) (hstep : 0 < stepNum)
    (d : Decimal) (strict : Bool) (k : Int)
    (hk : k ≤ upperIndexBound stepNum (Decimal.pow10 stepScale).natAbs d strict) :
    let x := Decimal.mk (k * (stepNum : Int)) stepScale
    if strict then x.lt d else x.le d := by
  dsimp only
  have hp1 : 0 < Decimal.pow10 d.scale := Decimal.pow10_pos d.scale
  have hp2 : 0 < Decimal.pow10 stepScale := Decimal.pow10_pos stepScale
  have hden : ((Decimal.pow10 stepScale).natAbs : Int) = Decimal.pow10 stepScale :=
    Int.natAbs_of_nonneg (by omega)
  have ha : 0 < (stepNum : Int) * Decimal.pow10 d.scale := Int.mul_pos (by omega) hp1
  have hfl := mul_floorDivInt_le
    (if strict then d.mantissa * Decimal.pow10 stepScale - 1 else d.mantissa * Decimal.pow10 stepScale)
    ((stepNum : Int) * Decimal.pow10 d.scale) ha
  have hub : upperIndexBound stepNum (Decimal.pow10 stepScale).natAbs d strict =
      floorDivInt
        (if strict then d.mantissa * Decimal.pow10 stepScale - 1 else d.mantissa * Decimal.pow10 stepScale)
        ((stepNum : Int) * Decimal.pow10 d.scale) := by
    simp only [upperIndexBound, hden]
  rw [hub] at hk
  have hmul_le : ((stepNum : Int) * Decimal.pow10 d.scale) * k ≤
      ((stepNum : Int) * Decimal.pow10 d.scale) *
      floorDivInt
        (if strict then d.mantissa * Decimal.pow10 stepScale - 1 else d.mantissa * Decimal.pow10 stepScale)
        ((stepNum : Int) * Decimal.pow10 d.scale) :=
    Int.mul_le_mul_of_nonneg_left hk (by omega)
  have hrearr : ((stepNum : Int) * Decimal.pow10 d.scale) * k =
      (k * (stepNum : Int)) * Decimal.pow10 d.scale := by
    rw [Int.mul_comm ((stepNum : Int) * Decimal.pow10 d.scale) k, Int.mul_assoc]
  cases strict with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Decimal.le] at hfl hmul_le ⊢
    omega
  | true =>
    simp only [↓reduceIte, Decimal.lt] at hfl hmul_le ⊢
    omega

/-- **Constructive Unfiltered Soundness of `genStringOfLen`**: every string produced by
`genStringOfLen chars lo hi h` has exact length in `[lo, hi]` with ZERO post-filtering! -/
theorem genStringOfLen_sound (chars : Array Char) (lo hi : Nat) (h : lo ≤ hi) (s : String)
    (hgen : GenProduces (genStringOfLen chars lo hi h) s) :
    lo ≤ s.length ∧ s.length ≤ hi := by
  have haux : ∀ (n : Nat) (acc : List Char) (sz : Nat) (st st' : ULift StdGen),
      ReaderT.run (StateT.run (genStringOfLenAux chars acc n) st) ⟨sz⟩ = Except.ok (s, st') →
      s.length = acc.length + n := by
    intro n
    induction n with
    | zero =>
      intro acc sz st st' hrun
      simp only [genStringOfLenAux, pure, StateT.pure, ReaderT.pure, Except.pure,
        StateT.run, ReaderT.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, _⟩
      simp
    | succ n ih =>
      intro acc sz st st' hrun
      simp only [genStringOfLenAux, bind, StateT.bind, ReaderT.bind, Except.bind,
        StateT.run, ReaderT.run] at hrun
      cases hc : genCharFrom chars st ⟨sz⟩ with
      | error _ => simp [hc] at hrun
      | ok res =>
        rcases res with ⟨c, st1⟩
        simp only [hc] at hrun
        have hlen := ih (c :: acc) sz st1 st' hrun
        simp only [List.length_cons] at hlen
        omega
  rcases hgen with ⟨sz, st, st', hrun⟩
  simp only [genStringOfLen, bind, StateT.bind, ReaderT.bind, Except.bind,
    StateT.run, ReaderT.run] at hrun
  cases hl : Gen.choose Nat lo hi h st ⟨sz⟩ with
  | error _ => simp [hl] at hrun
  | ok res =>
    rcases res with ⟨⟨len, hlo, hhi⟩, st1⟩
    simp only [hl] at hrun
    have hlen := haux len [] sz st1 st' hrun
    simp only [List.length_nil, Nat.zero_add] at hlen
    omega

/-- **Formal Soundness of `genStringForRegex`**: every string in the support of
`genStringForRegex r minLen maxLen` matches compiled regex `r` AND satisfies `minLen`/`maxLen`! -/
theorem genStringForRegex_sound (r : Regex.Compiled) (minLen : Nat) (maxLen : Option Nat)
    (s : String) (hgen : GenProduces (genStringForRegex r minLen maxLen) s) :
    Regex.isMatch r s = true ∧ minLen ≤ s.length ∧
      (∀ hi, maxLen = some hi → s.length ≤ hi) := by
  have haux : ∀ (attempts : Nat) (sz : Nat) (st st' : ULift StdGen),
      ReaderT.run (StateT.run (genStringForRegexAux r minLen maxLen attempts) st) ⟨sz⟩ =
        Except.ok (s, st') →
      checkStrLen minLen maxLen s = true ∧ Regex.isMatch r s = true := by
    intro attempts
    induction attempts with
    | zero =>
      intro sz st st' hrun
      simp only [genStringForRegexAux, StateT.run, ReaderT.run,
        throw, throwThe, MonadExceptOf.throw] at hrun
      cases hrun
    | succ a ih =>
      intro sz st st' hrun
      simp only [genStringForRegexAux, bind, StateT.bind, ReaderT.bind, Except.bind,
        StateT.run, ReaderT.run] at hrun
      cases hb : genStringForPattern (regexRepBudget minLen maxLen a) r.pattern st ⟨sz⟩ with
      | error _ => simp [hb] at hrun
      | ok res1 =>
        rcases res1 with ⟨base, st1⟩
        simp only [hb] at hrun
        cases hc : padRegexCandidate r minLen maxLen base st1 ⟨sz⟩ with
        | error _ => simp [hc] at hrun
        | ok res2 =>
          rcases res2 with ⟨cand, st2⟩
          simp only [hc] at hrun
          cases hok : (checkStrLen minLen maxLen cand && Regex.isMatch r cand) with
          | true =>
            simp only [hok, ↓reduceIte, pure, StateT.pure, ReaderT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hrun
            rcases hrun with ⟨rfl, _⟩
            exact Bool.and_eq_true_iff.mp hok
          | false =>
            simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun
            exact ih sz st2 st' hrun
  rcases hgen with ⟨sz, st, st', hrun⟩
  have ⟨hlen, hmatch⟩ := haux 20 sz st st' hrun
  refine ⟨hmatch, ?_, ?_⟩
  · simp only [checkStrLen, Bool.and_eq_true, decide_eq_true_eq] at hlen
    exact hlen.1
  · intro hi hhi
    simp only [checkStrLen, hhi, Bool.and_eq_true, decide_eq_true_eq] at hlen
    exact hlen.2

/-- **Formal Soundness of `fromCompiledValidator`**: every `Value` produced by
`fromCompiledValidator (CompiledValidator.fromValidator val)` provably satisfies `Spec.Validates`! -/
theorem fromCompiledValidator_sound (val : Validator) (maxAttempts : Nat) (v : Value)
    (hgen : GenProduces (fromCompiledValidator (CompiledValidator.fromValidator val) maxAttempts) v) :
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v := by
  let cv := CompiledValidator.fromValidator val
  have hloop : ∀ (n : Nat) (sz : Nat) (st st' : ULift StdGen),
      ReaderT.run (StateT.run (fromCompiledValidatorLoop cv val.registry val.rootCtx val.rootResource.schema n) st) ⟨sz⟩ =
        Except.ok (v, st') →
      cv.isValid v = .ok true := by
    intro n
    induction n with
    | zero =>
      intro sz st st' hrun
      simp only [fromCompiledValidatorLoop, StateT.run, ReaderT.run,
        throw, throwThe, MonadExceptOf.throw] at hrun
      cases hrun
    | succ n ih =>
      intro sz st st' hrun
      simp only [fromCompiledValidatorLoop, bind, StateT.bind, ReaderT.bind, Except.bind,
        StateT.run, ReaderT.run] at hrun
      cases hsz : Gen.getSize st ⟨sz⟩ with
      | error e => simp [hsz] at hrun
      | ok res0 =>
        rcases res0 with ⟨sz', st0⟩
        simp only [hsz] at hrun
        cases htry : (tryCatch (some <$> genForSchemaAux val.registry val.rootResource.schema (min (sz' / 8 + 3) 6) val.rootCtx val.rootResource.schema)
            (fun _ => pure none)) st0 ⟨sz⟩ with
        | error e => simp [htry] at hrun
        | ok res =>
          rcases res with ⟨cand?, st1⟩
          simp only [htry] at hrun
          cases cand? with
          | some c =>
            simp only at hrun
            cases hok : cv.isValid c with
            | error e =>
              simp only [hok] at hrun
              exact ih sz st1 st' hrun
            | ok b =>
              cases b with
              | true =>
                simp only [hok, pure, StateT.pure, ReaderT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, _⟩
                exact hok
              | false =>
                simp only [hok] at hrun
                exact ih sz st1 st' hrun
          | none =>
            simp only [StateT.bind, bind, ReaderT.bind, Except.bind] at hrun
            cases hfb : genValueFueled 2 st1 ⟨sz⟩ with
            | error e => simp [hfb] at hrun
            | ok res2 =>
              rcases res2 with ⟨c, st2⟩
              simp only [hfb] at hrun
              cases hok : cv.isValid c with
              | error e =>
                simp only [hok] at hrun
                exact ih sz st2 st' hrun
              | ok b =>
                cases b with
                | true =>
                  simp only [hok, pure, StateT.pure, ReaderT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hrun
                  rcases hrun with ⟨rfl, _⟩
                  exact hok
                | false =>
                  simp only [hok] at hrun
                  exact ih sz st2 st' hrun
  rcases hgen with ⟨sz, st, st', hrun⟩
  have hfbEq : cv.fallback = val := by
    simp only [cv, CompiledValidator.fromValidator]
    repeat (split <;> try rfl)
  simp only [fromCompiledValidator] at hrun
  change ReaderT.run (StateT.run
      (match cv.fallback.rootResource.schema with
      | .bool false => throw (GenError.genError "fromCompiledValidator: unsatisfiable schema 'false'")
      | root => fromCompiledValidatorLoop cv cv.fallback.registry cv.fallback.rootCtx root maxAttempts) st) ⟨sz⟩ =
      Except.ok (v, st') at hrun
  rw [hfbEq] at hrun
  have his : cv.isValid v = .ok true := by
    cases hroot : val.rootResource.schema with
    | bool b =>
      cases b with
      | false =>
        simp only [hroot, StateT.run, ReaderT.run, throw, throwThe, MonadExceptOf.throw] at hrun
        cases hrun
      | true =>
        simp only [hroot] at hrun
        exact hloop maxAttempts sz st st' (by simpa only [hroot] using hrun)
    | obj o =>
      simp only [hroot] at hrun
      exact hloop maxAttempts sz st st' (by simpa only [hroot] using hrun)
  exact (CompiledValidator.fromValidator_isValid_sound val v true his).mp rfl

/-- **Formal Soundness of `fromCoreSchema`**: every `Value` produced by `fromCoreSchema s spec reg`
provably satisfies `Spec.Validates` under `validatorFromCoreSchema s spec reg`! -/
theorem fromCoreSchema_sound (s : Schema) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas) (maxAttempts : Nat := 16) (v : Value)
    (hgen : GenProduces (fromCoreSchema s spec registry maxAttempts) v) :
    let val := validatorFromCoreSchema s spec registry
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  fromCompiledValidator_sound (validatorFromCoreSchema s spec registry) maxAttempts v hgen

/-- **Formal Soundness of `fromSchema` (`Draft202012.Schema`)**: every `Value` in the support of
`fromSchema s reg` provably satisfies `Spec.Validates` under `Draft202012.validator s reg`! -/
theorem fromSchema_sound (s : Draft202012.Schema) (registry : Registry := Draft202012.defaultRegistry)
    (maxAttempts : Nat := 16) (v : Value)
    (hgen : GenProduces (fromSchema s registry maxAttempts) v) :
    let val := Draft202012.validator s registry
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  fromCompiledValidator_sound (Draft202012.validator s registry) maxAttempts v hgen

/-- **Formal Soundness of `fromV1Schema` (`V1.Schema`)**: every `Value` in the support of
`fromV1Schema s reg` provably satisfies `Spec.Validates` under `V1.validator s reg`! -/
theorem fromV1Schema_sound (s : V1.Schema) (registry : Registry := V1.defaultRegistry)
    (maxAttempts : Nat := 16) (v : Value)
    (hgen : GenProduces (fromV1Schema s registry maxAttempts) v) :
    let val := V1.validator s registry
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  fromCompiledValidator_sound (V1.validator s registry) maxAttempts v hgen

/-- **Formal Soundness of `fromSchemaJson`**: every `Lean.Json` produced by `fromSchemaJson s reg`
is guaranteed to be well-formed (`JsonWF j`), pass `isValidJson`, AND satisfy full declarative
`Spec.Validates` under `Draft202012.validator s reg`! -/
theorem fromSchemaJson_sound (s : Draft202012.Schema)
    (registry : Registry := Draft202012.defaultRegistry) (maxAttempts : Nat := 16) (j : Lean.Json)
    (hgen : GenProduces (fromSchemaJson s registry maxAttempts) j) :
    let val := Draft202012.validator s registry
    JsonWF j ∧
      (Draft202012.compile s registry).isValidJson j = .ok true ∧
      Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) := by
  let cv := Draft202012.compile s registry
  let val := Draft202012.validator s registry
  have hloop : ∀ (n : Nat) (sz : Nat) (st st' : ULift StdGen),
      ReaderT.run (StateT.run (fromSchemaJsonLoop cv val.registry val.rootCtx val.rootResource.schema n) st) ⟨sz⟩ =
        Except.ok (j, st') →
      ∃ v : Value, j = v.toJson ∧ cv.isValidJson j = .ok true := by
    intro n
    induction n with
    | zero =>
      intro sz st st' hrun
      simp only [fromSchemaJsonLoop, StateT.run, ReaderT.run,
        throw, throwThe, MonadExceptOf.throw] at hrun
      cases hrun
    | succ n ih =>
      intro sz st st' hrun
      simp only [fromSchemaJsonLoop, bind, StateT.bind, ReaderT.bind, Except.bind,
        StateT.run, ReaderT.run] at hrun
      cases hsz : Gen.getSize st ⟨sz⟩ with
      | error e => simp [hsz] at hrun
      | ok res0 =>
        rcases res0 with ⟨sz', st0⟩
        simp only [hsz] at hrun
        cases htry : (tryCatch (some <$> genForSchemaAux val.registry val.rootResource.schema (min (sz' / 8 + 3) 6) val.rootCtx val.rootResource.schema)
            (fun _ => pure none)) st0 ⟨sz⟩ with
        | error e => simp [htry] at hrun
        | ok res =>
          rcases res with ⟨cand?, st1⟩
          simp only [htry] at hrun
          cases cand? with
          | some c =>
            simp only at hrun
            cases hok : cv.isValidJson c.toJson with
            | error e =>
              simp only [hok] at hrun
              exact ih sz st1 st' hrun
            | ok b =>
              cases b with
              | true =>
                simp only [hok, pure, StateT.pure, ReaderT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hrun
                rcases hrun with ⟨rfl, _⟩
                exact ⟨c, rfl, hok⟩
              | false =>
                simp only [hok] at hrun
                exact ih sz st1 st' hrun
          | none =>
            simp only [StateT.bind, bind, ReaderT.bind, Except.bind] at hrun
            cases hfb : genValueFueled 2 st1 ⟨sz⟩ with
            | error e => simp [hfb] at hrun
            | ok res2 =>
              rcases res2 with ⟨c, st2⟩
              simp only [hfb] at hrun
              cases hok : cv.isValidJson c.toJson with
              | error e =>
                simp only [hok] at hrun
                exact ih sz st2 st' hrun
              | ok b =>
                cases b with
                | true =>
                  simp only [hok, pure, StateT.pure, ReaderT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hrun
                  rcases hrun with ⟨rfl, _⟩
                  exact ⟨c, rfl, hok⟩
                | false =>
                  simp only [hok] at hrun
                  exact ih sz st2 st' hrun
  rcases hgen with ⟨sz, st, st', hrun⟩
  have hfbEq : cv.fallback = val := by
    simp only [cv, val, Draft202012.compile, CompiledValidator.fromDraft202012,
      Draft202012.validator, CompiledValidator.fromValidator]
    repeat (split <;> try rfl)
  simp only [fromSchemaJson] at hrun
  change ReaderT.run (StateT.run
      (match cv.fallback.rootResource.schema with
      | .bool false => throw (GenError.genError "fromSchemaJson: unsatisfiable schema 'false'")
      | root => fromSchemaJsonLoop cv cv.fallback.registry cv.fallback.rootCtx root maxAttempts) st) ⟨sz⟩ =
      Except.ok (j, st') at hrun
  rw [hfbEq] at hrun
  have hex : ∃ v : Value, j = v.toJson ∧ cv.isValidJson j = .ok true := by
    cases hroot : val.rootResource.schema with
    | bool b =>
      cases b with
      | false =>
        simp only [hroot, StateT.run, ReaderT.run, throw, throwThe, MonadExceptOf.throw] at hrun
        cases hrun
      | true =>
        simp only [hroot] at hrun
        exact hloop maxAttempts sz st st' (by simpa only [hroot] using hrun)
    | obj o =>
      simp only [hroot] at hrun
      exact hloop maxAttempts sz st st' (by simpa only [hroot] using hrun)
  rcases hex with ⟨v, rfl, his⟩
  have hwf : JsonWF v.toJson := JsonWF_toJson v
  exact ⟨hwf, his, (Draft202012.compile_isValidJson_sound s v.toJson hwf true registry "" his).mp rfl⟩

/-- **Constructive Unfiltered Soundness of `genForSimpleType`**: every `Value` produced directly by
`genForSimpleType t` (with zero post-filtering!) satisfies `t.matchesProp v`! -/
theorem genForSimpleType_sound (t : SimpleType) (v : Value)
    (hgen : GenProduces (genForSimpleType t) v) :
    t.matchesProp v := by
  rcases hgen with ⟨sz, st, st', hrun⟩
  cases t with
  | null =>
    simp [genForSimpleType, pure, StateT.pure, ReaderT.pure, StateT.run, ReaderT.run] at hrun
    rcases hrun with ⟨rfl, _⟩
    trivial
  | boolean =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hb : Gen.chooseAny Bool st ⟨sz⟩ with
    | error _ => simp [hb] at hrun
    | ok res =>
      rcases res with ⟨b, st1⟩
      simp [hb, pure, StateT.pure, ReaderT.pure] at hrun
      rcases hrun with ⟨rfl, _⟩
      trivial
  | integer =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hsz : Gen.getSize st ⟨sz⟩ with
    | error _ => simp [hsz] at hrun
    | ok res0 =>
      rcases res0 with ⟨sz', st0⟩
      simp only [hsz] at hrun
      cases hm : Gen.choose Int (-((max 10 (sz' * 2) : Nat) : Int)) ((max 10 (sz' * 2) : Nat) : Int)
          (by have : (0 : Int) ≤ ((max 10 (sz' * 2) : Nat) : Int) := Int.natCast_nonneg _; omega) st0 ⟨sz⟩ with
      | error _ => simp [hm] at hrun
      | ok res =>
        rcases res with ⟨⟨m, _⟩, st1⟩
        simp [hm, pure, StateT.pure, ReaderT.pure] at hrun
        rcases hrun with ⟨rfl, _⟩
        exact Int.one_dvd m
  | number =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hd : genDecimal st ⟨sz⟩ with
    | error _ => simp [hd] at hrun
    | ok res =>
      rcases res with ⟨d, st1⟩
      simp [hd, pure, StateT.pure, ReaderT.pure] at hrun
      rcases hrun with ⟨rfl, _⟩
      trivial
  | string =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hs : genJsonString st ⟨sz⟩ with
    | error _ => simp [hs] at hrun
    | ok res =>
      rcases res with ⟨s, st1⟩
      simp [hs, pure, StateT.pure, ReaderT.pure] at hrun
      rcases hrun with ⟨rfl, _⟩
      trivial
  | array =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hsz : Gen.getSize st ⟨sz⟩ with
    | error _ => simp [hsz] at hrun
    | ok res0 =>
      rcases res0 with ⟨sz', st0⟩
      simp only [hsz] at hrun
      cases hl : Gen.choose Nat 0 (min sz' 4) (by omega) st0 ⟨sz⟩ with
      | error _ => simp [hl] at hrun
      | ok res1 =>
        rcases res1 with ⟨⟨len, _⟩, st1⟩
        simp only [hl] at hrun
        cases hxs : Gen.resize (· / 2) (genListOfLen (genValueFueled 1) len) st1 ⟨sz⟩ with
        | error _ => simp [hxs] at hrun
        | ok res2 =>
          rcases res2 with ⟨xs, st2⟩
          simp [hxs, pure, StateT.pure, ReaderT.pure] at hrun
          rcases hrun with ⟨rfl, _⟩
          trivial
  | object =>
    simp only [genForSimpleType, bind, StateT.bind, ReaderT.bind, Except.bind,
      StateT.run, ReaderT.run] at hrun
    cases hsz : Gen.getSize st ⟨sz⟩ with
    | error _ => simp [hsz] at hrun
    | ok res0 =>
      rcases res0 with ⟨sz', st0⟩
      simp only [hsz] at hrun
      cases hl : Gen.choose Nat 0 (min sz' 4) (by omega) st0 ⟨sz⟩ with
      | error _ => simp [hl] at hrun
      | ok res1 =>
        rcases res1 with ⟨⟨len, _⟩, st1⟩
        simp only [hl] at hrun
        cases hps : Gen.resize (· / 2) (genListOfLen genPropertyEntry len) st1 ⟨sz⟩ with
        | error _ => simp [hps] at hrun
        | ok res2 =>
          rcases res2 with ⟨ps, st2⟩
          simp [hps, pure, StateT.pure, ReaderT.pure] at hrun
          rcases hrun with ⟨rfl, _⟩
          trivial

end JsonschemaInterop.PlausibleBridge
