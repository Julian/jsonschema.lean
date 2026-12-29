module

public import Jsonschema
public import Plausible
public import Plausible.ArbitraryFueled

/-!
# `Plausible` `Arbitrary` and `Shrinkable` Instances for Core `Jsonschema` Data Types

Provides first-class, total, shrinking-friendly `Plausible.Arbitrary`, `Plausible.ArbitraryFueled`,
and `Plausible.Shrinkable` instances for `Jsonschema`'s core data and schema-field types:

- `Decimal` & `PosDecimal` (integers, small-scale decimals, and wide-scale decimals up to scale 25)
- `SimpleType` & `TypeConstraint`
- `UniqueStrings` & `RegexPattern` (valid pre-compiled ECMA-262 regular expressions)
- `JsonPointer`, `Url.RFC3986.Reference`, `UriRef`, and dialect-specific `$id` / `$anchor` / `$schema` / `$dynamicRef`
  wrappers (`Draft202012Id`, `Draft202012Anchor`, `V1Id`, `V1SchemaUri`, `V1Anchor`, `V1DynamicRef`)
- `Value` (recursive depth-bounded well-formed JSON values, wide `≥ 8`-key objects, plus
  `genValueWithDupKeys` and deep structural `Shrinkable Value`)

Because this module imports only `Jsonschema` and `Plausible` (no `Mathlib` or `Cslib`), downstream
projects can use it with minimal compile times.
-/

@[expose] public section

namespace JsonschemaInterop.PlausibleBridge

open Jsonschema
open Plausible

/-! ### 1. Character, String & Key Generators -/

/-- Rich printable alphabet covering ASCII letters, digits, punctuation, and RFC 6901 / URI
special characters (`'~'`, `'/'`, `'#'`, `'_'`, `'-'`). -/
def richAlphabet : Array Char :=
  #['a', 'b', 'c', 'd', 'e', 'x', 'y', 'z', 'A', 'B', 'Z',
    '0', '1', '2', '9', '_', '-', '.', '~', '/', '#', ' ', ':']

/-- Safe ASCII identifier characters (matching Draft 2020-12 and v1 anchor/key conventions). -/
def identChars : Array Char :=
  #['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'k', 'x', 'y', 'z',
    '0', '1', '2', '3', '_']

/-- Generate a single character from `chars` (falling back to `'a'` if empty). -/
def genCharFrom (chars : Array Char) : Gen Char := do
  if h : 0 < chars.size then
    let ⟨idx, _, hlt⟩ ← Gen.chooseNatLt 0 chars.size h
    return chars[idx]'hlt
  else
    return 'a'

/-- Build a `String` of `n` characters drawn from `chars`, prepending onto `acc`. -/
def genStringOfLenAux (chars : Array Char) (acc : List Char) : Nat → Gen String
  | 0 => return String.ofList acc.reverse
  | n + 1 => do
    let c ← genCharFrom chars
    genStringOfLenAux chars (c :: acc) n

/-- Generate a string of length in `[lo, hi]` using characters from `chars`. -/
def genStringOfLen (chars : Array Char) (lo hi : Nat) (h : lo ≤ hi := by omega) : Gen String := do
  let ⟨len, _⟩ ← Gen.choose Nat lo hi h
  genStringOfLenAux chars [] len

/-- Generate a JSON object property key (biased toward a small pool so schemas and instances share
keys frequently, plus occasional arbitrary strings). -/
def genPropertyKey : Gen String := do
  let pool : Array String :=
    #["a", "b", "c", "d", "e", "f", "g", "h", "i", "name", "age", "id", "flag", "head", "tail"]
  let ⟨pick, _⟩ ← Gen.choose Nat 0 5 (by omega)
  if pick == 0 then
    genStringOfLen identChars 1 6 (by omega)
  else
    let ⟨idx, _, hlt⟩ ← Gen.chooseNatLt 0 pool.size (by decide)
    return pool[idx]'hlt

/-- Generate a rich JSON string value (including empty strings, identifiers, RFC 6901 characters,
and occasional non-BMP Unicode code points). -/
def genJsonString : Gen String := do
  let sz ← Gen.getSize
  let cap := min sz 12
  let ⟨tag, _⟩ ← Gen.choose Nat 0 9 (by omega)
  if tag == 0 then
    return ""
  else if tag == 1 then
    -- Include multi-byte and non-BMP Unicode characters (exercising Unicode scalar length)
    let extras : Array Char := #['a', 'é', 'λ', '中', '😀', '🚀']
    genStringOfLen extras 1 (min (cap + 1) 6) (by omega)
  else if tag ≤ 4 then
    genStringOfLen identChars 0 cap (by omega)
  else
    genStringOfLen richAlphabet 0 cap (by omega)

/-- Generate a list of `n` samples using `g`. -/
def genListOfLen {α : Type} (g : Gen α) : Nat → Gen (List α)
  | 0 => return []
  | n + 1 => do
    let x ← g
    let rest ← genListOfLen g n
    return x :: rest

/-- Accumulator helper for `dedupList`. -/
def dedupListAux {α : Type} [BEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
    if seen.any (· == x) then dedupListAux seen xs
    else x :: dedupListAux (x :: seen) xs

/-- Deduplicate a list preserving first occurrence. -/
def dedupList {α : Type} [BEq α] : List α → List α :=
  dedupListAux []

/-- Accumulator helper for `dedupAssoc`. -/
def dedupAssocAux {α : Type} (seen : List String) : List (String × α) → List (String × α)
  | [] => []
  | (k, v) :: rest =>
    if seen.any (· == k) then dedupAssocAux seen rest
    else (k, v) :: dedupAssocAux (k :: seen) rest

/-- Deduplicate a key-value association list preserving the first entry for each key. -/
def dedupAssoc {α : Type} : List (String × α) → List (String × α) :=
  dedupAssocAux []

/-! ### 2. `Decimal` and `PosDecimal` -/

/-- Generate a `Decimal` covering integers (`scale = 0`), small-scale decimals (`1..6`), and
wide-scale decimals (`7..25`) including large-mantissa scaled values (`m * 10^s ± offset`) whose
`log2 ≥ 3 * k` crosses `pow10Fast`'s `k ≥ 19` threshold. -/
def genDecimal : Gen Decimal := do
  let sz ← Gen.getSize
  let bound : Int := (max 10 (sz * 4) : Nat)
  have hbound : -bound ≤ bound := by
    have h0 : (0 : Int) ≤ bound := Int.natCast_nonneg _
    omega
  let ⟨tag, _⟩ ← Gen.choose Nat 0 9 (by omega)
  if tag == 0 then
    -- Boundary decimals: 0, 1, -1, 0.0, 1.0
    let cands : List Decimal :=
      [Decimal.ofInt 0, Decimal.ofInt 1, Decimal.ofInt (-1), ⟨0, 2⟩, ⟨10, 1⟩, ⟨-10, 1⟩]
    Gen.elements cands (by decide)
  else if tag ≤ 4 then
    -- Integer (`scale = 0`)
    let ⟨m, _⟩ ← Gen.choose Int (-bound) bound hbound
    return ⟨m, 0⟩
  else if tag ≤ 7 then
    -- Small scale (`1..6`)
    let ⟨m, _⟩ ← Gen.choose Int (-bound) bound hbound
    let ⟨s, _⟩ ← Gen.choose Nat 1 6 (by omega)
    return ⟨m, s⟩
  else if tag == 8 then
    -- Wide scale with small mantissa (`7..25`)
    let ⟨m, _⟩ ← Gen.choose Int (-bound) bound hbound
    let ⟨s, _⟩ ← Gen.choose Nat 7 25 (by omega)
    return ⟨m, s⟩
  else
    -- Wide scale with scaled mantissa (`m * 10^s + delta`) crossing `pow10Fast (k ≥ 19)`!
    let ⟨m, _⟩ ← Gen.choose Int (-20) 20 (by omega)
    let ⟨s, _⟩ ← Gen.choose Nat 19 25 (by omega)
    let ⟨delta, _⟩ ← Gen.choose Int (-1) 1 (by omega)
    return ⟨m * Decimal.pow10 s + delta, s⟩

instance instArbitraryDecimal : Arbitrary Decimal where
  arbitrary := genDecimal

instance instShrinkableDecimal : Shrinkable Decimal where
  shrink d :=
    let normCand :=
      let dn := d.normalize
      if dn != d then [dn] else []
    let mantShrinks := (Shrinkable.shrink d.mantissa).map fun m' => Decimal.mk m' d.scale
    let scaleShrinks := (Shrinkable.shrink d.scale).map fun s' => Decimal.mk d.mantissa s'
    normCand ++ mantShrinks ++ scaleShrinks

/-- Generate a strictly positive `PosDecimal` (`0 < val.mantissa`) suitable for `multipleOf`,
covering integer, small-scale (`1..3`), and wide-scale (`4..22`) divisors exercising `pow10Mod`. -/
def genPosDecimal : Gen PosDecimal := do
  let sz ← Gen.getSize
  let hi : Nat := max 10 (min sz 50)
  let ⟨m, _⟩ ← Gen.choose Nat 1 hi (by omega)
  let ⟨tag, _⟩ ← Gen.choose Nat 0 5 (by omega)
  let scale ← if tag == 0 then
      let ⟨s, _⟩ ← Gen.choose Nat 1 3 (by omega)
      pure s
    else if tag == 1 then
      let ⟨s, _⟩ ← Gen.choose Nat 4 22 (by omega)
      pure s
    else
      pure 0
  return ⟨⟨(m : Int), scale⟩, by simp only; omega⟩

instance instArbitraryPosDecimal : Arbitrary PosDecimal where
  arbitrary := genPosDecimal

instance instShrinkablePosDecimal : Shrinkable PosDecimal where
  shrink p :=
    let normCand :=
      let dn := p.val.normalize
      if h : dn != p.val ∧ 0 < dn.mantissa then [⟨dn, h.2⟩] else []
    let mantShrinks := (Shrinkable.shrink p.val.mantissa).filterMap fun m' =>
      if h : 0 < m' then some ⟨⟨m', p.val.scale⟩, h⟩ else none
    let scaleShrinks := (Shrinkable.shrink p.val.scale).map fun s' =>
      ⟨⟨p.val.mantissa, s'⟩, p.pos⟩
    normCand ++ mantShrinks ++ scaleShrinks

/-! ### 3. `SimpleType`, `TypeConstraint`, `UniqueStrings`, `RegexPattern` -/

/-- All seven JSON Schema `SimpleType` values in simplicity order. -/
def allSimpleTypes : List SimpleType :=
  [.null, .boolean, .integer, .number, .string, .array, .object]

instance instArbitrarySimpleType : Arbitrary SimpleType where
  arbitrary := Gen.elements allSimpleTypes (by decide)

instance instShrinkableSimpleType : Shrinkable SimpleType where
  shrink
    | .null => []
    | .boolean => [.null]
    | .integer => [.null, .boolean]
    | .number => [.null, .integer]
    | .string => [.null, .boolean, .integer]
    | .array => [.null, .integer, .string]
    | .object => [.null, .integer, .string, .array]

/-- Generate a valid deduplicated `TypeConstraint` (either `.single t` or `.many nel h`). -/
def genTypeConstraint : Gen TypeConstraint := do
  let ⟨single?, _⟩ ← Gen.choose Nat 0 2 (by omega)
  if single? ≤ 1 then
    return .single (← Arbitrary.arbitrary)
  else
    let ⟨k, _⟩ ← Gen.choose Nat 1 4 (by omega)
    let raw ← genListOfLen (Arbitrary.arbitrary (α := SimpleType)) k
    let ts := dedupList raw
    match ts with
    | [] => return .single .null
    | [t] => return .single t
    | h :: rest =>
      if hd : allDistinct (h :: rest) = true then
        return .many ⟨h, rest⟩ hd
      else
        return .single h

instance instArbitraryTypeConstraint : Arbitrary TypeConstraint where
  arbitrary := genTypeConstraint

instance instShrinkableTypeConstraint : Shrinkable TypeConstraint where
  shrink
    | .single t => (Shrinkable.shrink t).map .single
    | .many nel _ =>
      let singles := nel.toList.map .single
      let dropped := (Shrinkable.shrink nel.toList).filterMap fun xs =>
        match xs with
        | [] => none
        | [t] => some (.single t)
        | h :: rest =>
          if hd : allDistinct (h :: rest) = true then some (.many ⟨h, rest⟩ hd) else none
      singles ++ dropped

/-- Generate a valid deduplicated `UniqueStrings` list (for `required` / `dependentRequired`). -/
def genUniqueStrings : Gen UniqueStrings := do
  let sz ← Gen.getSize
  let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 5) (by omega)
  let raw ← genListOfLen genPropertyKey len
  let xs := dedupList raw
  if h : allDistinct xs = true then
    return ⟨xs, h⟩
  else
    return UniqueStrings.empty

instance instArbitraryUniqueStrings : Arbitrary UniqueStrings where
  arbitrary := genUniqueStrings

instance instShrinkableUniqueStrings : Shrinkable UniqueStrings where
  shrink u :=
    (Shrinkable.shrink u.items).filterMap fun xs =>
      if h : allDistinct xs = true then some ⟨xs, h⟩ else none

/-- Pool of curated, diverse valid ECMA-262 regex atoms for composing random `RegexPattern`s
(including literals, `.`, positive & negated character classes, `\d`, `\w`, `\s`, and groups). -/
def regexAtomPool : Array String :=
  #["a", "b", "c", "0", "_", ".", "[a-z]", "[0-9]", "[^0-9]", "[a-z0-9_]", "\\d", "\\w", "\\s", "(?:ab|cd)"]

/-- Pool of ECMA-262 regex quantifiers for composing random `RegexPattern`s. -/
def regexQuantPool : Array String :=
  #["", "*", "+", "?", "{1,3}", "{0,2}", "{2}"]

/-- Generate a valid pre-compiled ECMA-262 `RegexPattern` (always compiles cleanly via
`RegexPattern.parse`, falling back to `""` only if a composition ever fails). -/
def genRegexPattern : Gen RegexPattern := do
  let pickAtom : Gen String := do
    let ⟨i, _, h⟩ ← Gen.chooseNatLt 0 regexAtomPool.size (by decide)
    return regexAtomPool[i]'h
  let pickQuant : Gen String := do
    let ⟨i, _, h⟩ ← Gen.chooseNatLt 0 regexQuantPool.size (by decide)
    return regexQuantPool[i]'h
  let a1 ← pickAtom
  let q1 ← pickQuant
  let a2 ← pickAtom
  let q2 ← pickQuant
  let ⟨shape, _⟩ ← Gen.choose Nat 0 3 (by omega)
  let body :=
    match shape with
    | 0 => a1 ++ q1
    | 1 => a1 ++ q1 ++ a2 ++ q2
    | 2 => a1 ++ q1 ++ "|" ++ a2 ++ q2
    | _ => "(?:" ++ a1 ++ "|" ++ a2 ++ ")" ++ q1
  let ⟨anc, _⟩ ← Gen.choose Nat 0 3 (by omega)
  let src :=
    match anc with
    | 0 => body
    | 1 => "^" ++ body
    | 2 => body ++ "$"
    | _ => "^(?:" ++ body ++ ")$"
  match RegexPattern.parse src with
  | .ok p => return p
  | .error _ => return RegexPattern.ofValid ""

instance instArbitraryRegexPattern : Arbitrary RegexPattern where
  arbitrary := genRegexPattern

instance instShrinkableRegexPattern : Shrinkable RegexPattern where
  shrink p :=
    if p.source.isEmpty then []
    else
      let base := [RegexPattern.ofValid ""]
      let simple := ["a", "^a$", "[a-z]+", "\\d+"].filterMap fun s =>
        if s.length < p.source.length then
          match RegexPattern.parse s with | .ok rp => some rp | .error _ => none
        else none
      base ++ simple

/-! ### 4. `JsonPointer`, `Url.RFC3986.Reference`, `UriRef` & Dialect Identifier Wrappers -/

instance instArbitraryJsonPointer : Arbitrary JsonPointer where
  arbitrary := do
    let sz ← Gen.getSize
    let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 5) (by omega)
    let toks ← genListOfLen (genStringOfLen richAlphabet 0 6 (by omega)) len
    return ⟨toks⟩

instance instShrinkableJsonPointer : Shrinkable JsonPointer where
  shrink p := (Shrinkable.shrink p.tokens).map JsonPointer.mk

instance instArbitraryUriRef : Arbitrary UriRef where
  arbitrary := do
    let ⟨tag, _⟩ ← Gen.choose Nat 0 5 (by omega)
    if tag == 0 then return ⟨"#"⟩
    else if tag == 1 then
      let name ← genStringOfLen identChars 1 6 (by omega)
      return ⟨"#/$defs/" ++ name⟩
    else if tag == 2 then
      let path ← genStringOfLen identChars 1 8 (by omega)
      return ⟨"https://example.com/" ++ path ++ ".json"⟩
    else if tag == 3 then
      let path ← genStringOfLen identChars 1 6 (by omega)
      let frag ← genStringOfLen identChars 1 5 (by omega)
      return ⟨"https://example.com/" ++ path ++ "#" ++ frag⟩
    else if tag == 4 then
      let path ← genStringOfLen identChars 1 6 (by omega)
      let qk ← genStringOfLen identChars 1 4 (by omega)
      let qv ← genStringOfLen identChars 1 4 (by omega)
      return ⟨"https://example.com/" ++ path ++ "?" ++ qk ++ "=" ++ qv⟩
    else
      let path ← genStringOfLen identChars 1 6 (by omega)
      return ⟨path ++ ".json"⟩

instance instShrinkableUriRef : Shrinkable UriRef where
  shrink u := (Shrinkable.shrink u.raw).map UriRef.mk

instance instArbitraryRfc3986Reference : Arbitrary Url.RFC3986.Reference where
  arbitrary := do
    let u : UriRef ← Arbitrary.arbitrary
    return u.toReference

instance instShrinkableRfc3986Reference : Shrinkable Url.RFC3986.Reference where
  shrink u :=
    let dropFrag := match u.fragment with | some _ => [{ u with fragment := none }] | none => []
    let dropQuery := match u.query with | some _ => [{ u with query := none }] | none => []
    let shrinkPath := (Shrinkable.shrink u.path).map fun p => { u with path := p }
    dropFrag ++ dropQuery ++ shrinkPath

instance instArbitraryDraft202012Id : Arbitrary Draft202012Id where
  arbitrary := do
    let name ← genStringOfLen identChars 1 8 (by omega)
    let raw := "https://example.com/" ++ name ++ ".json"
    match Draft202012Id.parse raw with
    | .ok x => return x
    | .error _ => return default

instance instShrinkableDraft202012Id : Shrinkable Draft202012Id where
  shrink x :=
    (Shrinkable.shrink x.raw).filterMap fun s =>
      match Draft202012Id.parse s with | .ok y => some y | .error _ => none

instance instArbitraryDraft202012Anchor : Arbitrary Draft202012Anchor where
  arbitrary := do
    let firstChars : Array Char := #['a', 'b', 'c', 'x', 'y', 'z', 'A', 'B', '_']
    let c ← genCharFrom firstChars
    let rest ← genStringOfLen identChars 0 5 (by omega)
    let raw := String.singleton c ++ rest
    match Draft202012Anchor.parse raw with
    | .ok a => return a
    | .error _ => return ⟨"a", by decide⟩

instance instShrinkableDraft202012Anchor : Shrinkable Draft202012Anchor where
  shrink a :=
    (Shrinkable.shrink a.name).filterMap fun s =>
      match Draft202012Anchor.parse s with | .ok b => some b | .error _ => none

instance instArbitraryV1Id : Arbitrary V1Id where
  arbitrary := do
    let name ← genStringOfLen identChars 1 8 (by omega)
    let raw := "https://example.com/" ++ name ++ ".json"
    match V1Id.parse raw with
    | .ok x => return x
    | .error _ => return default

instance instShrinkableV1Id : Shrinkable V1Id where
  shrink x :=
    (Shrinkable.shrink x.raw).filterMap fun s =>
      match V1Id.parse s with | .ok y => some y | .error _ => none

instance instArbitraryV1SchemaUri : Arbitrary V1SchemaUri where
  arbitrary := do
    let cands : List String := [Dialect.v1Uri, Dialect.v1_2026Uri, "https://example.com/meta"]
    let s ← Gen.elements cands (by decide)
    match V1SchemaUri.parse s with
    | .ok x => return x
    | .error _ => return default

instance instShrinkableV1SchemaUri : Shrinkable V1SchemaUri where
  shrink x :=
    (Shrinkable.shrink x.raw).filterMap fun s =>
      match V1SchemaUri.parse s with | .ok y => some y | .error _ => none

instance instArbitraryV1Anchor : Arbitrary V1Anchor where
  arbitrary := do
    let firstChars : Array Char := #['a', 'b', 'c', 'x', 'y', 'z', 'A', 'B', '_']
    let c ← genCharFrom firstChars
    let rest ← genStringOfLen identChars 0 5 (by omega)
    let raw := String.singleton c ++ rest
    match V1Anchor.parse raw with
    | .ok a => return a
    | .error _ => return ⟨"a", by decide⟩

instance instShrinkableV1Anchor : Shrinkable V1Anchor where
  shrink a :=
    (Shrinkable.shrink a.name).filterMap fun s =>
      match V1Anchor.parse s with | .ok b => some b | .error _ => none

instance instArbitraryV1DynamicRef : Arbitrary V1DynamicRef where
  arbitrary := do
    let a : V1Anchor ← Arbitrary.arbitrary
    if ← Gen.chooseAny Bool then return .anchor a else return .fragmentAnchor a

instance instShrinkableV1DynamicRef : Shrinkable V1DynamicRef where
  shrink
    | .anchor a => (Shrinkable.shrink a).map .anchor
    | .fragmentAnchor a => .anchor a :: (Shrinkable.shrink a).map .fragmentAnchor

/-! ### 5. Recursive `Value` Generator & Structural Shrinker -/

/-- Generate a primitive JSON `Value` (`null`, `bool`, `num`, or `str`). -/
def genPrimitiveValue : Gen Value := do
  let ⟨tag, _⟩ ← Gen.choose Nat 0 3 (by omega)
  match tag with
  | 0 => return .null
  | 1 => return .bool (← Gen.chooseAny Bool)
  | 2 => return .num (← genDecimal)
  | _ => return .str (← genJsonString)

/-- Fueled recursive generator for well-formed (duplicate-key-free) JSON `Value`s, including
nested arrays (with occasional duplicates), small objects, and wide (`≥ 8`-key) objects. -/
def genValueFueled : Nat → Gen Value
  | 0 => genPrimitiveValue
  | fuel + 1 => do
    let sz ← Gen.getSize
    let ⟨tag, _⟩ ← Gen.choose Nat 0 9 (by omega)
    if tag ≤ 4 then
      genPrimitiveValue
    else if tag ≤ 6 then
      -- Array (empty, duplicate-containing, or nested)
      let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 6) (by omega)
      let elems ← Gen.resize (· / 2) (genListOfLen (genValueFueled fuel) len)
      return .arr elems
    else if tag == 7 then
      -- Wide object with 9 distinct keys (exercises `Value.eqvB` `HashMap` fast path!)
      let keys := ["a", "b", "c", "d", "e", "f", "g", "h", "i"]
      let vals ← Gen.resize (· / 2) (genListOfLen (genValueFueled fuel) keys.length)
      return .obj (keys.zip vals)
    else
      -- General well-formed object (unique keys via `dedupAssoc`)
      let ⟨len, _⟩ ← Gen.choose Nat 0 (min sz 5) (by omega)
      let pairs ← Gen.resize (· / 2) (genListOfLen (do
        let k ← genPropertyKey
        let v ← genValueFueled fuel
        return (k, v)) len)
      return .obj (dedupAssoc pairs)

/-- Generate a JSON `Value` that occasionally contains duplicate object keys (useful for fuzzing
`Value.ofJson v.toJson` and `checkWellFormed`). -/
def genValueWithDupKeys : Nat → Gen Value
  | 0 => genPrimitiveValue
  | fuel + 1 => do
    let ⟨tag, _⟩ ← Gen.choose Nat 0 5 (by omega)
    if tag == 0 then
      let v1 ← genValueWithDupKeys fuel
      let v2 ← genValueWithDupKeys fuel
      let v3 ← genValueWithDupKeys fuel
      return .obj [("a", v1), ("b", v2), ("a", v3)]
    else
      genValueFueled (fuel + 1)

instance instArbitraryFueledValue : ArbitraryFueled Value where
  arbitraryFueled fuel := genValueFueled (min fuel 3)

mutual
/-- Structural shrinker for `Value`: pulls out child values from containers, simplifies primitives
toward `null`/`false`/`0`/`""`, drops array/object entries, and recursively shrinks elements. -/
def shrinkValue : Value → List Value
  | .null => []
  | .bool false => [.null]
  | .bool true => [.null, .bool false]
  | .num d => .null :: (Shrinkable.shrink d).map .num
  | .str s => .null :: (Shrinkable.shrink s).map .str
  | .arr xs =>
    if xs.isEmpty then [.null]
    else
      let drops := if xs.length > 1 then xs.mapIdx fun i _ => Value.arr (xs.eraseIdx i) else []
      .null :: .arr [] :: xs ++ drops ++ shrinkValueArr xs
  | .obj fs =>
    if fs.isEmpty then [.null]
    else
      let drops := if fs.length > 1 then fs.mapIdx fun i _ => Value.obj (fs.eraseIdx i) else []
      .null :: .obj [] :: (fs.map Prod.snd) ++ drops ++ shrinkValueObj fs

/-- Shrink individual elements inside a `Value.arr` (one element at a time). -/
def shrinkValueArr : List Value → List Value
  | [] => []
  | x :: xs =>
    ((shrinkValue x).map fun x' => Value.arr (x' :: xs)) ++
    ((shrinkValueArr xs).map fun
      | .arr xs' => Value.arr (x :: xs')
      | other => other)

/-- Shrink individual field values inside a `Value.obj` (one entry at a time). -/
def shrinkValueObj : List (String × Value) → List Value
  | [] => []
  | (k, v) :: rest =>
    ((shrinkValue v).map fun v' => Value.obj ((k, v') :: rest)) ++
    ((shrinkValueObj rest).map fun
      | .obj rest' => Value.obj ((k, v) :: rest')
      | other => other)
end

instance instShrinkableValue : Shrinkable Value where
  shrink := shrinkValue

end JsonschemaInterop.PlausibleBridge
