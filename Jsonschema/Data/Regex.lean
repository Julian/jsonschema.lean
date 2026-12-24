module

public import Std.Data.HashSet
public import Jsonschema.Data.Unicode

@[expose] public section

namespace Jsonschema

/-!
Pure Lean 4 ECMA-262 (Unicode mode) regular expression engine for JSON Schema
(`pattern` and `patternProperties`).

Strictly follows ECMA-262 semantics required by JSON Schema:
- Unanchored substring matching (unless `^` / `$` are used)
- `$` matches only end-of-string (never before a trailing newline)
- `\d` / `\w` are strictly ASCII; `\s` is ECMA-262 WhiteSpace + LineTerminator
- Full Unicode scalar values (non-BMP codepoints) and `\p{...}` / `\P{...}` escapes
- Total (no `partial`) parser and matcher
-/
namespace Regex

inductive CharAtom where
  | single (c : Char)
  | range (lo hi : Char)
  | digit (neg : Bool)
  | word (neg : Bool)
  | space (neg : Bool)
  | unicodeProp (name : String) (neg : Bool)
  deriving Repr, DecidableEq

inductive Pattern where
  | empty
  | char (c : Char)
  | any
  | charClass (neg : Bool) (atoms : List CharAtom)
  | anchorStart
  | anchorEnd
  | wordBoundary (neg : Bool)
  | seq (ps : List Pattern)
  | alt (lhs rhs : Pattern)
  | repeat (body : Pattern) (min : Nat) (max : Option Nat) (greedy : Bool)
  | group (idx : Option Nat) (body : Pattern)
  | backref (idx : Nat)
  | lookahead (pos : Bool) (body : Pattern)
  | lookbehind (pos : Bool) (body : Pattern)
  deriving Repr, BEq

/-! ### ECMA-262 Character Predicates -/

@[inline] def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

@[inline] def isAsciiWord (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

@[inline] def isLineTerminator (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.val == 0x2028 || c.val == 0x2029

@[inline] def isEcmaSpace (c : Char) : Bool :=
  let v := c.val
  if v < 0x80 then
    v == 0x20 || v == 0x09 || v == 0x0A || v == 0x0D || v == 0x0B || v == 0x0C
  else
    v == 0xA0 || v == 0xFEFF || v == 0x2028 || v == 0x2029 ||
    Unicode.inRanges Unicode.spaceSeparatorRanges c

def matchAtom (a : CharAtom) (c : Char) : Bool :=
  match a with
  | .single x => c == x
  | .range lo hi => lo.val ≤ c.val && c.val ≤ hi.val
  | .digit neg => xor (isAsciiDigit c) neg
  | .word neg => xor (isAsciiWord c) neg
  | .space neg => xor (isEcmaSpace c) neg
  | .unicodeProp name neg =>
    match Unicode.matchProperty name c with
    | some b => xor b neg
    | none => false

def matchCharClass (neg : Bool) (atoms : List CharAtom) (c : Char) : Bool :=
  let matched := atoms.any (matchAtom · c)
  if neg then !matched else matched

/-! ### Pre-Compiled Character Classes (128-bit ASCII Bitset + Resolved Unicode Properties) -/

inductive CompiledCharAtom where
  | single (c : Char)
  | range (lo hi : UInt32)
  | alwaysNonAscii
  | space (neg : Bool)
  | unicodeProp (prop : Option Unicode.UnicodeProperty) (neg : Bool)
  deriving Repr, BEq

structure CompiledCharClass where
  asciiLo : UInt64
  asciiHi : UInt64
  neg : Bool
  nonAsciiAtoms : Array CompiledCharAtom
  deriving Repr, BEq

def mkAsciiMask (p : Char → Bool) : UInt64 × UInt64 := Id.run do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for i in [:64] do
    if p (Char.ofNat i) then lo := lo ||| (1 <<< i.toUInt64)
  for i in [:64] do
    if p (Char.ofNat (i + 64)) then hi := hi ||| (1 <<< i.toUInt64)
  return (lo, hi)

def asciiDigitMask : UInt64 × UInt64 := mkAsciiMask isAsciiDigit
def asciiWordMask : UInt64 × UInt64 := mkAsciiMask isAsciiWord
def asciiSpaceMask : UInt64 × UInt64 := mkAsciiMask isEcmaSpace

def compileCharClass (neg : Bool) (atoms : List CharAtom) : CompiledCharClass :=
  let (lo, hi, nonAscii) := Id.run do
    let mut lo : UInt64 := 0
    let mut hi : UInt64 := 0
    let mut out : Array CompiledCharAtom := #[]
    for a in atoms do
      match a with
      | .single c =>
        let v := c.val.toNat
        if v < 64 then lo := lo ||| (1 <<< v.toUInt64)
        else if v < 128 then hi := hi ||| (1 <<< (v - 64).toUInt64)
        else out := out.push (.single c)
      | .range l h =>
        let lv := l.val.toNat
        let hv := h.val.toNat
        if lv < 128 then
          let hiEnd := min hv 127
          for v in [lv : hiEnd + 1] do
            if v < 64 then lo := lo ||| (1 <<< v.toUInt64)
            else hi := hi ||| (1 <<< (v - 64).toUInt64)
        if hv ≥ 128 then
          out := out.push (.range l.val h.val)
      | .digit false =>
        lo := lo ||| asciiDigitMask.1
        hi := hi ||| asciiDigitMask.2
      | .digit true =>
        lo := lo ||| (~~~asciiDigitMask.1)
        hi := hi ||| (~~~asciiDigitMask.2)
        out := out.push .alwaysNonAscii
      | .word false =>
        lo := lo ||| asciiWordMask.1
        hi := hi ||| asciiWordMask.2
      | .word true =>
        lo := lo ||| (~~~asciiWordMask.1)
        hi := hi ||| (~~~asciiWordMask.2)
        out := out.push .alwaysNonAscii
      | .space false =>
        lo := lo ||| asciiSpaceMask.1
        hi := hi ||| asciiSpaceMask.2
        out := out.push (.space false)
      | .space true =>
        lo := lo ||| (~~~asciiSpaceMask.1)
        hi := hi ||| (~~~asciiSpaceMask.2)
        out := out.push (.space true)
      | .unicodeProp name n =>
        let resolved := Unicode.resolveProperty name
        match resolved with
        | some p =>
          for i in [:64] do
            if xor (Unicode.matchResolvedProperty p (Char.ofNat i)) n then
              lo := lo ||| (1 <<< i.toUInt64)
          for i in [:64] do
            if xor (Unicode.matchResolvedProperty p (Char.ofNat (i + 64))) n then
              hi := hi ||| (1 <<< i.toUInt64)
        | none => pure ()
        out := out.push (.unicodeProp resolved n)
    if neg then
      return (~~~lo, ~~~hi, out)
    else
      return (lo, hi, out)
  { asciiLo := lo, asciiHi := hi, neg := neg, nonAsciiAtoms := nonAscii }

@[inline] def matchCompiledAtom (a : CompiledCharAtom) (c : Char) : Bool :=
  match a with
  | .single x => c == x
  | .range lo hi => lo ≤ c.val && c.val ≤ hi
  | .alwaysNonAscii => true
  | .space neg => xor (isEcmaSpace c) neg
  | .unicodeProp prop? neg =>
    match prop? with
    | some p => xor (Unicode.matchResolvedProperty p c) neg
    | none => false

def matchNonAsciiAtoms (atoms : @& Array CompiledCharAtom) (c : Char) (i : Nat) : Bool :=
  if h : i < atoms.size then
    if matchCompiledAtom atoms[i] c then true
    else matchNonAsciiAtoms atoms c (i + 1)
  else false
termination_by atoms.size - i

@[inline] def matchCompiledCharClass (cc : @& CompiledCharClass) (c : Char) : Bool :=
  let v := c.val
  if v < 0x80 then
    if v < 64 then ((cc.asciiLo >>> v.toUInt64) &&& 1) == 1
    else ((cc.asciiHi >>> (v - 64).toUInt64) &&& 1) == 1
  else
    let matched := matchNonAsciiAtoms cc.nonAsciiAtoms c 0
    if cc.neg then !matched else matched

/-! ### Lockstep Thompson NFA Bytecode (`O(|NFA| * |s|)` Worst-Case, Zero ReDoS) -/

inductive NfaInstr where
  | accept
  | char (c : Char) (next : Nat)
  | any (next : Nat)
  | charClass (cc : CompiledCharClass) (next : Nat)
  | jump (next : Nat)
  | split (a b : Nat)
  | assertStart (next : Nat)
  | assertEnd (next : Nat)
  | assertWordBoundary (neg : Bool) (next : Nat)
  deriving Repr, BEq

structure Nfa where
  instrs : Array NfaInstr
  start : Nat
  anchoredStart : Bool
  hasWordBoundary : Bool := false
  deriving Repr, BEq

structure Compiled where
  source : String
  pattern : Pattern
  groupCount : Nat
  patSize : Nat := 0
  anchoredStart : Bool := false
  nfa? : Option Nfa := none
  deriving Repr, BEq

/-! ### Recursive-Descent ECMA-262 Parser (Total) -/

structure ParseState where
  chars : Array Char
  pos : Nat
  nextGroup : Nat

abbrev ParseM := StateT ParseState (Except String)

def peek? : ParseM (Option Char) := do
  let st ← get
  return st.chars[st.pos]?

def advance : ParseM Unit := do
  modify fun st => { st with pos := st.pos + 1 }

def takeChar : ParseM (Option Char) := do
  match ← peek? with
  | some c => advance; return some c
  | none => return none

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexFixedAux : Nat → Nat → ParseM Nat
  | 0, acc => return acc
  | n + 1, acc => do
    match ← takeChar with
    | some c =>
      match hexVal c with
      | some v => parseHexFixedAux n (acc * 16 + v)
      | none => throw s!"invalid hex escape character '{c}'"
    | none => throw "unexpected end of pattern in hex escape"

def parseHexFixed (n : Nat) : ParseM Nat :=
  parseHexFixedAux n 0

def parseBracedHex (fuel : Nat) (acc : Nat) (gotAny : Bool) : ParseM Nat := do
  match fuel with
  | 0 => throw "unterminated \\u{...} escape"
  | fuel' + 1 =>
    match ← takeChar with
    | some '}' =>
      if gotAny && acc ≤ 0x10FFFF then return acc
      else throw "invalid unicode code point in \\u{...}"
    | some c =>
      match hexVal c with
      | some v => parseBracedHex fuel' (acc * 16 + v) true
      | none => throw ("invalid hex digit '" ++ c.toString ++ "' in \\u{...}")
    | none => throw "unterminated \\u{...} escape"

def parseBracedName (fuel : Nat) (acc : List Char) : ParseM String := do
  match fuel with
  | 0 => throw "unterminated \\p{...} escape"
  | fuel' + 1 =>
    match ← takeChar with
    | some '}' => return String.ofList acc.reverse
    | some c => parseBracedName fuel' (c :: acc)
    | none => throw "unterminated \\p{...} escape"

/-- True when `cp` is a UTF-16 surrogate code point (`U+D800..U+DFFF`), which is not a Unicode
scalar value and cannot occur in any valid UTF-8 Lean `String`. -/
def isSurrogate (cp : Nat) : Bool :=
  0xD800 ≤ cp && cp ≤ 0xDFFF

/-- Parse a `\uXXXX` or `\u{...}` escape, returning the raw Unicode code point (`Nat`) so lone
UTF-16 surrogates (`0xD800..0xDFFF`) are never silently coerced to NUL (`'\x00'`) by `Char.ofNat`. -/
def parseUnicodeEscape : ParseM Nat := do
  let st ← get
  match ← peek? with
  | some '{' =>
    advance
    parseBracedHex (st.chars.size + 1) 0 false
  | _ =>
    let hi ← parseHexFixed 4
    if 0xD800 ≤ hi && hi ≤ 0xDBFF then
      -- Check for UTF-16 low surrogate pair \uDC00..\uDFFF
      let saved ← get
      match ← takeChar, ← takeChar with
      | some '\\', some 'u' =>
        if (← peek?) == some '{' then
          set saved
          return hi
        else
          let lo ← parseHexFixed 4
          if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
            return 0x10000 + ((hi - 0xD800) * 0x400) + (lo - 0xDC00)
          else
            set saved
            return hi
      | _, _ =>
        set saved
        return hi
    else
      return hi

inductive ClassItem where
  | codePoint (cp : Nat)
  | atom (a : CharAtom)

def classItemToAtoms : ClassItem → List CharAtom
  | .codePoint cp => if isSurrogate cp then [] else [.single (Char.ofNat cp)]
  | .atom a => [a]

/-- Convert an inclusive code-point range `[lo, hi]` into valid Unicode scalar `CharAtom`s,
clamping out the surrogate hole `0xD800..0xDFFF`. -/
def codePointRangeToAtoms (lo hi : Nat) : List CharAtom :=
  let lo' := if isSurrogate lo then 0xE000 else lo
  let hi' := if isSurrogate hi then 0xD7FF else hi
  if lo' ≤ hi' then [.range (Char.ofNat lo') (Char.ofNat hi')]
  else []

def parseClassEscape : ParseM ClassItem := do
  let st ← get
  match ← takeChar with
  | none => throw "trailing backslash in character class"
  | some 'd' => return .atom (.digit false)
  | some 'D' => return .atom (.digit true)
  | some 'w' => return .atom (.word false)
  | some 'W' => return .atom (.word true)
  | some 's' => return .atom (.space false)
  | some 'S' => return .atom (.space true)
  | some 't' => return .codePoint '\t'.toNat
  | some 'n' => return .codePoint '\n'.toNat
  | some 'r' => return .codePoint '\r'.toNat
  | some 'f' => return .codePoint 0x0C
  | some 'v' => return .codePoint 0x0B
  | some '0' => return .codePoint 0
  | some 'b' => return .codePoint 0x08
  | some 'c' =>
    match ← takeChar with
    | some ch =>
      if ('A' ≤ ch && ch ≤ 'Z') || ('a' ≤ ch && ch ≤ 'z') then
        return .codePoint (ch.toNat % 32)
      else
        throw s!"invalid control escape \\c{ch}"
    | none => throw "incomplete \\c escape"
  | some 'x' =>
    let v ← parseHexFixed 2
    return .codePoint v
  | some 'u' =>
    let cp ← parseUnicodeEscape
    return .codePoint cp
  | some 'p' =>
    match ← takeChar with
    | some '{' =>
      let name ← parseBracedName (st.chars.size + 1) []
      return .atom (.unicodeProp name false)
    | _ => throw "expected '{' after \\p"
  | some 'P' =>
    match ← takeChar with
    | some '{' =>
      let name ← parseBracedName (st.chars.size + 1) []
      return .atom (.unicodeProp name true)
    | _ => throw "expected '{' after \\P"
  | some c => return .codePoint c.toNat

def parseCharClass (fuel : Nat) : ParseM Pattern := do
  let neg ←
    match ← peek? with
    | some '^' => advance; pure true
    | _ => pure false
  let rec go (f : Nat) (acc : List CharAtom) : ParseM (List CharAtom) := do
    match f with
    | 0 => throw "unterminated character class"
    | f' + 1 =>
      match ← peek? with
      | none => throw "unterminated character class"
      | some ']' =>
        advance
        return acc.reverse
      | some _ =>
        let item ←
          match ← takeChar with
          | some '\\' => parseClassEscape
          | some c => pure (.codePoint c.toNat)
          | none => throw "unterminated character class"
        -- Check for range a-b
        match item, ← peek? with
        | .codePoint lo, some '-' =>
          let saved ← get
          advance
          match ← peek? with
          | some ']' =>
            -- Trailing '-' is literal
            set saved
            go f' (classItemToAtoms item ++ acc)
          | none =>
            throw "unterminated character class"
          | some _ =>
            let item2 ←
              match ← takeChar with
              | some '\\' => parseClassEscape
              | some c2 => pure (.codePoint c2.toNat)
              | none => throw "unterminated character class"
            match item2 with
            | .codePoint hi =>
              if lo ≤ hi then
                go f' (codePointRangeToAtoms lo hi ++ acc)
              else
                throw s!"character class range out of order: {lo}-{hi}"
            | _ =>
              throw "invalid range endpoint in character class"
        | _, _ =>
          go f' (classItemToAtoms item ++ acc)
  let atoms ← go fuel []
  return .charClass neg atoms

def parseNatDigits (fuel : Nat) (acc : Nat) (got : Bool) : ParseM (Option Nat) := do
  match fuel with
  | 0 => return if got then some acc else none
  | fuel' + 1 =>
    match ← peek? with
    | some c =>
      if isAsciiDigit c then
        advance
        parseNatDigits fuel' (acc * 10 + (c.toNat - '0'.toNat)) true
      else
        return if got then some acc else none
    | none => return if got then some acc else none

def parseQuantifier (fuel : Nat) (atom : Pattern) : ParseM Pattern := do
  let parseLazy : ParseM Bool := do
    match ← peek? with
    | some '?' => advance; return false
    | _ => return true
  match ← peek? with
  | some '*' =>
    advance
    let greedy ← parseLazy
    return .repeat atom 0 none greedy
  | some '+' =>
    advance
    let greedy ← parseLazy
    return .repeat atom 1 none greedy
  | some '?' =>
    advance
    let greedy ← parseLazy
    return .repeat atom 0 (some 1) greedy
  | some '{' =>
    let saved ← get
    advance
    match ← parseNatDigits fuel 0 false with
    | none =>
      set saved
      return atom
    | some lo =>
      match ← peek? with
      | some '}' =>
        advance
        let greedy ← parseLazy
        return .repeat atom lo (some lo) greedy
      | some ',' =>
        advance
        match ← peek? with
        | some '}' =>
          advance
          let greedy ← parseLazy
          return .repeat atom lo none greedy
        | _ =>
          match ← parseNatDigits fuel 0 false with
          | some hi =>
            match ← peek? with
            | some '}' =>
              advance
              if lo ≤ hi then
                let greedy ← parseLazy
                return .repeat atom lo (some hi) greedy
              else
                throw "quantifier bounds out of order"
            | _ =>
              set saved
              return atom
          | none =>
            set saved
            return atom
      | _ =>
        set saved
        return atom
  | _ => return atom

mutual
def parseAlt (fuel : Nat) : ParseM Pattern := do
  match fuel with
  | 0 => throw "regex parser fuel exhausted"
  | fuel' + 1 =>
    let lhs ← parseSeq fuel'
    match ← peek? with
    | some '|' =>
      advance
      let rhs ← parseAlt fuel'
      return .alt lhs rhs
    | _ => return lhs

def parseSeq (fuel : Nat) : ParseM Pattern := do
  match fuel with
  | 0 => throw "regex parser fuel exhausted"
  | fuel' + 1 =>
    let items ← parseSeqItems fuel' []
    match items with
    | [] => return .empty
    | [p] => return p
    | ps => return .seq ps

def parseSeqItems (fuel : Nat) (acc : List Pattern) : ParseM (List Pattern) := do
  match fuel with
  | 0 => return acc.reverse
  | fuel' + 1 =>
    match ← peek? with
    | none | some '|' | some ')' => return acc.reverse
    | some _ =>
      let p ← parseTerm fuel'
      parseSeqItems fuel' (p :: acc)

def parseTerm (fuel : Nat) : ParseM Pattern := do
  match fuel with
  | 0 => throw "regex parser fuel exhausted"
  | fuel' + 1 =>
    let atom ← parseAtom fuel'
    match atom with
    | .anchorStart | .anchorEnd | .wordBoundary _ => return atom
    | _ => parseQuantifier (fuel' + 1) atom

def parseAtom (fuel : Nat) : ParseM Pattern := do
  match fuel with
  | 0 => throw "regex parser fuel exhausted"
  | fuel' + 1 =>
    let st ← get
    match ← takeChar with
    | none => throw "unexpected end of pattern"
    | some '^' => return .anchorStart
    | some '$' => return .anchorEnd
    | some '.' => return .any
    | some '[' => parseCharClass (st.chars.size + 1)
    | some '(' =>
      match ← peek? with
      | some '?' =>
        advance
        match ← takeChar with
        | some ':' =>
          let inner ← parseAlt fuel'
          match ← takeChar with
          | some ')' => return .group none inner
          | _ => throw "unclosed non-capturing group"
        | some '=' =>
          let inner ← parseAlt fuel'
          match ← takeChar with
          | some ')' => return .lookahead true inner
          | _ => throw "unclosed lookahead"
        | some '!' =>
          let inner ← parseAlt fuel'
          match ← takeChar with
          | some ')' => return .lookahead false inner
          | _ => throw "unclosed negative lookahead"
        | some '<' =>
          match ← takeChar with
          | some '=' =>
            let inner ← parseAlt fuel'
            match ← takeChar with
            | some ')' => return .lookbehind true inner
            | _ => throw "unclosed lookbehind"
          | some '!' =>
            let inner ← parseAlt fuel'
            match ← takeChar with
            | some ')' => return .lookbehind false inner
            | _ => throw "unclosed negative lookbehind"
          | _ =>
            -- Named capturing group `(?<name>...)`: consume until '>'
            let rec skipName : Nat → ParseM Unit
              | 0 => throw "unterminated group name"
              | n + 1 => do
                match ← takeChar with
                | some '>' => return ()
                | some _ => skipName n
                | none => throw "unterminated group name"
            skipName (st.chars.size + 1)
            let idx := (← get).nextGroup
            modify fun s => { s with nextGroup := s.nextGroup + 1 }
            let inner ← parseAlt fuel'
            match ← takeChar with
            | some ')' => return .group (some idx) inner
            | _ => throw "unclosed named group"
        | some c => throw s!"unsupported group modifier '(?{c}'"
        | none => throw "unclosed group"
      | _ =>
        let idx := (← get).nextGroup
        modify fun s => { s with nextGroup := s.nextGroup + 1 }
        let inner ← parseAlt fuel'
        match ← takeChar with
        | some ')' => return .group (some idx) inner
        | _ => throw "unclosed capturing group"
    | some '\\' =>
      match ← takeChar with
      | none => throw "trailing backslash"
      | some 'd' => return .charClass false [.digit false]
      | some 'D' => return .charClass false [.digit true]
      | some 'w' => return .charClass false [.word false]
      | some 'W' => return .charClass false [.word true]
      | some 's' => return .charClass false [.space false]
      | some 'S' => return .charClass false [.space true]
      | some 'b' => return .wordBoundary false
      | some 'B' => return .wordBoundary true
      | some 't' => return .char '\t'
      | some 'n' => return .char '\n'
      | some 'r' => return .char '\r'
      | some 'f' => return .char (Char.ofNat 0x0C)
      | some 'v' => return .char (Char.ofNat 0x0B)
      | some '0' => return .char (Char.ofNat 0)
      | some 'c' =>
        match ← takeChar with
        | some ch =>
          if ('A' ≤ ch && ch ≤ 'Z') || ('a' ≤ ch && ch ≤ 'z') then
            return .char (Char.ofNat (ch.toNat % 32))
          else
            throw s!"invalid control escape \\c{ch}"
        | none => throw "incomplete \\c escape"
      | some 'x' =>
        let v ← parseHexFixed 2
        return .char (Char.ofNat v)
      | some 'u' =>
        let cp ← parseUnicodeEscape
        if isSurrogate cp then
          return .charClass false []
        else
          return .char (Char.ofNat cp)
      | some 'p' =>
        match ← takeChar with
        | some '{' =>
          let name ← parseBracedName (st.chars.size + 1) []
          return .charClass false [.unicodeProp name false]
        | _ => throw "expected '{' after \\p"
      | some 'P' =>
        match ← takeChar with
        | some '{' =>
          let name ← parseBracedName (st.chars.size + 1) []
          return .charClass false [.unicodeProp name true]
        | _ => throw "expected '{' after \\P"
      | some c =>
        if '1' ≤ c && c ≤ '9' then
          return .backref (c.toNat - '0'.toNat)
        else
          return .char c
    | some '*' | some '+' | some '?' => throw "nothing to repeat"
    | some c => return .char c
end

/-! ### Thompson NFA Compiler & Lockstep Simulation -/

def patternSize : Pattern → Nat
  | .empty | .char _ | .any | .charClass _ _ | .anchorStart | .anchorEnd
  | .wordBoundary _ | .backref _ => 1
  | .seq ps => 1 + ps.foldl (fun acc p => acc + patternSize p) 0
  | .alt l r => 1 + patternSize l + patternSize r
  | .repeat body _ _ _ => 1 + patternSize body
  | .group _ body | .lookahead _ body | .lookbehind _ body => 1 + patternSize body

/-- True when every match of `p` must start at byte offset 0 (enables early exit). -/
def mustStartAtZero : Pattern → Bool
  | .anchorStart => true
  | .seq ps => goSeq ps
  | .alt lhs rhs => mustStartAtZero lhs && mustStartAtZero rhs
  | .group _ body => mustStartAtZero body
  | .repeat body min _ _ => min > 0 && mustStartAtZero body
  | _ => false
where
  goSeq : List Pattern → Bool
    | [] => false
    | .empty :: rest => goSeq rest
    | p :: _ => mustStartAtZero p

/-- Maximum NFA instruction count before falling back to the backtracking engine. -/
def maxNfaStates : Nat := 2048

/-- True when a pattern unconditionally compiles to 0 NFA states (empty match only). -/
def patIsZeroState : Pattern → Bool
  | .empty => true
  | .group _ body => patIsZeroState body
  | .seq ps => ps.all patIsZeroState
  | .repeat body min max _ =>
    (match max with | none => true | some m => min ≤ m) && patIsZeroState body
  | _ => false

/-- Estimate NFA state count, returning `none` if the pattern uses backreferences/lookarounds
or exceeds `maxNfaStates`. -/
def estimateNfaStates : Pattern → Option Nat
  | .empty => some 0
  | .char _ | .any | .charClass _ _ | .anchorStart | .anchorEnd | .wordBoundary _ => some 1
  | .group _ body => estimateNfaStates body
  | .seq ps => goSeq ps 0
  | .alt l r => do
    let nl ← estimateNfaStates l
    let nr ← estimateNfaStates r
    let tot := nl + nr + 1
    if tot ≤ maxNfaStates then some tot else none
  | .repeat body min max _ => do
    let nb ← estimateNfaStates body
    if nb == 0 then
      some 0
    else if min > maxNfaStates then
      none
    else
      let tot :=
        match max with
        | none =>
          if min == 0 then nb + 1
          else if min == 1 then nb + 1
          else min * nb + 1
        | some m =>
          if min > m then 0
          else if m > maxNfaStates then maxNfaStates + 1
          else min * nb + (m - min) * (nb + 1)
      if tot ≤ maxNfaStates then some tot else none
  | .backref _ | .lookahead _ _ | .lookbehind _ _ => none
where
  goSeq : List Pattern → Nat → Option Nat
    | [], acc => if acc ≤ maxNfaStates then some acc else none
    | p :: rest, acc => do
      let n ← estimateNfaStates p
      let acc' := acc + n
      if acc' ≤ maxNfaStates then goSeq rest acc' else none

abbrev NfaBuildM := StateM (Array NfaInstr)

def emitInstr (ins : NfaInstr) : NfaBuildM Nat := do
  let arr ← get
  let idx := arr.size
  set (arr.push ins)
  return idx

private theorem list_sizeOf_reverse {α : Type} [SizeOf α] (xs : List α) :
    sizeOf xs.reverse = sizeOf xs := by
  have happ : ∀ (a b : List α), sizeOf (a ++ b) = sizeOf a + sizeOf b - 1 := by
    intro a b
    induction a with
    | nil => simp
    | cons h t iht =>
      have : 1 ≤ sizeOf t := by cases t <;> simp_wf <;> omega
      simp_wf; omega
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.reverse_cons, happ, ih]
    simp_wf; omega

mutual
def compilePatToNfa (p : Pattern) (next : Nat) : NfaBuildM Nat :=
  match p with
  | .empty => return next
  | .char c => emitInstr (.char c next)
  | .any => emitInstr (.any next)
  | .charClass neg atoms => emitInstr (.charClass (compileCharClass neg atoms) next)
  | .anchorStart => emitInstr (.assertStart next)
  | .anchorEnd => emitInstr (.assertEnd next)
  | .wordBoundary neg => emitInstr (.assertWordBoundary neg next)
  | .group _ body => compilePatToNfa body next
  | .seq ps => compileSeqRev ps.reverse next
  | .alt lhs rhs => do
    let a ← compilePatToNfa lhs next
    let b ← compilePatToNfa rhs next
    emitInstr (.split a b)
  | .repeat body min max _ =>
    match max with
    | some m =>
      if min > m then emitInstr (.charClass (compileCharClass false []) next)
      else if patIsZeroState body then return next
      else do
        let optEntry ← compileRepeatOpt body next (m - min) next
        compileRepeatFixed body min optEntry
    | none =>
      if patIsZeroState body then
        return next
      else if min == 0 then do
        let loopId ← emitInstr (.jump next)
        let bStart ← compilePatToNfa body loopId
        modify fun arr => arr.set! loopId (.split bStart next)
        return loopId
      else do
        let splitId ← emitInstr (.jump next)
        let bStart ← compilePatToNfa body splitId
        modify fun arr => arr.set! splitId (.split bStart next)
        compileRepeatFixed body (min - 1) bStart
  | .backref _ | .lookahead _ _ | .lookbehind _ _ => return next
termination_by (sizeOf p, 0)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; simp_wf; (try rw [list_sizeOf_reverse]); omega)
    | (apply Prod.Lex.right; omega)

def compileSeqRev : List Pattern → Nat → NfaBuildM Nat
  | [], cur => return cur
  | p :: rest, cur => do
    let entry ← compilePatToNfa p cur
    compileSeqRev rest entry
termination_by ps _ => (sizeOf ps, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; simp_wf; omega)

def compileRepeatFixed (body : Pattern) : Nat → Nat → NfaBuildM Nat
  | 0, cur => return cur
  | n + 1, cur => do
    let entry ← compilePatToNfa body cur
    compileRepeatFixed body n entry
termination_by n _ => (sizeOf body + 1, n)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega

def compileRepeatOpt (body : Pattern) (finalExit : Nat) : Nat → Nat → NfaBuildM Nat
  | 0, cur => return cur
  | n + 1, cur => do
    let bStart ← compilePatToNfa body cur
    let splitId ← emitInstr (.split bStart finalExit)
    compileRepeatOpt body finalExit n splitId
termination_by n _ => (sizeOf body + 1, n)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega
end

/-- Check if any NFA instruction is a word boundary assertion. -/
def nfaHasWordBoundary (instrs : Array NfaInstr) : Bool :=
  instrs.any fun
    | .assertWordBoundary _ _ => true
    | _ => false

/-- Compile a `Pattern` into a Thompson NFA when supported and within the state budget. -/
def compileNfa (pat : Pattern) (anchored : Bool) : Option Nfa :=
  match estimateNfaStates pat with
  | none => none
  | some _ =>
    let (startId, instrs) := (compilePatToNfa pat 0).run #[.accept]
    some {
      instrs := instrs
      start := startId
      anchoredStart := anchored
      hasWordBoundary := nfaHasWordBoundary instrs
    }

/-- Epsilon-closure for small NFAs (`≤ 128` states) using a zero-allocation 128-bit bitmask.
Returns `(accepted, curr, emptyStack)` so the caller can reuse `emptyStack`'s backing buffer. -/
def epsCloseSmall (instrs : @& Array NfaInstr)
    (atStart atEnd isWB : Bool) (fuel : Nat)
    (seenLo seenHi : UInt64) (stack curr : Array Nat) : Bool × Array Nat × Array Nat :=
  match fuel with
  | 0 => (false, curr, stack)
  | fuel' + 1 =>
    if hst : stack.size > 0 then
      let id := stack[stack.size - 1]
      let stack' := stack.pop
      let already :=
        if id < 64 then ((seenLo >>> id.toUInt64) &&& 1) == 1
        else if id < 128 then ((seenHi >>> (id - 64).toUInt64) &&& 1) == 1
        else true
      if already then
        epsCloseSmall instrs atStart atEnd isWB fuel' seenLo seenHi stack' curr
      else
        let (seenLo', seenHi') :=
          if id < 64 then (seenLo ||| (1 <<< id.toUInt64), seenHi)
          else (seenLo, seenHi ||| (1 <<< (id - 64).toUInt64))
        if hid : id < instrs.size then
          match instrs[id] with
          | .accept => (true, curr, stack')
          | .jump nxt =>
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' (stack'.push nxt) curr
          | .split a b =>
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' ((stack'.push b).push a) curr
          | .assertStart nxt =>
            let stack'' := if atStart then stack'.push nxt else stack'
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stack'' curr
          | .assertEnd nxt =>
            let stack'' := if atEnd then stack'.push nxt else stack'
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stack'' curr
          | .assertWordBoundary neg nxt =>
            let stack'' := if xor isWB neg then stack'.push nxt else stack'
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stack'' curr
          | .char _ _ | .any _ | .charClass _ _ =>
            epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stack' (curr.push id)
        else
          epsCloseSmall instrs atStart atEnd isWB fuel' seenLo' seenHi' stack' curr
    else
      (false, curr, stack)

/-- Step all consuming NFA states on character `ch`, collecting next states into `out`. -/
def stepNfaChars (instrs : @& Array NfaInstr) (ch : Char) (curr : @& Array Nat)
    (idx : Nat) (out : Array Nat) : Array Nat :=
  if h : idx < curr.size then
    let id := curr[idx]
    let out' :=
      if hid : id < instrs.size then
        match instrs[id] with
        | .char c nxt => if ch == c then out.push nxt else out
        | .any nxt => if !isLineTerminator ch then out.push nxt else out
        | .charClass cc nxt => if matchCompiledCharClass cc ch then out.push nxt else out
        | _ => out
      else out
    stepNfaChars instrs ch curr (idx + 1) out'
  else out
termination_by curr.size - idx

/-- Lockstep Thompson NFA execution for `≤ 128` states (zero `seen` array allocation,
reused scratch arrays, deterministic single-state fast path, strictly `O(|NFA| * |s|)`). -/
def runNfaSmall (nfa : @& Nfa) (s : @& String) : Bool :=
  let instrs := nfa.instrs
  let trackWB := nfa.hasWordBoundary
  let anchored := nfa.anchoredStart
  let rec go (pos : String.Pos.Raw) (prevIsWord : Bool) (seeds curr : Array Nat) : Bool :=
    let atStart := pos.byteIdx == 0
    if hat : pos.atEnd s then
      let isWB := if trackWB then prevIsWord else false
      let stack := if !anchored || atStart then seeds.push nfa.start else seeds
      let (accepted, _, _) := epsCloseSmall instrs atStart true isWB (stack.size + instrs.size * 2 + 2) 0 0 stack curr
      accepted
    else
      let ch := pos.get s
      let curIsWord := if trackWB then isAsciiWord ch else false
      have hlt : pos < pos.next s := String.Pos.Raw.lt_next s pos
      have hltByte : pos.byteIdx < (pos.next s).byteIdx := hlt
      have hltEnd : pos.byteIdx < s.utf8ByteSize := by
        simp only [String.Pos.Raw.atEnd, decide_eq_true_eq] at hat
        omega
      -- Zero-allocation single-state deterministic fast path for anchored patterns
      if anchored && !atStart && seeds.size == 1 then
        let id := seeds[0]!
        if hid : id < instrs.size then
          match instrs[id] with
          | .char c nxt =>
            if ch == c then go (pos.next s) curIsWord (seeds.set! 0 nxt) curr
            else false
          | .charClass cc nxt =>
            if matchCompiledCharClass cc ch then go (pos.next s) curIsWord (seeds.set! 0 nxt) curr
            else false
          | .any nxt =>
            if !isLineTerminator ch then go (pos.next s) curIsWord (seeds.set! 0 nxt) curr
            else false
          | _ =>
            let isWB := if trackWB then prevIsWord != curIsWord else false
            let (accepted, curr', emptyBuf) := epsCloseSmall instrs false false isWB (seeds.size + instrs.size * 2 + 2) 0 0 seeds curr
            if accepted then true
            else if curr'.isEmpty then false
            else
              let nextSeeds := stepNfaChars instrs ch curr' 0 emptyBuf
              go (pos.next s) curIsWord nextSeeds (curr'.shrink 0)
        else false
      else
        let isWB := if trackWB then prevIsWord != curIsWord else false
        let stack := if !anchored || atStart then seeds.push nfa.start else seeds
        let (accepted, curr', emptyBuf) := epsCloseSmall instrs atStart false isWB (stack.size + instrs.size * 2 + 2) 0 0 stack curr
        if accepted then true
        else if anchored && curr'.isEmpty then false
        else
          let nextSeeds := stepNfaChars instrs ch curr' 0 emptyBuf
          go (pos.next s) curIsWord nextSeeds (curr'.shrink 0)
  termination_by s.utf8ByteSize - pos.byteIdx
  go ⟨0⟩ false (Array.mkEmpty 8) (Array.mkEmpty 8)

/-- Epsilon-closure for larger NFAs (`> 128` states) using a generation-stamped `seen` array.
Returns `(accepted, seen, curr, emptyStack)` for zero-allocation buffer reuse. -/
def epsCloseLarge (instrs : @& Array NfaInstr)
    (atStart atEnd isWB : Bool) (gen : Nat) (fuel : Nat)
    (seen stack curr : Array Nat) : Bool × Array Nat × Array Nat × Array Nat :=
  match fuel with
  | 0 => (false, seen, curr, stack)
  | fuel' + 1 =>
    if hst : stack.size > 0 then
      let id := stack[stack.size - 1]
      let stack' := stack.pop
      if hid : id < seen.size then
        if seen[id] == gen then
          epsCloseLarge instrs atStart atEnd isWB gen fuel' seen stack' curr
        else
          let seen' := seen.set id gen
          if hin : id < instrs.size then
            match instrs[id] with
            | .accept => (true, seen', curr, stack')
            | .jump nxt =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' (stack'.push nxt) curr
            | .split a b =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' ((stack'.push b).push a) curr
            | .assertStart nxt =>
              let stack'' := if atStart then stack'.push nxt else stack'
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack'' curr
            | .assertEnd nxt =>
              let stack'' := if atEnd then stack'.push nxt else stack'
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack'' curr
            | .assertWordBoundary neg nxt =>
              let stack'' := if xor isWB neg then stack'.push nxt else stack'
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack'' curr
            | .char _ _ | .any _ | .charClass _ _ =>
              epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack' (curr.push id)
          else
            epsCloseLarge instrs atStart atEnd isWB gen fuel' seen' stack' curr
      else
        epsCloseLarge instrs atStart atEnd isWB gen fuel' seen stack' curr
    else
      (false, seen, curr, stack)

/-- Lockstep Thompson NFA execution for NFAs with `> 128` states (`O(|NFA| * |s|)`). -/
def runNfaLarge (nfa : @& Nfa) (s : @& String) : Bool :=
  let instrs := nfa.instrs
  let trackWB := nfa.hasWordBoundary
  let anchored := nfa.anchoredStart
  let rec go (pos : String.Pos.Raw) (prevIsWord : Bool) (gen : Nat)
      (seen seeds curr : Array Nat) : Bool :=
    let atStart := pos.byteIdx == 0
    if hat : pos.atEnd s then
      let isWB := if trackWB then prevIsWord else false
      let stack := if !anchored || atStart then seeds.push nfa.start else seeds
      let (accepted, _, _, _) := epsCloseLarge instrs atStart true isWB gen (stack.size + instrs.size * 2 + 2) seen stack curr
      accepted
    else
      let ch := pos.get s
      let curIsWord := if trackWB then isAsciiWord ch else false
      let isWB := if trackWB then prevIsWord != curIsWord else false
      let stack := if !anchored || atStart then seeds.push nfa.start else seeds
      let (accepted, seen', curr', emptyBuf) := epsCloseLarge instrs atStart false isWB gen (stack.size + instrs.size * 2 + 2) seen stack curr
      if accepted then true
      else if anchored && curr'.isEmpty then false
      else
        let nextSeeds := stepNfaChars instrs ch curr' 0 emptyBuf
        have hlt : pos < pos.next s := String.Pos.Raw.lt_next s pos
        have hltByte : pos.byteIdx < (pos.next s).byteIdx := hlt
        have hltEnd : pos.byteIdx < s.utf8ByteSize := by
          simp only [String.Pos.Raw.atEnd, decide_eq_true_eq] at hat
          omega
        go (pos.next s) curIsWord (gen + 1) seen' nextSeeds (curr'.shrink 0)
  termination_by s.utf8ByteSize - pos.byteIdx
  go ⟨0⟩ false 1 (Array.replicate instrs.size 0) (Array.mkEmpty 8) (Array.mkEmpty 8)

/-- Run a compiled Thompson NFA against `s` in worst-case `O(|NFA| * |s|)` time. -/
@[inline] def runNfa (nfa : @& Nfa) (s : @& String) : Bool :=
  if nfa.instrs.size ≤ 128 then runNfaSmall nfa s else runNfaLarge nfa s

/-- Parse an ECMA-262 regular expression pattern string and compile its Thompson NFA when supported. -/
def compile (source : String) : Except String Compiled := do
  let chars := source.toList.toArray
  let init : ParseState := { chars, pos := 0, nextGroup := 1 }
  let fuel := (chars.size + 2) * 4 + 16
  let (pat, finalSt) ← (parseAlt fuel).run init
  if finalSt.pos ≠ chars.size then
    throw s!"unexpected character at position {finalSt.pos} in pattern '{source}'"
  let anchored := mustStartAtZero pat
  let nfa? := compileNfa pat anchored
  return {
    source
    pattern := pat
    groupCount := finalSt.nextGroup
    patSize := patternSize pat
    anchoredStart := anchored
    nfa? := nfa?
  }

/-! ### Total Backtracking Matcher -/

structure MatchState where
  pos : Nat
  captures : Array (Option (Nat × Nat))
  deriving DecidableEq, Hashable

instance : LawfulHashable MatchState :=
  ⟨fun _ _ h => by rw [eq_of_beq h]⟩

/-- Cap on deduplicated backtracking frontier size (prevents exponential ReDoS on nested
quantifiers with lookarounds/backreferences such as `(?=a)(a+)+b`). -/
def maxBacktrackStates : Nat := 512

/-- Deduplicate `MatchState`s preserving order and capping cardinality at `maxBacktrackStates`. -/
def dedupMatchStates (sts : List MatchState) : List MatchState :=
  match sts with
  | [] | [_] => sts
  | [a, b] => if a == b then [a] else [a, b]
  | _ =>
    let rec go (seen : Std.HashSet MatchState) (count : Nat) (acc : List MatchState) :
        List MatchState → List MatchState
      | [] => acc.reverse
      | s :: rest =>
        if count ≥ maxBacktrackStates then acc.reverse
        else
          let (present, seen') := seen.containsThenInsert s
          if present then go seen' count acc rest
          else go seen' (count + 1) (s :: acc) rest
    go (Std.HashSet.emptyWithCapacity (min sts.length maxBacktrackStates)) 0 [] sts

def isWordAt (chars : Array Char) (pos : Nat) : Bool :=
  match chars[pos]? with
  | some c => isAsciiWord c
  | none => false

def isWordBoundaryAt (chars : Array Char) (pos : Nat) : Bool :=
  let leftWord := if pos == 0 then false else isWordAt chars (pos - 1)
  let rightWord := isWordAt chars pos
  leftWord != rightWord

/--
Return candidate resulting states after matching `pat` starting at `st` in `chars`.
Bounded by `fuel` for totality; deduplicates `(pos, captures)` states at every alternation,
sequence, and repetition frontier to prevent exponential ReDoS blowup.
-/
def matchStep (chars : Array Char) (fuel : Nat) (pat : Pattern) (st : MatchState) :
    List MatchState :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match pat with
    | .empty => [st]
    | .char c =>
      match chars[st.pos]? with
      | some ch => if ch == c then [{ st with pos := st.pos + 1 }] else []
      | none => []
    | .any =>
      match chars[st.pos]? with
      | some ch => if !isLineTerminator ch then [{ st with pos := st.pos + 1 }] else []
      | none => []
    | .charClass neg atoms =>
      match chars[st.pos]? with
      | some ch =>
        if matchCharClass neg atoms ch then [{ st with pos := st.pos + 1 }] else []
      | none => []
    | .anchorStart =>
      if st.pos == 0 then [st] else []
    | .anchorEnd =>
      if st.pos == chars.size then [st] else []
    | .wordBoundary neg =>
      let b := isWordBoundaryAt chars st.pos
      if xor b neg then [st] else []
    | .seq ps => matchSeqList chars fuel' ps [st]
    | .alt lhs rhs =>
      dedupMatchStates (matchStep chars fuel' lhs st ++ matchStep chars fuel' rhs st)
    | .group none body =>
      matchStep chars fuel' body st
    | .group (some idx) body =>
      let startPos := st.pos
      dedupMatchStates <| (matchStep chars fuel' body st).map fun st' =>
        let caps := if idx < st'.captures.size then st'.captures.set! idx (some (startPos, st'.pos)) else st'.captures
        { st' with captures := caps }
    | .backref idx =>
      match st.captures[idx]? with
      | some (some (s, e)) =>
        let len := e - s
        if st.pos + len ≤ chars.size then
          let ok := Id.run do
            let mut matched := true
            for i in [:len] do
              if chars[s + i]! != chars[st.pos + i]! then
                matched := false
                break
            return matched
          if ok then [{ st with pos := st.pos + len }] else []
        else []
      | _ => [st]
    | .lookahead pos body =>
      let matched := !(matchStep chars fuel' body st).isEmpty
      if matched == pos then [st] else []
    | .lookbehind pos body =>
      let matched := Id.run do
        for start in [:st.pos + 1] do
          let res := matchStep chars fuel' body { st with pos := start }
          if res.any (fun r => r.pos == st.pos) then
            return true
        return false
      if matched == pos then [st] else []
    | .repeat body min max greedy =>
      matchRepeatFrontier chars fuel' body min max greedy 0 [st] []
where
  matchSeqList (chars : Array Char) (fuel : Nat) (ps : List Pattern) (sts : List MatchState) :
      List MatchState :=
    match fuel, ps with
    | 0, _ => []
    | _, [] => sts
    | fuel' + 1, p :: rest =>
      let next := dedupMatchStates (sts.flatMap (matchStep chars fuel' p))
      if next.isEmpty then []
      else matchSeqList chars fuel' rest next
  matchRepeatFrontier (chars : Array Char) (fuel : Nat) (body : Pattern)
      (min : Nat) (max : Option Nat) (greedy : Bool) (count : Nat)
      (frontier : List MatchState) (results : List MatchState) :
      List MatchState :=
    match fuel with
    | 0 => dedupMatchStates results
    | fuel' + 1 =>
      if frontier.isEmpty then dedupMatchStates results
      else
        let results' :=
          if count ≥ min then
            if greedy then dedupMatchStates (frontier ++ results)
            else dedupMatchStates (results ++ frontier)
          else results
        let canMore := match max with | none => true | some m => count < m
        if !canMore then results'
        else
          let next := dedupMatchStates <| frontier.flatMap fun s =>
            let stepped := matchStep chars fuel' body s
            -- Guard against zero-length infinite repetitions once minimum is met
            if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s.pos)
            else stepped
          if next.isEmpty then results'
          else if count < min && next == frontier then
            -- Zero-width fixed point: repeating `body` up to `min` leaves `frontier` unchanged.
            match max with
            | some m => if min ≤ m then frontier else []
            | none => frontier
          else
            matchRepeatFrontier chars fuel' body min max greedy (count + 1) next results'

/-- Check whether compiled regex `r` matches any substring of `s` (ECMA-262 unanchored search).
Uses the `O(|NFA| * |s|)` zero-allocation lockstep Thompson NFA whenever compiled, falling back
to the bounded backtracking matcher only for backreferences, lookarounds, or huge bounded repeats. -/
def isMatch (r : Compiled) (s : String) : Bool :=
  match r.nfa? with
  | some nfa => runNfa nfa s
  | none =>
    let chars := s.toList.toArray
    let initCaps : Array (Option (Nat × Nat)) := Array.replicate (r.groupCount + 1) none
    let fuel := (chars.size + r.patSize + 4) * 16 + 256
    if r.anchoredStart then
      !(matchStep chars fuel r.pattern { pos := 0, captures := initCaps }).isEmpty
    else
      Id.run do
        for start in [:chars.size + 1] do
          let res := matchStep chars fuel r.pattern { pos := start, captures := initCaps }
          if !res.isEmpty then
            return true
        return false

/-- Compile and match pattern `pat` against string `s`. Returns `false` if `pat` is invalid. -/
def test (pat : String) (s : String) : Bool :=
  match compile pat with
  | .ok r => isMatch r s
  | .error _ => false

/-- Proof that `test` agrees with `compile` + `isMatch`. -/
theorem test_eq_isMatch {pat : String} {r : Compiled} (hc : compile pat = .ok r) (s : String) :
    test pat s = isMatch r s := by
  simp [test, hc]

end Regex

end Jsonschema
