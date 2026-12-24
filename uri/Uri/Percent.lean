module

@[expose] public section

namespace Uri

/-!
# RFC 3986 Percent-Encoding & Normalization

UTF-8 percent-decoding, RFC 3986 §3.5 / RFC 6901 §6 fragment percent-encoding, and
RFC 3986 §6.2.2.2 percent-encoding normalization (decoding unreserved octets and
uppercasing hex digits).
-/

def hexDigitVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

def toAsciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def toAsciiLower (s : String) : String :=
  String.ofList (s.toList.map toAsciiLowerChar)

/-- RFC 3986 §2.3 unreserved octet: `ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreservedByte (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) ||
  (0x30 ≤ b && b ≤ 0x39) ||
  b == 0x2D || b == 0x2E || b == 0x5F || b == 0x7E

/-- Percent-decode UTF-8 octets in a URI component (e.g. `%5E` → `^`, `%C3%A9` → `é`). -/
def percentDecode (s : String) : String :=
  let chars := s.toList
  let rec go (cs : List Char) (bytes : ByteArray) : ByteArray :=
    match cs with
    | [] => bytes
    | '%' :: h1 :: h2 :: rest =>
      match hexDigitVal h1, hexDigitVal h2 with
      | some v1, some v2 =>
        go rest (bytes.push (v1 * 16 + v2))
      | _, _ =>
        let b := String.toUTF8 "%"
        go (h1 :: h2 :: rest) (bytes ++ b)
    | c :: rest =>
      let b := String.toUTF8 (String.singleton c)
      go rest (bytes ++ b)
  let bytes := go chars ByteArray.empty
  match String.fromUTF8? bytes with
  | some decoded => decoded
  | none => s

/-- Characters allowed unescaped in an RFC 3986 URI fragment (including `'/'` for JSON Pointer). -/
def isFragmentUnescaped (c : Char) : Bool :=
  c.isAlpha || c.isDigit ||
  c == '-' || c == '.' || c == '_' || c == '~' ||
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '=' ||
  c == ':' || c == '@' || c == '/' || c == '?'

/-- Percent-encode a string for use inside a URI fragment (RFC 3986 §3.5 / RFC 6901 §6). -/
def percentEncodeFragment (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) : String :=
    match cs with
    | [] => String.ofList acc.reverse
    | c :: rest =>
      if isFragmentUnescaped c && c.toNat < 128 then
        go rest (c :: acc)
      else
        let utf8 := String.toUTF8 (String.singleton c)
        let encoded := utf8.toList.foldl (fun a b =>
          let hi := hexCharUpper (b.toNat / 16)
          let lo := hexCharUpper (b.toNat % 16)
          lo :: hi :: '%' :: a) acc
        go rest encoded
  go s.toList []

/-- Normalize percent-encodings per RFC 3986 §6.2.2.2: decode percent-encoded unreserved octets
and uppercase hex digits in remaining percent-escapes. When `lowercaseHost` is true, also
lowercase ASCII letters (both literal and decoded unreserved), keeping escape hex uppercase. -/
def normalizePercentChars (lowercaseHost : Bool) : List Char → List Char
  | [] => []
  | '%' :: h1 :: h2 :: rest =>
    match hexDigitVal h1, hexDigitVal h2 with
    | some v1, some v2 =>
      let b : UInt8 := v1 * 16 + v2
      if isUnreservedByte b then
        let c := Char.ofNat b.toNat
        let c' := if lowercaseHost then toAsciiLowerChar c else c
        c' :: normalizePercentChars lowercaseHost rest
      else
        '%' :: hexCharUpper v1.toNat :: hexCharUpper v2.toNat ::
          normalizePercentChars lowercaseHost rest
    | _, _ =>
      '%' :: normalizePercentChars lowercaseHost (h1 :: h2 :: rest)
  | c :: rest =>
    let c' := if lowercaseHost then toAsciiLowerChar c else c
    c' :: normalizePercentChars lowercaseHost rest

def normalizePercent (s : String) (lowercaseHost : Bool := false) : String :=
  String.ofList (normalizePercentChars lowercaseHost s.toList)

end Uri
