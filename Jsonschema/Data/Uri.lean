module

@[expose] public section

namespace Jsonschema

/-!
# RFC 3986 URI / RFC 3987 IRI Resolution

Pure Lean 4 URI/IRI parsing, percent-decoding, linear-time RFC 3986 §5.2.4 dot-segment removal,
reference resolution, and fragment handling used by JSON Schema `$id` and `$ref`.
-/

/--
Parsed RFC 3986 URI / RFC 3987 IRI reference.
-/
@[ext] structure Uri where
  scheme : Option String := none
  authority : Option String := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  deriving Repr, DecidableEq, Hashable, Inhabited

namespace Uri

def isSchemeFirst (c : Char) : Bool :=
  c.isAlpha

def isSchemeChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '+' || c == '-' || c == '.'

def hexDigitVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

def splitOnceGo (sep : Char) (before : List Char) : List Char → Option (String × String)
  | [] => none
  | c :: rest =>
    if c == sep then
      some (String.ofList before.reverse, String.ofList rest)
    else
      splitOnceGo sep (c :: before) rest

def splitOnce (s : String) (sep : Char) : Option (String × String) :=
  splitOnceGo sep [] s.toList

/-- Split a URI string at the first `'#'` into `(withoutFragment, fragment?)`. -/
def splitFragment (s : String) : String × Option String :=
  match splitOnce s '#' with
  | some (base, frag) => (base, some frag)
  | none => (s, none)

/-- Return the URI without any `'#'` fragment component. -/
def stripFragment (s : String) : String :=
  (splitFragment s).1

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

def parseScheme (s : String) : Option (String × String) :=
  match splitOnce s ':' with
  | none => none
  | some (cand, rest) =>
    match cand.toList with
    | [] => none
    | c :: cs =>
      if isSchemeFirst c && cs.all isSchemeChar then
        some (cand, rest)
      else
        none

def hasPrefix (s p : String) : Bool :=
  p.toList.isPrefixOf s.toList

def dropChars (s : String) (n : Nat) : String :=
  String.ofList (s.toList.drop n)

/-- Parse a URI / IRI reference into its RFC 3986 components. -/
def parse (s : String) : Uri :=
  let (beforeFrag, fragment) := splitFragment s
  let (beforeQuery, query) :=
    match splitOnce beforeFrag '?' with
    | some (b, q) => (b, some q)
    | none => (beforeFrag, none)
  let (scheme, afterScheme) :=
    match parseScheme beforeQuery with
    | some (sc, r) => (some sc, r)
    | none => (none, beforeQuery)
  let (authority, path) :=
    if hasPrefix afterScheme "//" then
      let rest := dropChars afterScheme 2
      match splitOnce rest '/' with
      | some (auth, p) => (some auth, "/" ++ p)
      | none => (some rest, "")
    else
      (none, afterScheme)
  { scheme, authority, path, query, fragment }

/-- Format a parsed `Uri` back into a string per RFC 3986 §5.3. -/
def format (u : Uri) : String :=
  let s1 := match u.scheme with | some sc => sc ++ ":" | none => ""
  let s2 := match u.authority with | some auth => "//" ++ auth | none => ""
  let s3 := u.path
  let s4 := match u.query with | some q => "?" ++ q | none => ""
  let s5 := match u.fragment with | some f => "#" ++ f | none => ""
  s1 ++ s2 ++ s3 ++ s4 ++ s5

def takeUntilSlash : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, '/' :: rest => (acc.reverse, '/' :: rest)
  | acc, c :: rest => takeUntilSlash (c :: acc) rest

/-- RFC 3986 §5.2.4 `remove_dot_segments`, operating in `O(N)` directly on `List Char`. -/
def removeDotSegments (input : String) : String :=
  let rec step (fuel : Nat) (inp : List Char) (out : List (List Char)) : String :=
    match fuel with
    | 0 => String.ofList out.reverse.flatten
    | fuel' + 1 =>
      match inp with
      | [] => String.ofList out.reverse.flatten
      | '.' :: '.' :: '/' :: rest => step fuel' rest out
      | '.' :: '/' :: rest => step fuel' rest out
      | '/' :: '.' :: '/' :: rest => step fuel' ('/' :: rest) out
      | ['/', '.'] => step fuel' ['/'] out
      | '/' :: '.' :: '.' :: '/' :: rest =>
        let out' := match out with | [] => [] | _ :: tl => tl
        step fuel' ('/' :: rest) out'
      | ['/', '.', '.'] =>
        let out' := match out with | [] => [] | _ :: tl => tl
        step fuel' ['/'] out'
      | ['.'] | ['.', '.'] => step fuel' [] out
      | '/' :: rest =>
        let (segBody, rem) := takeUntilSlash [] rest
        step fuel' rem (('/' :: segBody) :: out)
      | c :: rest =>
        let (segBody, rem) := takeUntilSlash [c] rest
        step fuel' rem (segBody :: out)
  let cs := input.toList
  step (cs.length + 4) cs []

/-- RFC 3986 §5.2.3 `merge`. -/
def mergePaths (baseAuth : Option String) (basePath refPath : String) : String :=
  if baseAuth.isSome && basePath.isEmpty then
    "/" ++ refPath
  else
    -- Remove everything after the last '/' in basePath (or all of basePath if no '/')
    let revChars := basePath.toList.reverse
    let rec dropUntilSlash : List Char → List Char
      | [] => []
      | '/' :: rest => '/' :: rest
      | _ :: rest => dropUntilSlash rest
    let prefixPath := String.ofList (dropUntilSlash revChars).reverse
    prefixPath ++ refPath

/-- RFC 3986 §5.2.2 strict reference resolution: resolve `refStr` against `baseStr`. -/
def resolve (baseStr refStr : String) : String :=
  let r := parse refStr
  let b := parse baseStr
  let t : Uri :=
    if r.scheme.isSome then
      { scheme := r.scheme
        authority := r.authority
        path := removeDotSegments r.path
        query := r.query
        fragment := r.fragment }
    else
      let (auth, path, query) :=
        if r.authority.isSome then
          (r.authority, removeDotSegments r.path, r.query)
        else if r.path.isEmpty then
          let q := if r.query.isSome then r.query else b.query
          (b.authority, b.path, q)
        else
          let p :=
            if hasPrefix r.path "/" then
              removeDotSegments r.path
            else
              removeDotSegments (mergePaths b.authority b.path r.path)
          (b.authority, p, r.query)
      { scheme := b.scheme
        authority := auth
        path := path
        query := query
        fragment := r.fragment }
  t.format

/-- Return whether a fragment string is a plain-name identifier (used by `$anchor` / `$dynamicAnchor`). -/
def isPlainNameFragment (frag : String) : Bool :=
  !frag.isEmpty && !hasPrefix frag "/"

/-- Return whether a URI string is absolute (has a scheme). -/
def isAbsolute (s : String) : Bool :=
  (parse s).scheme.isSome

private theorem splitOnceGo_fst_no_sep {sep : Char} {before cs : List Char} {a b : String}
    (hb : sep ∉ before) (h : splitOnceGo sep before cs = some (a, b)) :
    sep ∉ a.toList := by
  induction cs generalizing before with
  | nil => simp [splitOnceGo] at h
  | cons c rest ih =>
    unfold splitOnceGo at h
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rw [String.toList_ofList]
      intro hm
      exact hb (List.mem_reverse.mp hm)
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (by intro hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm; exact hc rfl; exact hb hm) h

private theorem splitOnceGo_none_of_not_mem {sep : Char} {before cs : List Char}
    (hno : sep ∉ cs) : splitOnceGo sep before cs = none := by
  induction cs generalizing before with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ sep := fun h => hno (h ▸ List.mem_cons_self)
    have hrest : sep ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [splitOnceGo, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

theorem stripFragment_no_hash (s : String) : '#' ∉ (stripFragment s).toList := by
  unfold stripFragment splitFragment
  cases h : splitOnce s '#' with
  | none =>
    intro hmem
    unfold splitOnce at h
    have hcontra : ∀ (before cs : List Char), '#' ∈ cs → splitOnceGo '#' before cs ≠ none := by
      intro before cs hm
      induction cs generalizing before with
      | nil => cases hm
      | cons c rest ih =>
        unfold splitOnceGo
        by_cases hc : c = '#'
        · subst hc; simp
        · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
          cases hm with
          | head => exact absurd rfl hc
          | tail _ hmr => exact ih (c :: before) hmr
    exact hcontra [] s.toList hmem h
  | some p =>
    rcases p with ⟨a, b⟩
    exact splitOnceGo_fst_no_sep (by simp) h

theorem stripFragment_of_no_hash {s : String} (hno : '#' ∉ s.toList) :
    stripFragment s = s := by
  unfold stripFragment splitFragment splitOnce
  rw [splitOnceGo_none_of_not_mem hno]

/-- `Uri.stripFragment` is idempotent on all strings. -/
theorem stripFragment_idempotent (s : String) :
    stripFragment (stripFragment s) = stripFragment s :=
  stripFragment_of_no_hash (stripFragment_no_hash s)

theorem splitFragment_fst_eq_stripFragment (s : String) :
    (splitFragment s).1 = stripFragment s := rfl

theorem removeDotSegments_empty : removeDotSegments "" = "" := rfl

theorem parse_empty : parse "" = {} := rfl

theorem format_empty : format {} = "" := rfl

theorem resolve_empty_empty : resolve "" "" = "" := rfl

end Uri

end Jsonschema
