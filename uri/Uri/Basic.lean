module

public import Uri.Percent

@[expose] public section

/-!
# RFC 3986 URI / RFC 3987 IRI Representation, Parsing & Formatting

Core `Uri` structure with RFC 3986 §3 component parsing, §5.3 recomposition,
fragment splitting/stripping, and immutable component builders.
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

instance : ToString Uri := ⟨Uri.format⟩

/-- Return whether a fragment string is a plain-name identifier (non-empty and not starting with `'/'`). -/
def isPlainNameFragment (frag : String) : Bool :=
  !frag.isEmpty && !hasPrefix frag "/"

/-- Return whether a URI string is absolute (has a scheme). -/
def isAbsolute (s : String) : Bool :=
  (parse s).scheme.isSome

def withScheme (u : Uri) (scheme : Option String) : Uri :=
  { u with scheme }

def withAuthority (u : Uri) (authority : Option String) : Uri :=
  { u with authority }

def withPath (u : Uri) (path : String) : Uri :=
  { u with path }

def withQuery (u : Uri) (query : Option String) : Uri :=
  { u with query }

def withoutQuery (u : Uri) : Uri :=
  { u with query := none }

def withFragment (u : Uri) (fragment : Option String) : Uri :=
  { u with fragment }

def withoutFragment (u : Uri) : Uri :=
  { u with fragment := none }

end Uri
