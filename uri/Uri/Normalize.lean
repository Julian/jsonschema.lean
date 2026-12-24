module

public import Uri.Basic

@[expose] public section

namespace Uri

/-!
# RFC 3986 §5.2.4 Dot-Segment Removal & §6.2.2–§6.2.3 Normalization

Linear-time `remove_dot_segments`, syntax-based normalization (scheme/host case,
percent-encoding normalization, path dot-segment removal), and scheme-based default
port removal.
-/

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

/-- Well-known default ports per RFC 3986 §6.2.3 (scheme must already be lowercase). -/
def defaultPort? : Option String → Option String
  | some "http" => some "80"
  | some "https" => some "443"
  | some "ws" => some "80"
  | some "wss" => some "443"
  | some "ftp" => some "21"
  | _ => none

/-- Split authority `host[:port]` into `(host, port?)`, handling IPv6 `[...]` literals. -/
def splitHostPort (hostport : String) : String × Option String :=
  match hostport.toList with
  | '[' :: rest =>
    match splitOnceGo ']' ['['] rest with
    | some (bracketedPrefix, afterClose) =>
      let host := bracketedPrefix ++ "]"
      match afterClose.toList with
      | ':' :: portChars => (host, some (String.ofList portChars))
      | _ => (host, none)
    | none => (hostport, none)
  | _ =>
    match splitOnce hostport ':' with
    | some (h, p) => (h, some p)
    | none => (hostport, none)

/-- Normalize authority `[userinfo@]host[:port]` per RFC 3986 §6.2.2 & §6.2.3. -/
def normalizeAuthority (schemeLower : Option String) (auth : String) : String :=
  let (userinfoPrefix, hostport) :=
    match splitOnce auth '@' with
    | some (ui, hp) => (normalizePercent ui false ++ "@", hp)
    | none => ("", auth)
  let (rawHost, port?) := splitHostPort hostport
  let normHost := normalizePercent rawHost true
  let portSuffix :=
    match port? with
    | none => ""
    | some p =>
      if p.isEmpty || defaultPort? schemeLower == some p then ""
      else ":" ++ p
  userinfoPrefix ++ normHost ++ portSuffix

/-- Normalize a parsed `Uri` per RFC 3986 §6.2.2 (Syntax-Based) & §6.2.3 (Scheme-Based).
Preserves the `fragment` component verbatim for JSON Pointer / anchor decoding. -/
def normalizeUri (u : Uri) : Uri :=
  let schemeLower := u.scheme.map toAsciiLower
  let authNorm := u.authority.map (normalizeAuthority schemeLower)
  let pathNorm := removeDotSegments (normalizePercent u.path false)
  let queryNorm := u.query.map (fun q => normalizePercent q false)
  { scheme := schemeLower
    authority := authNorm
    path := pathNorm
    query := queryNorm
    fragment := u.fragment }

/-- Normalize a URI string per RFC 3986 §6.2.2 & §6.2.3 (preserving fragment verbatim). -/
def normalize (s : String) : String :=
  (normalizeUri (parse s)).format

/-- Strip any `'#'` fragment and normalize the base URI per RFC 3986 §6.2.2 & §6.2.3. -/
def normalizeBase (s : String) : String :=
  normalize (stripFragment s)

end Uri
