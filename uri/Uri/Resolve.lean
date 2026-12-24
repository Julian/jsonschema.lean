module

public import Uri.Normalize

@[expose] public section

namespace Uri

/-!
# RFC 3986 §5.2 Reference Resolution

Strict RFC 3986 §5.2.2 reference resolution with §5.2.3 path merging and §6.2.2/§6.2.3
normalization.
-/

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

/-- RFC 3986 §5.2.2 strict reference resolution + §6.2.2/§6.2.3 normalization on parsed `Uri`s. -/
def resolveUri (b r : Uri) : Uri :=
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
  normalizeUri t

/-- Resolve a relative or absolute reference string against a base `Uri`. -/
def join (base : Uri) (refStr : String) : Uri :=
  resolveUri base (parse refStr)

/-- RFC 3986 §5.2.2 strict reference resolution + §6.2.2/§6.2.3 normalization on strings:
resolve `refStr` against `baseStr`. -/
def resolve (baseStr refStr : String) : String :=
  (resolveUri (parse baseStr) (parse refStr)).format

end Uri
