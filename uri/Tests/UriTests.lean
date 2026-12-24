import Uri

namespace UriTests

def checkEq (label actual expected : String) : IO Bool := do
  if actual == expected then
    return true
  else
    IO.println s!"  FAIL [{label}]: expected '{expected}', got '{actual}'"
    return false

def runCases (group : String) (cases : List (String × String × String)) : IO (Nat × Nat) := do
  let mut passed := 0
  let mut failed := 0
  for (label, actual, expected) in cases do
    if ← checkEq s!"{group}: {label}" actual expected then
      passed := passed + 1
    else
      failed := failed + 1
  return (passed, failed)

def main : IO UInt32 := do
  let base := "http://a/b/c/d;p?q"

  -- RFC 3986 §5.4.1 Normal Examples
  let normalExamples : List (String × String) := [
    ("g:h",           "g:h"),
    ("g",             "http://a/b/c/g"),
    ("./g",           "http://a/b/c/g"),
    ("g/",            "http://a/b/c/g/"),
    ("/g",            "http://a/g"),
    ("//g",           "http://g"),
    ("?y",            "http://a/b/c/d;p?y"),
    ("g?y",           "http://a/b/c/g?y"),
    ("#s",            "http://a/b/c/d;p?q#s"),
    ("g#s",           "http://a/b/c/g#s"),
    ("g?y#s",         "http://a/b/c/g?y#s"),
    (";x",            "http://a/b/c/;x"),
    ("g;x",           "http://a/b/c/g;x"),
    ("g;x?y#s",       "http://a/b/c/g;x?y#s"),
    ("",              "http://a/b/c/d;p?q"),
    (".",             "http://a/b/c/"),
    ("./",            "http://a/b/c/"),
    ("..",            "http://a/b/"),
    ("../",           "http://a/b/"),
    ("../g",          "http://a/b/g"),
    ("../..",         "http://a/"),
    ("../../",        "http://a/"),
    ("../../g",       "http://a/g")
  ]

  -- RFC 3986 §5.4.2 Abnormal Examples
  let abnormalExamples : List (String × String) := [
    ("../../../g",    "http://a/g"),
    ("../../../../g", "http://a/g"),
    ("/./g",          "http://a/g"),
    ("/../g",         "http://a/g"),
    ("g.",            "http://a/b/c/g."),
    (".g",            "http://a/b/c/.g"),
    ("g..",           "http://a/b/c/g.."),
    ("..g",           "http://a/b/c/..g"),
    ("./../g",        "http://a/b/g"),
    ("./g/.",         "http://a/b/c/g/"),
    ("g/./h",         "http://a/b/c/g/h"),
    ("g/../h",        "http://a/b/c/h"),
    ("g;x=1/./y",     "http://a/b/c/g;x=1/y"),
    ("g;x=1/../y",    "http://a/b/c/y"),
    ("g?y/./x",       "http://a/b/c/g?y/./x"),
    ("g?y/../x",      "http://a/b/c/g?y/../x"),
    ("g#s/./x",       "http://a/b/c/g#s/./x"),
    ("g#s/../x",      "http://a/b/c/g#s/../x"),
    ("http:g",        "http:g")
  ]

  -- RFC 3986 §6.2.2 & §6.2.3 Normalization
  let normExamples : List (String × String × String) := [
    ("case-insensitive scheme",
      Uri.normalize "hTtP://example.com/foo",
      "http://example.com/foo"),
    ("case-insensitive host",
      Uri.normalize "http://exAmpLe.com/foo",
      "http://example.com/foo"),
    ("case-sensitive path",
      Uri.normalize "hTtP://exAmpLe.com/case-SENSITIVE",
      "http://example.com/case-SENSITIVE"),
    ("case-sensitive userinfo",
      Uri.normalize "http://User:Pass@ExAmpLe.Com:80/Path",
      "http://User:Pass@example.com/Path"),
    ("uppercase percent escapes",
      Uri.normalize "http://example.com/escapes/a%c2%b1b",
      "http://example.com/escapes/a%C2%B1b"),
    ("decode unreserved %7E",
      Uri.normalize "http://example.com/unreserved/%7Efoo",
      "http://example.com/unreserved/~foo"),
    ("decode unreserved in host + lowercase",
      Uri.normalize "http://ex%41mpLe.com/x",
      "http://example.com/x"),
    ("decode percent-encoded dot segments",
      Uri.normalize "http://example.com/a/%2e%2e/b",
      "http://example.com/b"),
    ("dot segments",
      Uri.normalize "http://example.com/a/b/../c/./d",
      "http://example.com/a/c/d"),
    ("default port http:80",
      Uri.normalize "http://example.com:80/default/port",
      "http://example.com/default/port"),
    ("default port https:443",
      Uri.normalize "https://example.com:443/default/port",
      "https://example.com/default/port"),
    ("non-default port kept",
      Uri.normalize "http://example.com:8080/port",
      "http://example.com:8080/port"),
    ("empty port stripped",
      Uri.normalize "http://example.com:/empty",
      "http://example.com/empty"),
    ("IPv6 host lowercased + default port stripped",
      Uri.normalize "http://[2001:DB8::1]:80/v6",
      "http://[2001:db8::1]/v6"),
    ("tag URI preserves case in path",
      Uri.normalize "tag:BOWTIE.REPORT,2023-11:id",
      "tag:BOWTIE.REPORT,2023-11:id"),
    ("urn preserved",
      Uri.normalize "urn:example:schema#frag",
      "urn:example:schema#frag"),
    ("normalizeBase strips fragment",
      Uri.normalizeBase "hTtP://exAmpLe.com:80/a/b/../c#frag",
      "http://example.com/a/c"),
    ("percentDecode UTF-8",
      Uri.percentDecode "%C3%A9%20%5E",
      "é ^"),
    ("percentEncodeFragment preserves pointer slash and encodes space/caret",
      Uri.percentEncodeFragment "/a b/^c",
      "/a%20b/%5Ec"),
    ("typed join + builders",
      toString ((Uri.parse "http://example.com/dir/index.html").join "../x?k=1#frag" |>.withoutFragment),
      "http://example.com/x?k=1")
  ]

  let (p1, f1) ← runCases "RFC3986 §5.4.1" (normalExamples.map fun (r, e) => (r, Uri.resolve base r, e))
  let (p2, f2) ← runCases "RFC3986 §5.4.2" (abnormalExamples.map fun (r, e) => (r, Uri.resolve base r, e))
  let (p3, f3) ← runCases "RFC3986 §6.2" normExamples

  let totalPassed := p1 + p2 + p3
  let totalFailed := f1 + f2 + f3
  IO.println s!"=== Uri Package Test Results ==="
  IO.println s!"  RFC 3986 §5.4.1 (normal)  : {p1} passed, {f1} failed"
  IO.println s!"  RFC 3986 §5.4.2 (abnormal): {p2} passed, {f2} failed"
  IO.println s!"  RFC 3986 §6.2 & percent   : {p3} passed, {f3} failed"
  IO.println s!"TOTAL: {totalPassed} passed, {totalFailed} failed"
  if totalFailed == 0 then return 0 else return 1

end UriTests

def main : IO UInt32 := UriTests.main
