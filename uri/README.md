# uri.lean

Zero-dependency pure Lean 4 implementation of RFC 3986 (URI) and RFC 3987 (IRI) parsing,
formatting, percent-encoding/decoding, syntax & scheme-based normalization (§6.2.2–§6.2.3),
and reference resolution (§5.2).

Currently housed internally inside `jsonschema.lean` (`uri/`) and structured as a standalone
Lake package ready to be extracted to its own repository.

## Build & Test

```sh
lake build --wfail
lake test
```
