# jsonschema.lean

[![Build status](https://github.com/Julian/jsonschema.lean/workflows/CI/badge.svg)](https://github.com/Julian/jsonschema.lean/actions?query=workflow%3ACI)
[![pre-commit.ci status](https://results.pre-commit.ci/badge/github/Julian/jsonschema.lean/main.svg)](https://results.pre-commit.ci/latest/github/Julian/jsonschema.lean/main)

`jsonschema.lean` is a formally verified implementation of [JSON Schema](https://json-schema.org) in Lean, supporting Draft2020-12 and v1.

## Quick Start

``` lean
import Jsonschema

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems

def userSchema : Draft202012.Schema := draft202012% r#"{
  "type": "object",
  "properties": { "age": { "type": "integer", "minimum": 0 } },
  "required": ["age"]
}"#

def validateExample : Except String Bool := do
  let instanceJson ← Lean.Json.parse "{\"age\": 42}"
  (Draft202012.compile userSchema).isValidJson instanceJson
```

## Development & Verification

``` sh
# Build the library, proof tests (with whole-library axiom audit), test suite, and benchmarks
lake build --wfail Jsonschema ProofTests jsonschema_suite jsonschema_bench

# Replay compiled proofs independently through Lean's kernel checker
lake env leanchecker --fresh Jsonschema
lake env leanchecker ProofTests

# Run the full test suite (proof tests, JSON Schema Test Suite & differential checks)
lake test

# Run the verified optimizer benchmarks
lake exe jsonschema_bench

# Verify examples compile cleanly
lake env lean -DwarningAsError=true examples/basic.lean

# Build, kernel-check, lint & test the optional Mathlib + Cslib + Plausible bridge (interop/)
(cd interop && lake exe cache get && lake build --wfail JsonschemaInterop InteropTests interop_fuzz)
(cd interop && lake env leanchecker JsonschemaInterop InteropTests)
(cd interop && lake lint -- JsonschemaInterop)
(cd interop && lake test)
```
