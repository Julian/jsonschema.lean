# jsonschema.lean

[![Build status](https://github.com/Julian/jsonschema.lean/workflows/CI/badge.svg)](https://github.com/Julian/jsonschema.lean/actions?query=workflow%3ACI)
[![pre-commit.ci status](https://results.pre-commit.ci/badge/github/Julian/jsonschema.lean/main.svg)](https://results.pre-commit.ci/latest/github/Julian/jsonschema.lean/main)

`jsonschema.lean` is a formally verified implementation of [JSON Schema](https://json-schema.org) in Lean, supporting Draft2020-12 and v1.

## Quick Start

``` lean
import Jsonschema

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize

def userSchema : Draft202012.Schema := schema%
  object {
    age : integer { ≥ 0 }
  }

def validateExample : Except String Bool := do
  let instanceJson ← Lean.Json.parse "{\"age\": 42}"
  (Draft202012.compile userSchema).isValidJson instanceJson
```

## Architecture

- **Core package (`Jsonschema`)**: Lean 4 runtime validator (depending only on `lean-url` and `UnicodeBasic`), dialect-typed ASTs (`Draft202012.Schema`, `V1.Schema`), `schema%` compile-time DSL, verified lockstep Thompson NFA regex engine (`RegexProofs`), guardedness termination (`jsonschema_wf`), and multi-tier verified optimizing compiler (`Optimize.*`, `Eval.*`).
- **Meta-theory & ecosystem package (`interop/`, `JsonschemaInterop`)**: purely theoretical results not required to run the compiled validator — algebraic equivalence/subsumption laws, semantic quotients & Mathlib `BooleanAlgebra` (with Cantor incompleteness and computable `DecidableLE` / `DecidableEq` on the 28-keyword decidable sublattice via `Sat`), Cslib 17-keyword contextual equivalence, full abstraction & coarsest-congruence hierarchy, official Draft 2020-12 / v1 meta-schema self-validation, typed-AST adequacy, dialect separation & Cslib `LTS.Terminating`, production NFA ↔ Cslib `εNA` language equality, and Plausible / `hypothesis-jsonschema` property-based testing.

## Development & Verification

``` sh
# Build the library, proof tests (with whole-library axiom audit), test suite, and benchmarks
lake build --wfail Jsonschema ProofTests jsonschema_suite jsonschema_bench

# Replay compiled proofs independently through Lean's kernel checker
lake env leanexport Jsonschema > /tmp/jsonschema.ndjson && lake env leanchecker --from-export /tmp/jsonschema.ndjson
lake env leanexport ProofTests > /tmp/prooftests.ndjson && lake env leanchecker --from-export /tmp/prooftests.ndjson

# Run the full test suite (proof tests, JSON Schema Test Suite & differential checks)
lake test

# Run the verified optimizer benchmarks
lake exe jsonschema_bench

# Verify examples compile cleanly
lake env lean -DwarningAsError=true examples/basic.lean

# Build, kernel-check, lint & test the optional Mathlib + Cslib + Plausible bridge (interop/)
(cd interop && lake exe cache get && lake build --wfail JsonschemaInterop InteropTests interop_fuzz)
(cd interop && lake env leanexport JsonschemaInterop > /tmp/jsonschema_interop.ndjson && lake env leanchecker --from-export /tmp/jsonschema_interop.ndjson)
(cd interop && lake env leanexport InteropTests > /tmp/interop_tests.ndjson && lake env leanchecker --from-export /tmp/interop_tests.ndjson)
(cd interop && lake lint -- JsonschemaInterop)
(cd interop && lake test)
```
