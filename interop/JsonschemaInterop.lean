module

public import JsonschemaInterop.Mathlib
public import JsonschemaInterop.Cslib
public import JsonschemaInterop.Plausible

/-!
# `JsonschemaInterop` — Unified Lean 4 Ecosystem Bridge (`Mathlib` + `Cslib` + `Plausible`)

Re-exports:
- `JsonschemaInterop.Mathlib`: Order theory, `BooleanAlgebra` (core `TotalSchemaQuot` and typed
  `Draft202012`/`V1` total quotients), `Decimal.toRat : Decimal → ℚ`, `Preorder Decimal`,
  `Fintype SimpleType`, `Finset` bridges, and Cantor's non-existence of `CompleteLattice`.
- `JsonschemaInterop.CslibBridge`: `HasWellFormed Value`, positive & negative `LawfulCongruence`
  (including full 17-keyword `SchemaAnnotEquiv` congruence), operational unindexed `LTS` linked to
  `GuardedInvariant` and `evalFuel`, `Acceptor`, and `Language.IsRegular` (including pure-regular
  `Regex.Pattern` compiled via Cslib's Thompson construction `RegularExpression.toEpsilonNA` and
  verified sound & complete against executable `Jsonschema.Regex.matchStep`).
- `JsonschemaInterop.Plausible`: `hypothesis-jsonschema`-style schema-directed instance generation
  (`fromSchema`, `fromV1Schema`, `fromSchemaCertified`, regex-AST & exact rational-grid synthesis),
  proof-carrying `SampleableExt` / `Shrinkable` on `ValidatedInstance` and `ValidatesClosed`,
  formal soundness theorems, and full recursive valid `Draft202012.Schema` / `V1.Schema` generators
  with structural shrinking.
-/
