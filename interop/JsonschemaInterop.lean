module

public import JsonschemaInterop.Mathlib
public import JsonschemaInterop.Cslib

/-!
# `JsonschemaInterop` — Unified Lean 4 Ecosystem Bridge (`Mathlib` + `Cslib`)

Re-exports:
- `JsonschemaInterop.Mathlib`: Order theory, `BooleanAlgebra` (core `TotalSchemaQuot` and typed
  `Draft202012`/`V1` total quotients), `Decimal.toRat : Decimal → ℚ`, `Preorder Decimal`,
  `Fintype SimpleType`, `Finset` bridges, and Cantor's non-existence of `CompleteLattice`.
- `JsonschemaInterop.CslibBridge`: `HasWellFormed Value`, positive & negative `LawfulCongruence`
  (including full 17-keyword `SchemaAnnotEquiv` congruence), operational unindexed `LTS` linked to
  `GuardedInvariant` and `evalFuel`, `Acceptor`, and `Language.IsRegular` (including pure-regular
  `Regex.Pattern` compiled via Cslib's Thompson construction `RegularExpression.toEpsilonNA`).
-/
