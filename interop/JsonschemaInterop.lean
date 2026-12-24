module

public import JsonschemaInterop.Theory.DialectAgree
public import JsonschemaInterop.Theory.AnnotEquiv
public import JsonschemaInterop.Theory.FullAbstraction
public import JsonschemaInterop.Theory.MetaTheorems
public import JsonschemaInterop.Theory.MetaAdequacy
public import JsonschemaInterop.Theory.Theorems
public import JsonschemaInterop.Theory.Quotient
public import JsonschemaInterop.Theory.Sat
public import JsonschemaInterop.Mathlib
public import JsonschemaInterop.Cslib
public import JsonschemaInterop.Plausible

/-!
# `JsonschemaInterop` — JSON Schema Meta-Theory & Ecosystem Bridge (`Mathlib` + `Cslib` + `Plausible`)

Houses the purely theoretical / meta-theoretic results (not needed to run or verify the fast
compiled JSON Schema validator in core `Jsonschema`) alongside full Lean 4 ecosystem integration:

- `JsonschemaInterop.Theory.*`: Algebraic equivalence & subsumption laws (`Theorems`), semantic
  quotients & Boolean algebras (`Quotient`), 17-keyword annotation congruence (`AnnotEquiv`),
  full abstraction & strictness hierarchy (`FullAbstraction`), Draft 2020-12 / v1 agreement
  (`DialectAgree`), official meta-schema guardedness, self-validation, typed-AST adequacy &
  dialect separation (`MetaTheorems`, `MetaAdequacy`), and sound & complete 28-keyword SAT /
  subsumption / equivalence decision procedure (`Sat`).
- `JsonschemaInterop.Mathlib`: Order theory, `BooleanAlgebra` (core `TotalSchemaQuot`, typed
  `Draft202012`/`V1` total quotients, and computable `DecidableLE` / `DecidableEq` on the
  decidable-fragment sublattice `DecidableSchemaQuot`), `Set Value` meta-schema adequacy &
  dialect separation views, `Decimal.toRat : Decimal → ℚ`, `Preorder Decimal`, `Fintype SimpleType`,
  `Finset` bridges, and Cantor's non-existence of `CompleteLattice`.
- `JsonschemaInterop.CslibBridge`: `HasWellFormed Value`, positive & negative `LawfulCongruence`,
  full abstraction & coarsest-congruence characterization (`LocalExactObsEquiv`, `LocalObsEquiv`)
  directly over Cslib `HasContext`, operational unindexed `LTS` (`Bounded`, `Terminating`,
  `Acyclic` — instantiated on both official Draft 2020-12 and v1 meta-schemas), `Acceptor`,
  `Language.IsRegular`, and end-to-end exact language equality between the production lockstep
  Thompson NFA (`Regex.runNfa` / `Regex.isMatch`) and Cslib's `RegularExpression.toEpsilonNA`.
- `JsonschemaInterop.Plausible`: `hypothesis-jsonschema`-style schema-directed instance generation
  (`fromSchema`, `fromV1Schema`, `fromSchemaCertified`, regex-AST & exact rational-grid synthesis),
  proof-carrying `SampleableExt` / `Shrinkable` on `ValidatedInstance` and `ValidatesClosed`,
  formal soundness theorems, and full recursive valid `Draft202012.Schema` / `V1.Schema` generators
  with structural shrinking.
-/
