module

public import JsonschemaInterop.Plausible.Data
public import JsonschemaInterop.Plausible.FromSchema
public import JsonschemaInterop.Plausible.Schemas

/-!
# `JsonschemaInterop.Plausible` — `hypothesis-jsonschema`-Style Property-Based Testing Bridge

Re-exports the complete `Plausible` bridge under `JsonschemaInterop.PlausibleBridge`:

- `JsonschemaInterop.Plausible.Data`: `Arbitrary` and `Shrinkable` instances for `Decimal`,
  `PosDecimal`, `SimpleType`, `TypeConstraint`, `UniqueStrings`, `RegexPattern`, `JsonPointer`,
  `Url.RFC3986.Reference`, `UriRef`, dialect identifier wrappers, and recursive `Value` (with deep structural
  shrinking).
- `JsonschemaInterop.Plausible.FromSchema`: `hypothesis-jsonschema`-style schema-directed instance
  generation (`fromSchema`, `fromV1Schema`, `fromCoreSchema`, `fromSchemaJson`), regex-AST string
  synthesis (`genStringForPattern` / `genStringForRegex`), exact rational-grid numeric synthesis
  (`genNumberForObj`), proof-carrying generation (`fromSchemaCertified`, `fromDraft202012Certified`,
  `fromDraft202012CertifiedRec`, `fromV1Certified`, `fromV1CertifiedRec`), `SampleableExt` /
  `Shrinkable` for `ValidatedInstance`, `{ v : Value // Draft202012.ValidatesClosed s v }`, and
  `{ v : Value // V1.ValidatesClosed s v }` (unlocking Plausible's `subtypeVarTestable` directly on
  `∀ v : Value, Draft202012.ValidatesClosed s v → P v`!), and formal kernel soundness theorems
  (`lowerIndexBound_sound`, `upperIndexBound_sound`, `genStringOfLen_sound`,
  `genStringForRegex_sound`, `fromCompiledValidator_sound`, `fromCoreSchema_sound`,
  `fromSchema_sound`, `fromV1Schema_sound`, `fromSchemaJson_sound`, `genForSimpleType_sound`).
- `JsonschemaInterop.Plausible.Schemas`: Full recursive valid schema generators (`Arbitrary`,
  `ArbitraryFueled`, `Shrinkable`) for `Draft202012.Schema`, `V1.Schema`, and core `Schema`, plus
  guaranteed-satisfiable recursive schema generators (`genSatisfiableDraft202012Schema`,
  `genSatisfiableV1Schema`).
-/
