module

public import Jsonschema.Data.Decimal
public import Jsonschema.Data.Value
public import Jsonschema.Data.Uri
public import Jsonschema.Data.Pointer
public import Jsonschema.Data.Unicode
public import Jsonschema.Data.Regex
public import Jsonschema.Data.RegexProofs
public import Jsonschema.Dialect
public import Jsonschema.Schema
public import Jsonschema.Schema.Types
public import Jsonschema.Schema.Draft202012
public import Jsonschema.Schema.V1
public import Jsonschema.Schema.DialectSchema
public import Jsonschema.Referencing.Metaschemas
public import Jsonschema.Referencing.Resource
public import Jsonschema.Referencing.Registry
public import Jsonschema.Spec.Annotations
public import Jsonschema.Spec.Semantics
public import Jsonschema.Spec.Properties
public import Jsonschema.Spec.Guarded
public import Jsonschema.Eval.Reference
public import Jsonschema.Eval.Decidable
public import Jsonschema.Optimize.AnnotationElision
public import Jsonschema.Optimize.Simplify
public import Jsonschema.Optimize.InlineRefs
public import Jsonschema.Optimize.CompiledIR
public import Jsonschema.Optimize.NodeTable
public import Jsonschema.Optimize.Compile
public import Jsonschema.Optimize.DialectSimplify
public import Jsonschema.Eval.Typed
public import Jsonschema.Draft202012
public import Jsonschema.V1
public import Jsonschema.Macro

/-!
# `Jsonschema` — Verified Pure Lean 4 JSON Schema Validator (Draft 2020-12 & v1)

Root umbrella module re-exporting the zero-dependency runtime validator and verified compiler:
- Core data representations & verified Thompson NFA regex engine (`Decimal`, `Value`, `Uri`, `JsonPointer`, `Unicode`, `Regex`, `RegexProofs`)
- Dialect-specific typed ASTs (`Draft202012.Schema`, `V1.Schema`, `DialectSchema`)
- Referencing & official meta-schema registry (`Resource`, `Registry`, `Metaschemas`)
- Declarative specification, structural invariants & guarded termination (`Spec.Annotations`, `Spec.Semantics`, `Spec.Properties`, `Spec.Guarded`)
- Multi-tier verified optimizing compiler & certified typed decoding (`Optimize.*`, `Eval.*`)
- Public dialect facades & compile-time schema literals (`Draft202012`, `V1`, `Macro`)

Purely theoretical results (semantic quotients & Boolean algebras, contextual equivalence & full
abstraction, SAT/subsumption decidability, official meta-schema self-validation & typed-AST
adequacy, and Mathlib/Cslib/Plausible ecosystem bridges) live in `interop/` (`JsonschemaInterop`).
-/
