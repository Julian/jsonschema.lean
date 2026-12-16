===============
jsonschema.lean
===============

|CI| |Precommit|

.. |CI| image:: https://github.com/Julian/jsonschema.lean/workflows/CI/badge.svg
  :alt: Build status
  :target: https://github.com/Julian/jsonschema.lean/actions?query=workflow%3ACI

.. |Precommit| image:: https://results.pre-commit.ci/badge/github/Julian/jsonschema.lean/main.svg
   :alt: pre-commit.ci status
   :target: https://results.pre-commit.ci/latest/github/Julian/jsonschema.lean/main


``jsonschema.lean`` is a formally verified, pure Lean 4 implementation of
`JSON Schema <https://json-schema.org>`_ supporting **Draft 2020-12** and **v1**,
with zero FFI dependencies and zero ``sorry``\ s.

Features
--------

* **Dialect-specific typed schemas** (``Draft202012.Schema`` & ``V1.Schema``) **& compile-time literals**:
  strict JSON deserialization (``fromJson`` / ``fromValue`` / ``parse`` →
  ``Except SchemaError``, plus ``Lean.FromJson``) and
  compile-time-validated string literals (``draft202012% r#"{ ... }"#`` &
  ``v1% r#"{ ... }"#``) into refined Lean types (``PosDecimal`` for ``multipleOf > 0``,
  ``NonEmptyList`` for ``allOf``/``anyOf``/``oneOf``/``prefixItems``, deduplicated
  ``TypeConstraint`` & ``UniqueStrings``, pre-compiled ``RegexPattern``,
  dialect-specific ``$id`` / ``$anchor`` / ``$dynamicRef``, ``$vocabulary`` absent from
  ``V1.Schema``), backed by unconditional round-trip proofs
  (``fromValue s.toValue = .ok s``).
* **Typed instance decoding**: validate JSON against a dialect schema and
  decode directly into Lean structures via ``Lean.FromJson``,
  ``HasDraft202012Schema`` / ``HasV1Schema``, or proof-carrying ``ValidatedJson``.
* **Draft 2020-12 & v1 test suite conformance**: passes all **2,976 / 2,976**
  required core/applicator/validation/unevaluated tests, optional tests
  (``bignum``, ``float-overflow``, ``ecmascript-regex``, ``non-bmp-regex``,
  ``dynamicRef``, ``anchor``, ``id``, ``unknownKeyword``,
  ``refOfUnknownKeyword``, ``no-schema``, ``format-annotation``), and
  annotation tests in the official `JSON Schema Test Suite
  <https://github.com/json-schema-org/JSON-Schema-Test-Suite>`_ (with strict
  dialect deserialization verified across every test schema and metaschema;
  ``format`` is currently annotation-only, so optional format-assertion,
  ``tests/v1/format/``, ``cross-draft.json``, and
  ``dependencies-compatibility.json`` suites are not yet enabled).
* **Pure Lean 4**: exact arbitrary-precision ``Decimal`` arithmetic,
  Unicode-aware string lengths, RFC 3986 URI resolution, RFC 6901 JSON Pointer,
  and a total pure-Lean ECMA-262 regular expression engine.
* ``referencing``\ **-style immutable Registry**: pre-bundled official Draft
  2020-12 and v1 metaschemas, ``$id`` subresource crawling, custom dialects and
  vocabularies, ``$anchor`` and ``$dynamicRef`` / ``$dynamicAnchor`` dynamic
  scope resolution.
* **Declarative formal semantics & automatic** ``jsonschema_wf`` **tactic**:
  step-indexed declarative specification (``EvaluatesTo``, ``Validates``,
  ``ValidatesClosed``), determinism and annotation-soundness theorems,
  automatic guardedness discharge via ``jsonschema_wf`` directly on
  ``Draft202012.Schema``, ``V1.Schema``, and guarded-recursive ``#`` /
  ``#/$defs/<name>`` schemas (linked lists, mutually-recursive trees) via
  ``Guarded.of_locallyGuarded`` / ``Guarded.of_singleton`` (with manual
  ``GuardedInvariant`` fallback), and proof-carrying validation
  (``CertifiedResult``, ``ValidatedInstance``, ``decValidates``).
* **Semantic equivalence quotients & ecosystem bridges** (``Jsonschema.Quotient``):
  quotient types ``SchemaQuotIn``, ``SchemaQuot``, ``TotalSchemaQuot`` (with
  full Boolean algebra structure), ``Draft202012.SchemaQuot``, and
  ``V1.SchemaQuot``, plus optional **Mathlib**, **Cslib**, and **Plausible**
  ecosystem bridges in the separate ``interop/`` subpackage (including
  ``JsonschemaInterop.Plausible`` for ``hypothesis-jsonschema``-style
  schema-directed data generation, recursive valid schema generation,
  proof-carrying ``SampleableExt`` / ``Shrinkable`` instances, and formal
  generator soundness proofs, while keeping core ``Jsonschema``
  zero-dependency and Lean 4.37 ``module``-clean).
* **Multi-tier formally verified optimizer, node-table IR &** ``$ref`` **inlining**:
  machine-checked equivalence theorems across all fast tiers:
  annotation elision (``evalFastNoAnnot_iff_validates``), algebraic & bound
  simplification on core and dialect ASTs (``Draft202012.simplify_equiv``,
  ``V1.simplify_equiv``), acyclic local ``#/$defs/<name>`` ``$ref`` inlining
  (``inlineLocalDefs_iff_validates``), direct compiled fast IR with
  pre-compiled Thompson-NFA regexes, O(1) ``HashMap``/``HashSet`` lookups, and
  zero-copy ``Lean.Json`` evaluation (``evalCompiled_iff_validates``,
  ``evalCompiledJson_eq``), flat node-table IR for guarded recursive ``$ref``
  schemas, large DAG ``$defs``, and local ``unevaluatedProperties`` /
  ``unevaluatedItems`` (``evalProgram_iff_validates``), plus pre-compiled
  proof-carrying ``CertifiedCompiledValidator`` (``compileCertified`` /
  ``compileCertifiedRec``).

Quick Start
-----------

.. code-block:: lean

   import Jsonschema

   open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
   open Jsonschema.Optimize Jsonschema.Theorems

   -- 1. Compile-time-validated Draft 2020-12 schema literal & total compiler
   def userSchema : Draft202012.Schema := draft202012% r#"{
     "type": "object",
     "properties": { "age": { "type": "integer", "minimum": 0 } },
     "required": ["age"]
   }"#

   def validateExample : Except String Bool := do
     let instanceJson ← Lean.Json.parse "{\"age\": 42}"
     (Draft202012.compile userSchema).isValidJson instanceJson

   -- 2. Type-preserving dialect-native simplifier with unconditional SchemaEquiv proof
   theorem equiv_simplified (s : Draft202012.Schema) :
       Draft202012.SchemaEquiv (Draft202012.simplify s) s :=
     Draft202012.simplify_equiv s

See ``examples/basic.lean`` and ``Tests/ProofTests.lean`` for complete
examples, including compile-time ``draft202012%`` / ``v1%`` literals, automatic
``jsonschema_wf`` proofs for recursive ``#`` and mutually-recursive ``#/$defs``
schemas, verified ``$defs``/``$ref`` inlining, ``#guard_msgs`` macro/axiom
checks, and the whole-library ``Lean.collectAxioms`` audit.

Development & Verification
--------------------------

.. code-block:: sh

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

Contributing
------------

I'm Julian Berman.

``jsonschema.lean`` is on `GitHub
<https://github.com/Julian/jsonschema.lean>`_.

Get in touch, via GitHub or otherwise, if you've got something to contribute,
it'd be most welcome!

If you feel overwhelmingly grateful, you can also `sponsor me
<https://github.com/sponsors/Julian/>`_.
