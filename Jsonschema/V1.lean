module

public import Jsonschema.Schema.V1
public import Jsonschema.Optimize.DialectSimplify
public import Jsonschema.Eval.Typed

@[expose] public section

namespace Jsonschema.V1

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-!
# JSON Schema v1 Public API (Typed Schema First)

All primary validation, compilation, decoding, and verification entry points operate directly
on `V1.Schema` (deserialized strictly from JSON via `parse`, `fromJson`, or `fromValue`),
enforcing v1-specific constraints (no `$vocabulary`, fragment-free `$id`/`$schema`,
Unicode v1 anchors, typed `$dynamicRef`, positive `multipleOf`, non-empty `allOf`/`anyOf`/`oneOf`/
`prefixItems`, compiled `RegexPattern`, etc.) at the deserialization boundary.
-/

/-- The JSON Schema v1 specification (`https://json-schema.org/v1`). -/
def specification : Specification := Specification.v1

/-- Default v1 registry pre-populated with official metaschemas. -/
def defaultRegistry : Registry := Registry.standardMetaschemas

/-- Default closed evaluation context for JSON Schema v1. -/
def defaultCtx : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := ""
    schemaPointer := JsonPointer.empty
    spec := specification
    dynamicScope := DynamicScope.singleton "" specification }

/-! ### Deserialization Boundary (`String` / `Lean.Json` / `Value` → `V1.Schema`) -/

def parse (s : String) : Except SchemaError V1.Schema :=
  V1.Schema.parse s

def fromJson (j : Lean.Json) : Except SchemaError V1.Schema :=
  V1.Schema.fromJson j

def fromValue (v : Value) : Except SchemaError V1.Schema :=
  V1.Schema.fromValue v

/-! ### Total Typed Validator & Compiler Constructors -/

/-- Total constructor: build a v1 `Validator` from a typed `V1.Schema`. -/
def validator (schema : V1.Schema) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Validator :=
  Validator.fromV1 schema registry rootUri

/-- Total constructor: compile a typed `V1.Schema` into a verified `CompiledValidator`. -/
def compile (schema : V1.Schema) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : CompiledValidator :=
  CompiledValidator.fromV1 schema registry rootUri

/-! ### Typed Validation & Instance Decoding -/

/-- Evaluate a `Value` instance against a typed `V1.Schema` (full annotations & errors). -/
def validate (schema : V1.Schema) (inst : Value)
    (registry : Registry := defaultRegistry) : Except String EvalOutcome :=
  (validator schema registry).evaluate inst

/-- Evaluate a `Lean.Json` instance against a typed `V1.Schema`. -/
def validateJson (schema : V1.Schema) (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except String EvalOutcome :=
  (validator schema registry).evaluateJson inst

/-- Fast boolean validity check on a `Value` using the verified compiled validator. -/
def isValid (schema : V1.Schema) (inst : Value)
    (registry : Registry := defaultRegistry) : Except String Bool :=
  (compile schema registry).isValid inst

/-- Fast boolean validity check on a well-formed `Lean.Json` (`JsonWF inst`). -/
def isValidJson (schema : V1.Schema) (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except String Bool :=
  (compile schema registry).isValidJson inst

/-- Validate a well-formed `Value` against a typed `V1.Schema` and decode into `α` via
`Lean.FromJson α`. Rejects duplicate-key `Value.obj` inputs with `.runtimeError`. -/
def decodeAs (schema : V1.Schema) (α : Type) [Lean.FromJson α] (inst : Value)
    (registry : Registry := defaultRegistry) : Except DecodeError α :=
  (compile schema registry).decodeAs α inst

/-- Validate a `Lean.Json` value against a typed `V1.Schema` and decode into `α`.
Enforces `checkJsonWF inst` at runtime, rejecting malformed `Lean.Json.obj` trees with `.runtimeError`.
For JSON Schema `"type": "integer"` payloads containing `1.0` decoded into `Int`/`Nat`, pass
`Optimize.normalizeIntegralJson inst`. -/
def decodeJsonAs (schema : V1.Schema) (α : Type) [Lean.FromJson α] (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except DecodeError α :=
  (compile schema registry).decodeJsonAs α inst

/-- Validate & decode a `Lean.Json` value into any domain type `α` implementing `HasV1Schema`,
using its pre-compiled `CompiledValidator` on the default registry (enforcing `checkJsonWF inst` at
runtime; CAF-cached for monomorphic instances; bind a `CompiledValidator` outside hot loops for
polymorphic containers like `List α`). -/
def decodeChecked (α : Type) [Lean.FromJson α] [HasV1Schema α] (inst : Lean.Json) :
    Except DecodeError α :=
  (HasV1Schema.compiledValidator (α := α)).decodeJsonAs α inst

/-- Validate & decode a `Lean.Json` into `α` using a custom `Registry`. -/
def decodeCheckedWithRegistry (α : Type) [Lean.FromJson α] [HasV1Schema α]
    (inst : Lean.Json) (registry : Registry) : Except DecodeError α :=
  decodeJsonAs (HasV1Schema.schema (α := α)) α inst registry

/-! ### Explicit Deserializing Helpers (`Lean.Json` / `String` → `Validator` / `CompiledValidator`) -/

/-- Strictly deserialize a `Lean.Json` into a `V1.Schema` and construct a `Validator`. -/
def validatorFromJson (schema : Lean.Json) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError Validator :=
  (fromJson schema).map fun s => validator s registry rootUri

/-- Strictly deserialize a `Lean.Json` into a `V1.Schema` and compile a `CompiledValidator`. -/
def compileFromJson (schema : Lean.Json) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError CompiledValidator :=
  (fromJson schema).map fun s => compile s registry rootUri

/-- Parse a JSON string into a `V1.Schema` and compile a `CompiledValidator`. -/
def compileFromString (schemaStr : String) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError CompiledValidator :=
  (parse schemaStr).map fun s => compile s registry rootUri

/-! ### Lifted Formal Semantics, Proof-Carrying API & Verified Theorems -/

/-- Declarative JSON Schema v1 validity predicate lifted to `V1.Schema`. -/
def Validates (reg : Registry) (ctx : EvalCtx) (s : V1.Schema) (v : Value) : Prop :=
  Spec.Validates reg ctx s.toCore v

/-- Closed JSON Schema v1 validity predicate lifted to `V1.Schema`. -/
def ValidatesClosed (s : V1.Schema) (v : Value) : Prop :=
  Spec.ValidatesClosed specification s.toCore v

/-- Semantic equivalence of two `V1.Schema`s. -/
def SchemaEquiv (s1 s2 : V1.Schema) : Prop :=
  ∀ v : Value, ValidatesClosed s1 v ↔ ValidatesClosed s2 v

/-- Semantic subsumption (`s1 ⊆ s2`) of two `V1.Schema`s. -/
def SchemaSubsumes (s1 s2 : V1.Schema) : Prop :=
  ∀ v : Value, ValidatesClosed s1 v → ValidatesClosed s2 v

/-- Proof-carrying v1 validation for a guarded `V1.Schema`. -/
def validateCertified (s : V1.Schema) (inst : Value)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    CertifiedResult reg ctx s.toCore inst :=
  Eval.validateCertified reg ctx s.toCore inst h

/-- Proof-carrying v1 validation + `Lean.FromJson` decoding into `ValidatedJson`. -/
def decodeValidated (s : V1.Schema) (α : Type) [Lean.FromJson α] (inst : Value)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    Except DecodeError (ValidatedJson reg ctx s.toCore α) :=
  Eval.decodeValidated reg ctx s.toCore α inst h

/-- Direct zero-copy proof-carrying v1 validation + decoding from `Lean.Json`
(no `ofJson → toJson` round-trip!). -/
def decodeValidatedJson (s : V1.Schema) (α : Type) [Lean.FromJson α] (inst : Lean.Json)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    Except DecodeError (ValidatedDirectJson reg ctx s.toCore α) :=
  Eval.decodeValidatedJson reg ctx s.toCore α inst h

/-- Compile a guarded `V1.Schema` once into a reusable `CertifiedCompiledValidator`. -/
def compileCertified (s : V1.Schema)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    CertifiedCompiledValidator reg ctx s.toCore :=
  CertifiedCompiledValidator.compile reg ctx s.toCore h

/-- Single-resource registry for locally-recursive `#` / `#/$defs/...` JSON Schema v1 schemas. -/
def singletonRegistry (baseUri : String) (s : V1.Schema) : Registry :=
  Spec.singletonRegistry baseUri specification s.toCore

/-- Root evaluation context matching `V1.singletonRegistry`. -/
def singletonCtx (baseUri : String) : EvalCtx :=
  Spec.singletonCtx baseUri specification

/-- Compile a guarded locally-recursive (`#` / `#/$defs/...`) `V1.Schema` once into a reusable
`CertifiedCompiledValidator` on its singleton registry (discharged by `jsonschema_wf`!). -/
def compileCertifiedRec (s : V1.Schema) (baseUri : String := "")
    (h : Guarded (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore := by jsonschema_wf) :
    CertifiedCompiledValidator (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore :=
  CertifiedCompiledValidator.compile (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore h

/-- End-to-end soundness of `V1.compile` on `Value` instances across all 4 tiers. -/
theorem compile_isValid_sound (schema : V1.Schema) (v : Value) (b : Bool)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (h : (compile schema registry rootUri).isValid v = .ok b) :
    b = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  CompiledValidator.fromValidator_isValid_sound (validator schema registry rootUri) v b h

/-- End-to-end soundness of `V1.compile` on well-formed `Lean.Json` instances. -/
theorem compile_isValidJson_sound (schema : V1.Schema) (j : Lean.Json) (hwf : JsonWF j) (b : Bool)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (h : (compile schema registry rootUri).isValidJson j = .ok b) :
    b = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) :=
  CompiledValidator.fromValidator_isValidJson_sound (validator schema registry rootUri) j hwf b h

/-- Any pure annotation-free, vocab-switch-free `V1.Schema` activates a verified fast path
under **any** `registry` (including `defaultRegistry`, without unfolding standard metaschemas!). -/
theorem compile_isUsingFastPath_of_pure (schema : V1.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hno : schema.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch schema.toCore = true) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.v1 schema) Specification.v1 registry rootUri
  exact CompiledValidator.fromValidator_isUsingFastPath_of_pure (validator schema registry rootUri)
    (by rw [validator, Validator.fromV1, hreg.2.2.1]; exact hno)
    (by rw [validator, Validator.fromV1, hreg.2.2.1]; exact hns)

/-- Any locally-inlinable `V1.Schema` (with no custom root `$schema`) activates a verified fast path
under **any** `registry` (including `defaultRegistry`)! -/
theorem compile_isUsingFastPath_of_inlined (schema : V1.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "") {inlined : Jsonschema.Schema}
    (hnoSchema : Resource.getSchemaUri? (DialectSchema.v1 schema).toValue = none)
    (hinl : inlineLocalDefs schema.toCore = some inlined)
    (hsize : (maybeSimplifyForCompile specification.vocabularies inlined).size ≤ CompiledValidator.maxInlinedSize) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.v1 schema) Specification.v1 registry rootUri
  have hsp := Validator.fromDialectSchema_spec_of_noSchemaUri (.v1 schema) Specification.v1 registry rootUri hnoSchema
  exact CompiledValidator.fromValidator_isUsingFastPath_of_inlined (validator schema registry rootUri)
    hreg.1 hreg.2.1 rfl hreg.2.2.2.1
    (by rw [validator, Validator.fromV1, hsp]; rfl)
    (by rw [validator, Validator.fromV1, hsp]; rfl)
    (by rw [validator, Validator.fromV1, hreg.2.2.1]; exact hinl)
    (by rw [validator, Validator.fromV1, hsp]; exact hsize)

/-- Any guarded recursive `$ref`, DAG `$defs`, or local `unevaluated*` `V1.Schema` (with no custom
root `$schema`) for which `compileProgram` succeeds activates a verified fast path under **any**
`registry` (including `defaultRegistry` — zero metaschema unfolding needed!). -/
theorem compile_isUsingFastPath_of_table (schema : V1.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "") {prog : CompiledProgram}
    (hnoSchema : Resource.getSchemaUri? (DialectSchema.v1 schema).toValue = none)
    (hprog : compileProgram specification.vocabularies schema.toCore = some prog) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.v1 schema) Specification.v1 registry rootUri
  have hsp := Validator.fromDialectSchema_spec_of_noSchemaUri (.v1 schema) Specification.v1 registry rootUri hnoSchema
  exact CompiledValidator.fromValidator_isUsingFastPath_of_table (validator schema registry rootUri)
    hreg.1 hreg.2.1 rfl hreg.2.2.2.1
    (by rw [validator, Validator.fromV1, hsp, hreg.2.2.1]; exact hprog)

/-- End-to-end totality & equivalence of `(V1.compile ...).isValid` on all verified fast tiers. -/
theorem compile_isValid_total (schema : V1.Schema) (v : Value)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) :
    ∃ b, (compile schema registry rootUri).isValid v = .ok b ∧
         b = (compile schema registry rootUri).isValidFast v ∧
         (b = true ↔
           let val := validator schema registry rootUri
           Spec.Validates val.registry val.rootCtx val.rootResource.schema v) :=
  CompiledValidator.fromValidator_isValid_total (validator schema registry rootUri) v hfast

/-- End-to-end totality & equivalence of `(V1.compile ...).isValidFast` whenever a
verified compiled fast tier is active. -/
theorem compile_isValidFast_iff_validates (schema : V1.Schema) (v : Value)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) :
    (compile schema registry rootUri).isValidFast v = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  CompiledValidator.fromValidator_isValidFast_iff_validates (validator schema registry rootUri) v hfast

/-- End-to-end totality & equivalence of `(V1.compile ...).isValidJson` on all verified fast tiers. -/
theorem compile_isValidJson_total (schema : V1.Schema) (j : Lean.Json)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) (hwf : JsonWF j) :
    ∃ b, (compile schema registry rootUri).isValidJson j = .ok b ∧
         b = (compile schema registry rootUri).isValidJsonFast j ∧
         (b = true ↔
           let val := validator schema registry rootUri
           Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) :=
  CompiledValidator.fromValidator_isValidJson_total (validator schema registry rootUri) j hfast hwf

/-- End-to-end totality & equivalence of `(V1.compile ...).isValidJsonFast` on all verified fast tiers. -/
theorem compile_isValidJsonFast_iff_validates (schema : V1.Schema) (j : Lean.Json)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) (hwf : JsonWF j) :
    (compile schema registry rootUri).isValidJsonFast j = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) :=
  CompiledValidator.fromValidator_isValidJsonFast_iff_validates (validator schema registry rootUri) j hfast hwf

/-- End-to-end soundness of `V1.decodeAs` against `Value.WellFormed` and `Spec.Validates`. -/
theorem decodeAs_sound (schema : V1.Schema) (α : Type) [Lean.FromJson α]
    (v : Value) (a : α) (registry : Registry := defaultRegistry)
    (h : decodeAs schema α v registry = .ok a) :
    v.WellFormed ∧
    (let val := validator schema registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema v) ∧
    Lean.fromJson? v.toJson = .ok a :=
  CompiledValidator.fromValidator_decodeAs_sound (validator schema registry) α v a 128 h

/-- Unconditional end-to-end soundness of `V1.decodeJsonAs` against `Spec.Validates`. -/
theorem decodeJsonAs_sound (schema : V1.Schema) (α : Type) [Lean.FromJson α]
    (j : Lean.Json) (a : α) (registry : Registry := defaultRegistry)
    (h : decodeJsonAs schema α j registry = .ok a) :
    JsonWF j ∧
    (let val := validator schema registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a :=
  CompiledValidator.fromValidator_decodeJsonAs_sound (validator schema registry) α j a 128 h

/-- Unconditional end-to-end soundness of `V1.decodeChecked` against `Spec.Validates` (connecting the
cached `HasV1Schema.compiledValidator` directly to the declarative specification!). -/
theorem decodeChecked_sound (α : Type) [Lean.FromJson α] [HasV1Schema α]
    (j : Lean.Json) (a : α)
    (h : decodeChecked α j = .ok a) :
    JsonWF j ∧
    (let val := validator (HasV1Schema.schema (α := α)) defaultRegistry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a := by
  unfold decodeChecked at h
  rw [HasV1Schema.compiledValidator_eq (α := α)] at h
  exact CompiledValidator.fromValidator_decodeJsonAs_sound
    (validator (HasV1Schema.schema (α := α)) defaultRegistry) α j a 128 h

/-- Unconditional end-to-end soundness of `V1.decodeCheckedWithRegistry` against `Spec.Validates`. -/
theorem decodeCheckedWithRegistry_sound (α : Type) [Lean.FromJson α] [HasV1Schema α]
    (j : Lean.Json) (a : α) (registry : Registry)
    (h : decodeCheckedWithRegistry α j registry = .ok a) :
    JsonWF j ∧
    (let val := validator (HasV1Schema.schema (α := α)) registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a :=
  decodeJsonAs_sound (HasV1Schema.schema (α := α)) α j a registry h

/-- Lifted annotation-elision theorem for `V1.Schema`. -/
theorem evalFast_iff_validatesClosed (s : V1.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    evalFastNoAnnot specification.vocabularies s.toCore v = true ↔ ValidatesClosed s v :=
  evalFastNoAnnot_iff_validatesClosed specification s.toCore v hno hns

/-- Lifted core simplification equivalence theorem for `V1.Schema`. -/
theorem simplify_validates_iff (s : V1.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    Spec.ValidatesClosed specification (Optimize.simplify s.toCore) v ↔ ValidatesClosed s v :=
  simplify_validatesClosed_iff specification s.toCore v rfl rfl hno hns

/--
**Unconditional Dialect-Native Type-Preserving Simplifier Equivalence**:
`V1.simplify s : V1.Schema` preserves every refined v1 type invariant and validates the
exact same JSON instances as `s` (`V1.SchemaEquiv`) for **every** `V1.Schema`
(no side conditions needed!).
-/
theorem simplify_equiv (s : V1.Schema) :
    SchemaEquiv (V1.simplify s) s := by
  intro v
  by_cases h : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold ValidatesClosed
    rw [V1.simplify_toCore s h.1.1 h.1.2 h.2]
    exact simplify_validatesClosed_iff specification s.toCore v rfl rfl h.1.1 h.1.2
  · have hfalse : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) = false := by
      cases hc : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) <;> simp_all
    unfold V1.simplify
    dsimp only
    rw [hfalse]
    exact Iff.rfl

/-- Lifted verified compiler theorem for `V1.Schema`. -/
theorem compiled_validates_iff (s : V1.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    evalCompiled (compilePure specification.vocabularies s.toCore) v = true ↔ ValidatesClosed s v :=
  evalCompiled_iff_validatesClosed specification s.toCore v hno hns

/-- Serialization round-trip preserves exact `V1.ValidatesClosed` semantics! -/
theorem fromValue_toValue_validates (s : V1.Schema) (v : Value) :
    ∃ s', fromValue s.toValue = .ok s' ∧ (ValidatesClosed s' v ↔ ValidatesClosed s v) :=
  ⟨s, V1.Schema.fromValue_toValue s, Iff.rfl⟩

end Jsonschema.V1
