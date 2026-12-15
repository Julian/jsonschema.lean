module

public import Jsonschema.Schema.Draft202012
public import Jsonschema.Optimize.DialectSimplify
public import Jsonschema.Eval.Typed

@[expose] public section

namespace Jsonschema.Draft202012

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-!
# JSON Schema Draft 2020-12 Public API (Typed Schema First)

All primary validation, compilation, decoding, and verification entry points operate directly
on `Draft202012.Schema` (deserialized strictly from JSON via `parse`, `fromJson`, or `fromValue`),
so malformed schemas are rejected at the deserialization boundary with structured `SchemaError`s.
-/

/-- The Draft 2020-12 specification (`https://json-schema.org/draft/2020-12/schema`). -/
def specification : Specification := Specification.draft202012

/-- Default Draft 2020-12 registry pre-populated with official metaschemas. -/
def defaultRegistry : Registry := Registry.standardMetaschemas

/-- Default closed evaluation context for Draft 2020-12. -/
def defaultCtx : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := ""
    schemaPointer := JsonPointer.empty
    spec := specification
    dynamicScope := DynamicScope.singleton "" specification }

/-! ### Deserialization Boundary (`String` / `Lean.Json` / `Value` → `Draft202012.Schema`) -/

def parse (s : String) : Except SchemaError Draft202012.Schema :=
  Draft202012.Schema.parse s

def fromJson (j : Lean.Json) : Except SchemaError Draft202012.Schema :=
  Draft202012.Schema.fromJson j

def fromValue (v : Value) : Except SchemaError Draft202012.Schema :=
  Draft202012.Schema.fromValue v

/-! ### Total Typed Validator & Compiler Constructors -/

/-- Total constructor: build a Draft 2020-12 `Validator` from a typed `Draft202012.Schema`. -/
def validator (schema : Draft202012.Schema) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Validator :=
  Validator.fromDraft202012 schema registry rootUri

/-- Total constructor: compile a typed `Draft202012.Schema` into a verified `CompiledValidator`. -/
def compile (schema : Draft202012.Schema) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : CompiledValidator :=
  CompiledValidator.fromDraft202012 schema registry rootUri

/-! ### Typed Validation & Instance Decoding -/

/-- Evaluate a `Value` instance against a typed `Draft202012.Schema` (full annotations & errors). -/
def validate (schema : Draft202012.Schema) (inst : Value)
    (registry : Registry := defaultRegistry) : Except String EvalOutcome :=
  (validator schema registry).evaluate inst

/-- Evaluate a `Lean.Json` instance against a typed `Draft202012.Schema`. -/
def validateJson (schema : Draft202012.Schema) (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except String EvalOutcome :=
  (validator schema registry).evaluateJson inst

/-- Fast boolean validity check on a `Value` using the verified compiled validator. -/
def isValid (schema : Draft202012.Schema) (inst : Value)
    (registry : Registry := defaultRegistry) : Except String Bool :=
  (compile schema registry).isValid inst

/-- Fast boolean validity check on a well-formed `Lean.Json` (`JsonWF inst`). -/
def isValidJson (schema : Draft202012.Schema) (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except String Bool :=
  (compile schema registry).isValidJson inst

/-- Validate a well-formed `Value` against a typed `Draft202012.Schema` and decode into `α` via
`Lean.FromJson α`. Rejects duplicate-key `Value.obj` inputs with `.runtimeError`. -/
def decodeAs (schema : Draft202012.Schema) (α : Type) [Lean.FromJson α] (inst : Value)
    (registry : Registry := defaultRegistry) : Except DecodeError α :=
  (compile schema registry).decodeAs α inst

/-- Validate a `Lean.Json` value against a typed `Draft202012.Schema` and decode into `α`.
Enforces `checkJsonWF inst` at runtime, rejecting malformed `Lean.Json.obj` trees with `.runtimeError`.
For JSON Schema `"type": "integer"` payloads containing `1.0` decoded into `Int`/`Nat`, pass
`Optimize.normalizeIntegralJson inst`. -/
def decodeJsonAs (schema : Draft202012.Schema) (α : Type) [Lean.FromJson α] (inst : Lean.Json)
    (registry : Registry := defaultRegistry) : Except DecodeError α :=
  (compile schema registry).decodeJsonAs α inst

/-- Validate & decode a `Lean.Json` value into any domain type `α` implementing
`HasDraft202012Schema`, using its pre-compiled `CompiledValidator` on the default registry
(enforcing `checkJsonWF inst` at runtime; CAF-cached for monomorphic instances; bind a
`CompiledValidator` outside hot loops for polymorphic containers like `List α`). -/
def decodeChecked (α : Type) [Lean.FromJson α] [HasDraft202012Schema α] (inst : Lean.Json) :
    Except DecodeError α :=
  (HasDraft202012Schema.compiledValidator (α := α)).decodeJsonAs α inst

/-- Validate & decode a `Lean.Json` into `α` using a custom `Registry`. -/
def decodeCheckedWithRegistry (α : Type) [Lean.FromJson α] [HasDraft202012Schema α]
    (inst : Lean.Json) (registry : Registry) : Except DecodeError α :=
  decodeJsonAs (HasDraft202012Schema.schema (α := α)) α inst registry

/-! ### Explicit Deserializing Helpers (`Lean.Json` / `String` → `Validator` / `CompiledValidator`) -/

/-- Strictly deserialize a `Lean.Json` into a `Draft202012.Schema` and construct a `Validator`. -/
def validatorFromJson (schema : Lean.Json) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError Validator :=
  (fromJson schema).map fun s => validator s registry rootUri

/-- Strictly deserialize a `Lean.Json` into a `Draft202012.Schema` and compile a `CompiledValidator`. -/
def compileFromJson (schema : Lean.Json) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError CompiledValidator :=
  (fromJson schema).map fun s => compile s registry rootUri

/-- Parse a JSON string into a `Draft202012.Schema` and compile a `CompiledValidator`. -/
def compileFromString (schemaStr : String) (registry : Registry := defaultRegistry)
    (rootUri : String := "") : Except SchemaError CompiledValidator :=
  (parse schemaStr).map fun s => compile s registry rootUri

/-! ### Lifted Formal Semantics, Proof-Carrying API & Verified Theorems -/

/-- Declarative Draft 2020-12 validity predicate lifted to `Draft202012.Schema`. -/
def Validates (reg : Registry) (ctx : EvalCtx) (s : Draft202012.Schema) (v : Value) : Prop :=
  Spec.Validates reg ctx s.toCore v

/-- Closed Draft 2020-12 validity predicate lifted to `Draft202012.Schema`. -/
def ValidatesClosed (s : Draft202012.Schema) (v : Value) : Prop :=
  Spec.ValidatesClosed specification s.toCore v

/-- Semantic equivalence of two `Draft202012.Schema`s. -/
def SchemaEquiv (s1 s2 : Draft202012.Schema) : Prop :=
  ∀ v : Value, ValidatesClosed s1 v ↔ ValidatesClosed s2 v

/-- Semantic subsumption (`s1 ⊆ s2`) of two `Draft202012.Schema`s. -/
def SchemaSubsumes (s1 s2 : Draft202012.Schema) : Prop :=
  ∀ v : Value, ValidatesClosed s1 v → ValidatesClosed s2 v

/-- Proof-carrying Draft 2020-12 validation for a guarded `Draft202012.Schema`. -/
def validateCertified (s : Draft202012.Schema) (inst : Value)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    CertifiedResult reg ctx s.toCore inst :=
  Eval.validateCertified reg ctx s.toCore inst h

/-- Proof-carrying Draft 2020-12 validation + `Lean.FromJson` decoding into `ValidatedJson`. -/
def decodeValidated (s : Draft202012.Schema) (α : Type) [Lean.FromJson α] (inst : Value)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    Except DecodeError (ValidatedJson reg ctx s.toCore α) :=
  Eval.decodeValidated reg ctx s.toCore α inst h

/-- Direct zero-copy proof-carrying Draft 2020-12 validation + decoding from `Lean.Json`
(no `ofJson → toJson` round-trip!). -/
def decodeValidatedJson (s : Draft202012.Schema) (α : Type) [Lean.FromJson α] (inst : Lean.Json)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    Except DecodeError (ValidatedDirectJson reg ctx s.toCore α) :=
  Eval.decodeValidatedJson reg ctx s.toCore α inst h

/-- Compile a guarded `Draft202012.Schema` once into a reusable `CertifiedCompiledValidator`. -/
def compileCertified (s : Draft202012.Schema)
    (reg : Registry := Registry.empty)
    (ctx : EvalCtx := defaultCtx)
    (h : Guarded reg ctx s.toCore := by jsonschema_wf) :
    CertifiedCompiledValidator reg ctx s.toCore :=
  CertifiedCompiledValidator.compile reg ctx s.toCore h

/-- Single-resource registry for locally-recursive `#` / `#/$defs/...` Draft 2020-12 schemas. -/
def singletonRegistry (baseUri : String) (s : Draft202012.Schema) : Registry :=
  Spec.singletonRegistry baseUri specification s.toCore

/-- Root evaluation context matching `Draft202012.singletonRegistry`. -/
def singletonCtx (baseUri : String) : EvalCtx :=
  Spec.singletonCtx baseUri specification

/-- Compile a guarded locally-recursive (`#` / `#/$defs/...`) `Draft202012.Schema` once into a
reusable `CertifiedCompiledValidator` on its singleton registry (discharged by `jsonschema_wf`!). -/
def compileCertifiedRec (s : Draft202012.Schema) (baseUri : String := "")
    (h : Guarded (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore := by jsonschema_wf) :
    CertifiedCompiledValidator (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore :=
  CertifiedCompiledValidator.compile (singletonRegistry baseUri s) (singletonCtx baseUri) s.toCore h

/-- End-to-end soundness of `Draft202012.compile` on `Value` instances across all 4 tiers. -/
theorem compile_isValid_sound (schema : Draft202012.Schema) (v : Value) (b : Bool)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (h : (compile schema registry rootUri).isValid v = .ok b) :
    b = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  CompiledValidator.fromValidator_isValid_sound (validator schema registry rootUri) v b h

/-- End-to-end soundness of `Draft202012.compile` on well-formed `Lean.Json` instances. -/
theorem compile_isValidJson_sound (schema : Draft202012.Schema) (j : Lean.Json) (hwf : JsonWF j) (b : Bool)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (h : (compile schema registry rootUri).isValidJson j = .ok b) :
    b = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) :=
  CompiledValidator.fromValidator_isValidJson_sound (validator schema registry rootUri) j hwf b h

/-- Any pure annotation-free, vocab-switch-free `Draft202012.Schema` activates a verified fast path
under **any** `registry` (including `defaultRegistry`, without unfolding standard metaschemas!). -/
theorem compile_isUsingFastPath_of_pure (schema : Draft202012.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hno : schema.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch schema.toCore = true) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.draft202012 schema) Specification.draft202012 registry rootUri
  exact CompiledValidator.fromValidator_isUsingFastPath_of_pure (validator schema registry rootUri)
    (by rw [validator, Validator.fromDraft202012, hreg.2.2.1]; exact hno)
    (by rw [validator, Validator.fromDraft202012, hreg.2.2.1]; exact hns)

/-- Any locally-inlinable `Draft202012.Schema` (with no custom root `$schema`) activates a verified
fast path under **any** `registry` (including `defaultRegistry`)! -/
theorem compile_isUsingFastPath_of_inlined (schema : Draft202012.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "") {inlined : Jsonschema.Schema}
    (hnoSchema : Resource.getSchemaUri? (DialectSchema.draft202012 schema).toValue = none)
    (hinl : inlineLocalDefs schema.toCore = some inlined)
    (hsize : (maybeSimplifyForCompile specification.vocabularies inlined).size ≤ CompiledValidator.maxInlinedSize) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.draft202012 schema) Specification.draft202012 registry rootUri
  have hsp := Validator.fromDialectSchema_spec_of_noSchemaUri (.draft202012 schema) Specification.draft202012 registry rootUri hnoSchema
  exact CompiledValidator.fromValidator_isUsingFastPath_of_inlined (validator schema registry rootUri)
    hreg.1 hreg.2.1 rfl hreg.2.2.2.1
    (by rw [validator, Validator.fromDraft202012, hsp]; rfl)
    (by rw [validator, Validator.fromDraft202012, hsp]; rfl)
    (by rw [validator, Validator.fromDraft202012, hreg.2.2.1]; exact hinl)
    (by rw [validator, Validator.fromDraft202012, hsp]; exact hsize)

/-- Any guarded recursive `$ref`, DAG `$defs`, or local `unevaluated*` `Draft202012.Schema` (with no
custom root `$schema`) for which `compileProgram` succeeds activates a verified fast path under
**any** `registry` (including `defaultRegistry` — zero metaschema unfolding needed!). -/
theorem compile_isUsingFastPath_of_table (schema : Draft202012.Schema)
    (registry : Registry := defaultRegistry) (rootUri : String := "") {prog : CompiledProgram}
    (hnoSchema : Resource.getSchemaUri? (DialectSchema.draft202012 schema).toValue = none)
    (hprog : compileProgram specification.vocabularies schema.toCore = some prog) :
    (compile schema registry rootUri).isUsingFastPath = true := by
  have hreg := Validator.fromDialectSchema_registered (.draft202012 schema) Specification.draft202012 registry rootUri
  have hsp := Validator.fromDialectSchema_spec_of_noSchemaUri (.draft202012 schema) Specification.draft202012 registry rootUri hnoSchema
  exact CompiledValidator.fromValidator_isUsingFastPath_of_table (validator schema registry rootUri)
    hreg.1 hreg.2.1 rfl hreg.2.2.2.1
    (by rw [validator, Validator.fromDraft202012, hsp, hreg.2.2.1]; exact hprog)

/-- End-to-end totality & equivalence of `(Draft202012.compile ...).isValid` on all verified fast tiers. -/
theorem compile_isValid_total (schema : Draft202012.Schema) (v : Value)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) :
    ∃ b, (compile schema registry rootUri).isValid v = .ok b ∧
         b = (compile schema registry rootUri).isValidFast v ∧
         (b = true ↔
           let val := validator schema registry rootUri
           Spec.Validates val.registry val.rootCtx val.rootResource.schema v) :=
  CompiledValidator.fromValidator_isValid_total (validator schema registry rootUri) v hfast

/-- End-to-end totality & equivalence of `(Draft202012.compile ...).isValidFast` whenever a
verified compiled fast tier is active. -/
theorem compile_isValidFast_iff_validates (schema : Draft202012.Schema) (v : Value)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) :
    (compile schema registry rootUri).isValidFast v = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  CompiledValidator.fromValidator_isValidFast_iff_validates (validator schema registry rootUri) v hfast

/-- End-to-end totality & equivalence of `(Draft202012.compile ...).isValidJson` on all verified fast tiers. -/
theorem compile_isValidJson_total (schema : Draft202012.Schema) (j : Lean.Json)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) (hwf : JsonWF j) :
    ∃ b, (compile schema registry rootUri).isValidJson j = .ok b ∧
         b = (compile schema registry rootUri).isValidJsonFast j ∧
         (b = true ↔
           let val := validator schema registry rootUri
           Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) :=
  CompiledValidator.fromValidator_isValidJson_total (validator schema registry rootUri) j hfast hwf

/-- End-to-end totality & equivalence of `(Draft202012.compile ...).isValidJsonFast` on all verified fast tiers. -/
theorem compile_isValidJsonFast_iff_validates (schema : Draft202012.Schema) (j : Lean.Json)
    (registry : Registry := defaultRegistry) (rootUri : String := "")
    (hfast : (compile schema registry rootUri).isUsingFastPath = true) (hwf : JsonWF j) :
    (compile schema registry rootUri).isValidJsonFast j = true ↔
      let val := validator schema registry rootUri
      Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) :=
  CompiledValidator.fromValidator_isValidJsonFast_iff_validates (validator schema registry rootUri) j hfast hwf

/-- End-to-end soundness of `Draft202012.decodeAs` against `Value.WellFormed` and `Spec.Validates`. -/
theorem decodeAs_sound (schema : Draft202012.Schema) (α : Type) [Lean.FromJson α]
    (v : Value) (a : α) (registry : Registry := defaultRegistry)
    (h : decodeAs schema α v registry = .ok a) :
    v.WellFormed ∧
    (let val := validator schema registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema v) ∧
    Lean.fromJson? v.toJson = .ok a :=
  CompiledValidator.fromValidator_decodeAs_sound (validator schema registry) α v a 128 h

/-- Unconditional end-to-end soundness of `Draft202012.decodeJsonAs` against `Spec.Validates`. -/
theorem decodeJsonAs_sound (schema : Draft202012.Schema) (α : Type) [Lean.FromJson α]
    (j : Lean.Json) (a : α) (registry : Registry := defaultRegistry)
    (h : decodeJsonAs schema α j registry = .ok a) :
    JsonWF j ∧
    (let val := validator schema registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a :=
  CompiledValidator.fromValidator_decodeJsonAs_sound (validator schema registry) α j a 128 h

/-- Unconditional end-to-end soundness of `Draft202012.decodeChecked` against `Spec.Validates`
(connecting the cached `HasDraft202012Schema.compiledValidator` directly to the declarative
specification!). -/
theorem decodeChecked_sound (α : Type) [Lean.FromJson α] [HasDraft202012Schema α]
    (j : Lean.Json) (a : α)
    (h : decodeChecked α j = .ok a) :
    JsonWF j ∧
    (let val := validator (HasDraft202012Schema.schema (α := α)) defaultRegistry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a := by
  unfold decodeChecked at h
  rw [HasDraft202012Schema.compiledValidator_eq (α := α)] at h
  exact CompiledValidator.fromValidator_decodeJsonAs_sound
    (validator (HasDraft202012Schema.schema (α := α)) defaultRegistry) α j a 128 h

/-- Unconditional end-to-end soundness of `Draft202012.decodeCheckedWithRegistry` against `Spec.Validates`. -/
theorem decodeCheckedWithRegistry_sound (α : Type) [Lean.FromJson α] [HasDraft202012Schema α]
    (j : Lean.Json) (a : α) (registry : Registry)
    (h : decodeCheckedWithRegistry α j registry = .ok a) :
    JsonWF j ∧
    (let val := validator (HasDraft202012Schema.schema (α := α)) registry
     Spec.Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) ∧
    Lean.fromJson? j = .ok a :=
  decodeJsonAs_sound (HasDraft202012Schema.schema (α := α)) α j a registry h

/-- Lifted annotation-elision theorem for `Draft202012.Schema`. -/
theorem evalFast_iff_validatesClosed (s : Draft202012.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    evalFastNoAnnot specification.vocabularies s.toCore v = true ↔ ValidatesClosed s v :=
  evalFastNoAnnot_iff_validatesClosed specification s.toCore v hno hns

/-- Lifted core simplification equivalence theorem for `Draft202012.Schema`. -/
theorem simplify_validates_iff (s : Draft202012.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    Spec.ValidatesClosed specification (Optimize.simplify s.toCore) v ↔ ValidatesClosed s v :=
  simplify_validatesClosed_iff specification s.toCore v rfl rfl hno hns

/--
**Unconditional Dialect-Native Type-Preserving Simplifier Equivalence**:
`Draft202012.simplify s : Draft202012.Schema` preserves every refined Draft 2020-12 type
invariant and validates the exact same JSON instances as `s` (`Draft202012.SchemaEquiv`)
for **every** `Draft202012.Schema` (no side conditions needed!).
-/
theorem simplify_equiv (s : Draft202012.Schema) :
    SchemaEquiv (Draft202012.simplify s) s := by
  intro v
  by_cases h : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold ValidatesClosed
    rw [Draft202012.simplify_toCore s h.1.1 h.1.2 h.2]
    exact simplify_validatesClosed_iff specification s.toCore v rfl rfl h.1.1 h.1.2
  · have hfalse : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) = false := by
      cases hc : (s.toCore.mayNeedAnnotations == false && noSubVocabSwitch s.toCore && rootSchemaIsStandard s.toCore) <;> simp_all
    unfold Draft202012.simplify
    dsimp only
    rw [hfalse]
    exact Iff.rfl

/-- Lifted verified compiler theorem for `Draft202012.Schema`. -/
theorem compiled_validates_iff (s : Draft202012.Schema) (v : Value)
    (hno : s.toCore.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s.toCore = true) :
    evalCompiled (compilePure specification.vocabularies s.toCore) v = true ↔ ValidatesClosed s v :=
  evalCompiled_iff_validatesClosed specification s.toCore v hno hns

/-- Serialization round-trip preserves exact `Draft202012.ValidatesClosed` semantics! -/
theorem fromValue_toValue_validates (s : Draft202012.Schema) (v : Value) :
    ∃ s', fromValue s.toValue = .ok s' ∧ (ValidatesClosed s' v ↔ ValidatesClosed s v) :=
  ⟨s, Draft202012.Schema.fromValue_toValue s, Iff.rfl⟩

end Jsonschema.Draft202012
