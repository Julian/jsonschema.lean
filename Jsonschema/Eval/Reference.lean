module

public import Jsonschema.Spec.Guarded

@[expose] public section

namespace Jsonschema.Eval

open Jsonschema.Referencing Jsonschema.Spec

/-!
# Verified Reference Evaluator

Provides:
1. `evalGuarded`: total, proof-backed evaluator for any `Guarded` schema (with default
   `jsonschema_wf` tactic discharge, or user-supplied proof). Proved sound & complete
   against `Spec.EvaluatesTo` and `Spec.Validates`.
2. `evalDynamic`: runtime evaluator for dynamically loaded JSON schemas (e.g. from files
   or the JSON Schema Test Suite), proved sound against `Spec.EvaluatesTo`.
3. High-level `Validator` struct mirroring `referencing`-backed Draft 2020-12 & v1 validation.
-/

/--
Total reference evaluator for any `Guarded` schema.
Discharges termination automatically via `jsonschema_wf` when possible, or accepts a
user-supplied `Guarded` proof.
-/
def evalGuarded (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) : EvalOutcome :=
  match hres : evalFuel reg (h.fuelBound v) ctx s v with
  | .ok out => out
  | .err _ =>
    False.elim (by rcases h.terminates v with ⟨o, ho⟩; rw [ho] at hres; cases hres)
  | .outOfFuel =>
    False.elim (by rcases h.terminates v with ⟨o, ho⟩; rw [ho] at hres; cases hres)

/-- **Soundness of `evalGuarded`**: its output satisfies the formal `EvaluatesTo` specification. -/
theorem evalGuarded_sound (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    EvaluatesTo reg ctx s v (evalGuarded reg ctx s v h) := by
  unfold evalGuarded
  rcases h.terminates v with ⟨out, hout⟩
  refine ⟨h.fuelBound v, ?_⟩
  split
  · rename_i hres; exact hres
  · rename_i hres; rw [hout] at hres; cases hres
  · rename_i hres; rw [hout] at hres; cases hres

/-- **Soundness & Completeness of `evalGuarded`** against declarative `Validates`. -/
theorem evalGuarded_valid_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    (evalGuarded reg ctx s v h).valid = true ↔ Validates reg ctx s v := by
  have hsound := evalGuarded_sound reg ctx s v h
  constructor
  · intro hv
    exact ⟨evalGuarded reg ctx s v h, hsound, hv⟩
  · rintro ⟨out, hout, hv⟩
    have heq := evaluatesTo_det hsound hout
    rw [heq]
    exact hv

/-- **Annotation Soundness of `evalGuarded`**: failed validation emits zero annotations. -/
theorem evalGuarded_invalid_no_annots (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf)
    (hinv : (evalGuarded reg ctx s v h).valid = false) :
    (evalGuarded reg ctx s v h).annotations = [] :=
  evaluatesTo_invalid_no_annots (evalGuarded_sound reg ctx s v h) hinv

/--
Runtime reference evaluator for dynamically loaded JSON schemas (where guardedness is checked
dynamically via step budget rather than statically at compile time).
-/
def evalDynamic (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (maxDepthPerNode : Nat := 128) : StepResult EvalOutcome :=
  evalFuel reg (v.size * maxDepthPerNode + s.size + maxDepthPerNode) ctx s v

/-- **Soundness of `evalDynamic`**: any `.ok out` result satisfies `EvaluatesTo`. -/
theorem evalDynamic_sound (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (maxDepthPerNode : Nat) (out : EvalOutcome)
    (h : evalDynamic reg ctx s v maxDepthPerNode = .ok out) :
    EvaluatesTo reg ctx s v out :=
  ⟨_, h⟩

/-- When `evalDynamic` succeeds with `.ok out`, `out.valid = true` iff `Validates`. -/
theorem evalDynamic_valid_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (maxDepthPerNode : Nat) (out : EvalOutcome)
    (h : evalDynamic reg ctx s v maxDepthPerNode = .ok out) :
    out.valid = true ↔ Validates reg ctx s v := by
  have hs := evalDynamic_sound reg ctx s v maxDepthPerNode out h
  constructor
  · intro hv; exact ⟨out, hs, hv⟩
  · rintro ⟨out', hout', hv⟩
    have heq := evaluatesTo_det hs hout'
    rw [heq]; exact hv

/--
Stateful/reusable `Validator` pairing a crawled `Registry`, root `Resource`, and initial `EvalCtx`
for validating arbitrary JSON instances against a schema.
-/
structure Validator where
  registry : Registry
  rootResource : Resource
  rootCtx : EvalCtx
  deriving Inhabited

namespace Validator

/-- Construct a `Validator` from a `Value` schema, default `Specification`, and base `Registry`. -/
def fromValue (schemaVal : Value) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Except String Validator :=
  match registry.prepareRoot rootUri spec schemaVal with
  | none => .error "invalid JSON Schema: must be a boolean or an object"
  | some (reg', rootRes, scope) =>
    let ctx : EvalCtx :=
      { instanceLocation := JsonPointer.empty
        baseUri := rootRes.baseUri
        schemaPointer := JsonPointer.empty
        spec := rootRes.spec
        dynamicScope := scope }
    .ok { registry := reg', rootResource := rootRes, rootCtx := ctx }

/-- Construct a `Validator` from a `Lean.Json` schema. -/
def fromJson (schemaJson : Lean.Json) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Except String Validator :=
  fromValue (Value.ofJson schemaJson) spec registry rootUri

/-- Total constructor: build a `Validator` from a strictly typed `DialectSchema`. -/
def fromDialectSchema (ds : DialectSchema)
    (spec : Specification := ds.specification)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Validator :=
  let (reg', rootRes, scope) := registry.prepareTypedRoot rootUri ds spec
  let ctx : EvalCtx :=
    { instanceLocation := JsonPointer.empty
      baseUri := rootRes.baseUri
      schemaPointer := JsonPointer.empty
      spec := rootRes.spec
      dynamicScope := scope }
  { registry := reg', rootResource := rootRes, rootCtx := ctx }

/-- Total constructor: build a `Validator` from a typed `Draft202012.Schema`. -/
def fromDraft202012 (schema : Draft202012.Schema)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Validator :=
  fromDialectSchema (.draft202012 schema) Specification.draft202012 registry rootUri

/-- Total constructor: build a `Validator` from a typed `V1.Schema`. -/
def fromV1 (schema : V1.Schema)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Validator :=
  fromDialectSchema (.v1 schema) Specification.v1 registry rootUri

/-- **Root Registration Theorem for `Validator.fromDialectSchema`**:
for ANY typed schema `ds` and ANY `registry` (including `Registry.standardMetaschemas`, without
unfolding it!), `val.rootResource` is registered at `val.rootCtx.dynamicScope.currentBaseUri`,
with `val.rootResource.schema = ds.toCore` and `val.rootResource.spec = val.rootCtx.spec`! -/
theorem fromDialectSchema_registered (ds : DialectSchema)
    (spec : Specification) (registry : Registry) (rootUri : String) :
    let val := fromDialectSchema ds spec registry rootUri
    val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri = some val.rootResource ∧
    val.rootResource.baseUri = val.rootCtx.dynamicScope.currentBaseUri ∧
    val.rootResource.schema = ds.toCore ∧
    val.rootResource.spec = val.rootCtx.spec ∧
    val.rootCtx.spec = registry.resolveSpecification spec (Resource.getSchemaUri? ds.toValue) := by
  dsimp only [fromDialectSchema]
  have h := Registry.prepareTypedRoot_registered registry rootUri ds spec
  exact ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2⟩

theorem fromDialectSchema_spec_of_noSchemaUri (ds : DialectSchema)
    (spec : Specification) (registry : Registry) (rootUri : String)
    (hno : Resource.getSchemaUri? ds.toValue = none) :
    (fromDialectSchema ds spec registry rootUri).rootCtx.spec = spec := by
  have h := (fromDialectSchema_registered ds spec registry rootUri).2.2.2.2
  rw [h, hno]
  rfl

theorem fromDialectSchema_spec_of_standardUri (ds : DialectSchema)
    (spec : Specification) (registry : Registry) (rootUri : String)
    {uri : String} {d : Dialect}
    (huri : Resource.getSchemaUri? ds.toValue = some uri)
    (hstd : Dialect.fromStandardUri? uri = some d) :
    (fromDialectSchema ds spec registry rootUri).rootCtx.spec =
      { dialect := d, vocabularies := d.defaultVocabularies } := by
  have h := (fromDialectSchema_registered ds spec registry rootUri).2.2.2.2
  rw [h, huri, Registry.resolveSpecification_of_standardUri registry spec hstd]

/-- Evaluate an instance `Value` returning full `EvalOutcome` (validity, annotations, errors). -/
def evaluate (val : Validator) (inst : Value) (maxDepthPerNode : Nat := 128) :
    Except String EvalOutcome :=
  match evalDynamic val.registry val.rootCtx val.rootResource.schema inst maxDepthPerNode with
  | .ok out => .ok out
  | .err msg => .error msg
  | .outOfFuel => .error "evaluation step limit exceeded (possible unguarded $ref cycle)"

/-- Evaluate a `Lean.Json` instance. -/
def evaluateJson (val : Validator) (inst : Lean.Json) (maxDepthPerNode : Nat := 128) :
    Except String EvalOutcome :=
  val.evaluate (Value.ofJson inst) maxDepthPerNode

/-- Boolean validity check on a `Value`. -/
def isValid (val : Validator) (inst : Value) : Except String Bool :=
  (val.evaluate inst).map (·.valid)

/-- Boolean validity check on a `Lean.Json`. -/
def isValidJson (val : Validator) (inst : Lean.Json) : Except String Bool :=
  val.isValid (Value.ofJson inst)

/-- Collect surviving annotations for a `Value`. -/
def annotations (val : Validator) (inst : Value) : Except String (List Annotation) :=
  (val.evaluate inst).map (·.annotations)

end Validator

end Jsonschema.Eval
