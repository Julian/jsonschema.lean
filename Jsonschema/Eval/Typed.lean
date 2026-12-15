module

public import Lean.Data.Json.FromToJson
public import Jsonschema.Eval.Decidable

@[expose] public section

namespace Jsonschema.Eval

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Optimize

/-!
# Typed Instance Decoding (`ValidatedJson`, `ValidatedDirectJson` & `Lean.FromJson` Integration)

Connects JSON Schema validation with Lean 4's `Lean.FromJson` decoding so callers can
validate JSON instances against a schema and obtain either:
1. A proof-carrying `ValidatedJson reg ctx s α` (from `Value`) or `ValidatedDirectJson reg ctx s α`
   (directly from `Lean.Json` with zero `ofJson → toJson` round-trip!), powered by the verified
   multi-tier fast compiler (`CertifiedCompiledValidator`) on the hot path.
2. Fast runtime validate-then-decode (`CompiledValidator.decodeAs`, `CompiledValidator.decodeJsonAs`,
   `Validator.decodeAs`, and diamond-free typeclass-driven `HasDraft202012Schema` / `HasV1Schema`
   with cached `CompiledValidator`s and built-in primitive/container instances), each backed by
   formal soundness theorems connecting `.ok a` directly to `Spec.Validates`!
-/

/-- Structured error returned when validating and decoding an instance into a typed Lean value `α`. -/
inductive DecodeError where
  | validationErrors (errors : List ValidationError)
  | jsonDecodeError (message : String)
  | runtimeError (message : String)
  deriving Repr, DecidableEq

namespace DecodeError

def toString : DecodeError → String
  | .validationErrors errs =>
    let msgs := errs.map fun e => s!"[{e.keyword} @ {e.instanceLocation.toUriFragment}] {e.message}"
    "schema validation failed: " ++ String.intercalate "; " msgs
  | .jsonDecodeError msg => s!"JSON decoding failed after validation: {msg}"
  | .runtimeError msg => s!"validator runtime error: {msg}"

instance : ToString DecodeError := ⟨toString⟩

instance : Lean.ToJson DecodeError where
  toJson
    | .validationErrors errs => Lean.Json.mkObj
      [ ("kind", .str "validationErrors")
      , ("errors", .arr (errs.map Lean.toJson).toArray) ]
    | .jsonDecodeError msg => Lean.Json.mkObj
      [ ("kind", .str "jsonDecodeError")
      , ("message", .str msg) ]
    | .runtimeError msg => Lean.Json.mkObj
      [ ("kind", .str "runtimeError")
      , ("message", .str msg) ]

end DecodeError

/--
Proof-carrying validated & decoded Lean value (from `Value`):
bundles the original JSON `raw : Value`, its well-formedness proof `raw.WellFormed` (no duplicate
object keys, ensuring `raw` and `raw.toJson` agree identically on all object properties and counts),
the decoded Lean domain value `value : α`, a formal kernel proof `Validates reg ctx s raw`, and a
proof that `Lean.fromJson? raw.toJson = .ok value`.
-/
structure ValidatedJson (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (α : Type) [Lean.FromJson α] where
  raw : Value
  value : α
  wellFormed : raw.WellFormed
  valid : Validates reg ctx s raw
  decoded : Lean.fromJson? raw.toJson = .ok value

/--
Direct proof-carrying validated & decoded Lean value (from `Lean.Json`):
validates a well-formed `rawJson : Lean.Json` (`JsonWF rawJson`) directly without an
`ofJson → toJson` round-trip (zero-copy on Tiers 1–2!), bundling `rawJson`, `wellFormed`,
the decoded `value : α`, the kernel proof `Validates reg ctx s (Value.ofJson rawJson)`,
and `Lean.fromJson? rawJson = .ok value`.
-/
structure ValidatedDirectJson (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (α : Type) [Lean.FromJson α] where
  rawJson : Lean.Json
  value : α
  wellFormed : JsonWF rawJson
  valid : Validates reg ctx s (Value.ofJson rawJson)
  decoded : Lean.fromJson? rawJson = .ok value

/-- Fast pre-compiled proof-carrying validation + decoding from `Value`.
Checks `v.checkWellFormed` first so duplicate-key `Value.obj` values are rejected cleanly
rather than silently disagreeing between validation (`Value.lookupField`, `fs.length`) and
`Lean.fromJson? v.toJson`.
Note: `Lean.FromJson Int`/`Nat` requires JSON integers with exponent 0; for JSON Schema
`"type": "integer"` payloads containing `1.0`, normalize with `Optimize.normalizeIntegralJson`. -/
def CertifiedCompiledValidator.decodeValidated {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (α : Type) [Lean.FromJson α] (v : Value) :
    Except DecodeError (ValidatedJson reg ctx s α) :=
  if hwfB : v.checkWellFormed then
    match hok : ccv.eval v with
    | true =>
      have hwf : v.WellFormed := (Value.checkWellFormed_iff v).mp hwfB
      have hval : Validates reg ctx s v := (ccv.eval_iff_validates v).mp hok
      match hdec : Lean.fromJson? (α := α) v.toJson with
      | .ok a => .ok ⟨v, a, hwf, hval, hdec⟩
      | .error msg => .error (.jsonDecodeError msg)
    | false =>
      .error (.validationErrors (evalGuarded reg ctx s v ccv.fallbackGuarded).errors)
  else
    .error (.runtimeError "JSON value contains duplicate object keys")

/-- Fast pre-compiled direct proof-carrying validation + decoding from a `Lean.Json` with an
existing `JsonWF j` witness (zero `checkJsonWF` traversal overhead!). -/
def CertifiedCompiledValidator.decodeValidatedJsonWF {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (α : Type) [Lean.FromJson α] (j : Lean.Json)
    (hwf : JsonWF j) :
    Except DecodeError (ValidatedDirectJson reg ctx s α) :=
  match hok : ccv.evalJson j with
  | true =>
    have hval : Validates reg ctx s (Value.ofJson j) :=
      (ccv.eval_iff_validates (Value.ofJson j)).mp ((ccv.evalJson_eq j hwf).symm.trans hok)
    match hdec : Lean.fromJson? (α := α) j with
    | .ok a => .ok ⟨j, a, hwf, hval, hdec⟩
    | .error msg => .error (.jsonDecodeError msg)
  | false =>
    .error (.validationErrors (evalGuarded reg ctx s (Value.ofJson j) ccv.fallbackGuarded).errors)

/-- Fast pre-compiled direct proof-carrying validation + decoding from `Lean.Json` (no
`ofJson → toJson` round-trip; zero-copy on Tiers 1–2!). Verifies `checkJsonWF j` in a single
pass and rejects malformed `Lean.Json` object trees with `.runtimeError` rather than risking
inconsistency between `Value.ofJson j` and `Lean.fromJson? j`.
For callers already holding `hwf : JsonWF j`, use `decodeValidatedJsonWF` to skip `checkJsonWF`. -/
def CertifiedCompiledValidator.decodeValidatedJson {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (α : Type) [Lean.FromJson α] (j : Lean.Json) :
    Except DecodeError (ValidatedDirectJson reg ctx s α) :=
  if hwfB : checkJsonWF j then
    ccv.decodeValidatedJsonWF α j (checkJsonWF_sound j hwfB)
  else
    .error (.runtimeError "malformed Lean.Json object tree (failed JsonWF check)")

/-- Validate `v : Value` using the verified compiled fast path with guardedness proof `h`,
then decode into `α` via `Lean.FromJson α`. -/
def decodeValidated (reg : Registry) (ctx : EvalCtx) (s : Schema) (α : Type)
    [Lean.FromJson α] (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    Except DecodeError (ValidatedJson reg ctx s α) :=
  (CertifiedCompiledValidator.compile reg ctx s h).decodeValidated α v

/-- Validate `j : Lean.Json` directly (no `ofJson → toJson` round-trip; zero-copy on Tiers 1–2!)
using the verified compiled fast path with guardedness proof `h`, then decode into `α`. -/
def decodeValidatedJson (reg : Registry) (ctx : EvalCtx) (s : Schema) (α : Type)
    [Lean.FromJson α] (j : Lean.Json)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    Except DecodeError (ValidatedDirectJson reg ctx s α) :=
  (CertifiedCompiledValidator.compile reg ctx s h).decodeValidatedJson α j

/-- Validate a well-formed `Value` (`v.WellFormed`) using a runtime `Validator`, then decode into
`α` via `Lean.FromJson α`. Rejects duplicate-key `Value.obj` inputs with `.runtimeError`. -/
def Validator.decodeAs (val : Validator) (α : Type) [Lean.FromJson α] (inst : Value)
    (maxDepthPerNode : Nat := 128) :
    Except DecodeError α :=
  if !inst.checkWellFormed then
    .error (.runtimeError "JSON value contains duplicate object keys")
  else
    match val.evaluate inst maxDepthPerNode with
    | .error msg => .error (.runtimeError msg)
    | .ok out =>
      if out.valid then
        match Lean.fromJson? (α := α) inst.toJson with
        | .ok a => .ok a
        | .error msg => .error (.jsonDecodeError msg)
      else
        .error (.validationErrors out.errors)

/-- Validate a `Lean.Json` using a runtime `Validator`, then decode into `α`.
Enforces `checkJsonWF j` at runtime, rejecting malformed `Lean.Json.obj` trees (unsorted or
duplicate keys) with `.runtimeError`. -/
def Validator.decodeJsonAs (val : Validator) (α : Type) [Lean.FromJson α] (j : Lean.Json)
    (maxDepthPerNode : Nat := 128) :
    Except DecodeError α :=
  if !checkJsonWF j then
    .error (.runtimeError "malformed Lean.Json object (unsorted or duplicate keys)")
  else
    match val.evaluate (Value.ofJson j) maxDepthPerNode with
    | .error msg => .error (.runtimeError msg)
    | .ok out =>
      if out.valid then
        match Lean.fromJson? (α := α) j with
        | .ok a => .ok a
        | .error msg => .error (.jsonDecodeError msg)
      else
        .error (.validationErrors out.errors)

theorem Validator.decodeAs_sound (val : Validator) (α : Type) [Lean.FromJson α] (inst : Value) (a : α)
    (maxDepthPerNode : Nat := 128)
    (h : val.decodeAs α inst maxDepthPerNode = .ok a) :
    inst.WellFormed ∧
    Validates val.registry val.rootCtx val.rootResource.schema inst ∧
    Lean.fromJson? inst.toJson = .ok a := by
  unfold Validator.decodeAs Validator.evaluate at h
  cases hwf : inst.checkWellFormed with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdyn : evalDynamic val.registry val.rootCtx val.rootResource.schema inst maxDepthPerNode with
    | err _ => simp [hdyn] at h
    | outOfFuel => simp [hdyn] at h
    | ok out =>
      simp only [hdyn] at h
      cases hv : out.valid with
      | false => simp [hv] at h
      | true =>
        simp only [hv, ↓reduceIte] at h
        cases hdec : Lean.fromJson? (α := α) inst.toJson with
        | error _ => simp [hdec] at h
        | ok a' =>
          simp only [hdec, Except.ok.injEq] at h
          subst h
          exact ⟨(Value.checkWellFormed_iff inst).mp hwf,
                 (evalDynamic_valid_iff _ _ _ _ _ out hdyn).mp hv, rfl⟩

theorem Validator.decodeJsonAs_sound (val : Validator) (α : Type) [Lean.FromJson α] (j : Lean.Json) (a : α)
    (maxDepthPerNode : Nat := 128)
    (h : val.decodeJsonAs α j maxDepthPerNode = .ok a) :
    JsonWF j ∧
    Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) ∧
    Lean.fromJson? j = .ok a := by
  unfold Validator.decodeJsonAs Validator.evaluate at h
  cases hwf : checkJsonWF j with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdyn : evalDynamic val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) maxDepthPerNode with
    | err _ => simp [hdyn] at h
    | outOfFuel => simp [hdyn] at h
    | ok out =>
      simp only [hdyn] at h
      cases hv : out.valid with
      | false => simp [hv] at h
      | true =>
        simp only [hv, ↓reduceIte] at h
        cases hdec : Lean.fromJson? (α := α) j with
        | error _ => simp [hdec] at h
        | ok a' =>
          simp only [hdec, Except.ok.injEq] at h
          subst h
          exact ⟨checkJsonWF_sound j hwf, (evalDynamic_valid_iff _ _ _ _ _ out hdyn).mp hv, rfl⟩

/-- Fast compiled validate-then-decode on a well-formed `Value` (uses verified compiled fast path
when valid, falling back to detailed error reporting only when invalid). Rejects duplicate-key
`Value.obj` inputs with `.runtimeError`. -/
def _root_.Jsonschema.Optimize.CompiledValidator.decodeAs
    (cv : CompiledValidator) (α : Type) [Lean.FromJson α] (inst : Value)
    (maxDepthPerNode : Nat := 128) :
    Except DecodeError α :=
  if !inst.checkWellFormed then
    .error (.runtimeError "JSON value contains duplicate object keys")
  else
    match cv.isValid inst with
    | .error msg => .error (.runtimeError msg)
    | .ok true =>
      match Lean.fromJson? (α := α) inst.toJson with
      | .ok a => .ok a
      | .error msg => .error (.jsonDecodeError msg)
    | .ok false =>
      let depth := match cv.fastTable with
        | some prog => max maxDepthPerNode (prog.maxRank + 1)
        | none => maxDepthPerNode
      match cv.evaluate inst depth with
      | .error msg => .error (.runtimeError msg)
      | .ok out =>
        if out.errors.isEmpty then
          .error (.runtimeError "validation failed without structured errors")
        else
          .error (.validationErrors out.errors)

/-- Fast compiled validate-then-decode on a `Lean.Json` value. Enforces `checkJsonWF j` at runtime,
rejecting malformed `Lean.Json.obj` trees (unsorted or duplicate keys) with `.runtimeError`.
Note: `Lean.FromJson Int`/`Nat` requires JSON integers with exponent 0; for JSON Schema
`"type": "integer"` inputs containing `1.0`, pass `Optimize.normalizeIntegralJson j`. -/
def _root_.Jsonschema.Optimize.CompiledValidator.decodeJsonAs
    (cv : CompiledValidator) (α : Type) [Lean.FromJson α] (j : Lean.Json)
    (maxDepthPerNode : Nat := 128) :
    Except DecodeError α :=
  if !checkJsonWF j then
    .error (.runtimeError "malformed Lean.Json object (unsorted or duplicate keys)")
  else
    match cv.isValidJson j with
    | .error msg => .error (.runtimeError msg)
    | .ok true =>
      match Lean.fromJson? (α := α) j with
      | .ok a => .ok a
      | .error msg => .error (.jsonDecodeError msg)
    | .ok false =>
      let depth := match cv.fastTable with
        | some prog => max maxDepthPerNode (prog.maxRank + 1)
        | none => maxDepthPerNode
      match cv.evaluate (Value.ofJson j) depth with
      | .error msg => .error (.runtimeError msg)
      | .ok out =>
        if out.errors.isEmpty then
          .error (.runtimeError "validation failed without structured errors")
        else
          .error (.validationErrors out.errors)

/-- **End-to-End Soundness of `CompiledValidator.decodeAs`**: whenever `decodeAs` returns `.ok a`,
the input `Value` is well-formed (no duplicate keys), satisfies the full declarative JSON Schema
specification `Spec.Validates`, AND `Lean.fromJson? inst.toJson = .ok a`. -/
theorem _root_.Jsonschema.Optimize.CompiledValidator.fromValidator_decodeAs_sound
    (val : Validator) (α : Type) [Lean.FromJson α] (inst : Value) (a : α)
    (maxDepthPerNode : Nat := 128)
    (h : (CompiledValidator.fromValidator val).decodeAs α inst maxDepthPerNode = .ok a) :
    inst.WellFormed ∧
    Validates val.registry val.rootCtx val.rootResource.schema inst ∧
    Lean.fromJson? inst.toJson = .ok a := by
  unfold CompiledValidator.decodeAs at h
  cases hwf : inst.checkWellFormed with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases his : (CompiledValidator.fromValidator val).isValid inst with
    | error _ => simp [his] at h
    | ok b =>
      cases b with
      | false =>
        simp only [his] at h
        split at h
        · cases h
        · split at h <;> cases h
      | true =>
        simp only [his] at h
        cases hdec : Lean.fromJson? (α := α) inst.toJson with
        | error _ => simp [hdec] at h
        | ok a' =>
          simp only [hdec, Except.ok.injEq] at h
          subst h
          exact ⟨(Value.checkWellFormed_iff inst).mp hwf,
                 (CompiledValidator.fromValidator_isValid_sound val inst true his).mp rfl, rfl⟩

/-- **Unconditional End-to-End Soundness of `CompiledValidator.decodeJsonAs`**: whenever
`decodeJsonAs` returns `.ok a`, the input `Lean.Json` is well-formed (`JsonWF j`), `Value.ofJson j`
satisfies the full declarative specification `Spec.Validates`, AND `Lean.fromJson? j = .ok a`. -/
theorem _root_.Jsonschema.Optimize.CompiledValidator.fromValidator_decodeJsonAs_sound
    (val : Validator) (α : Type) [Lean.FromJson α] (j : Lean.Json) (a : α)
    (maxDepthPerNode : Nat := 128)
    (h : (CompiledValidator.fromValidator val).decodeJsonAs α j maxDepthPerNode = .ok a) :
    JsonWF j ∧
    Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) ∧
    Lean.fromJson? j = .ok a := by
  unfold CompiledValidator.decodeJsonAs at h
  cases hwf : checkJsonWF j with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hjwf : JsonWF j := checkJsonWF_sound j hwf
    cases his : (CompiledValidator.fromValidator val).isValidJson j with
    | error _ => simp [his] at h
    | ok b =>
      cases b with
      | false =>
        simp only [his] at h
        split at h
        · cases h
        · split at h <;> cases h
      | true =>
        simp only [his] at h
        cases hdec : Lean.fromJson? (α := α) j with
        | error _ => simp [hdec] at h
        | ok a' =>
          simp only [hdec, Except.ok.injEq] at h
          subst h
          exact ⟨hjwf, (CompiledValidator.fromValidator_isValidJson_sound val j hjwf true his).mp rfl, rfl⟩

/-! ### Diamond-Free Schema Typeclasses (`HasDraft202012Schema` & `HasV1Schema`) + Built-in Instances -/

/-- Typeclass associating a Lean domain type `α` (which already implements `[Lean.FromJson α]`)
with a canonical Draft 2020-12 schema and a pre-compiled `CompiledValidator`.
Taking `[Lean.FromJson α]` as a parameter rather than `extends` eliminates typeclass diamonds.
Note: Zero-argument monomorphic instances (`Nat`, `Int`, custom structs) compile to process-cached
CAFs; for hot loops over polymorphic containers (`List α`, `Array α`, `Option α`), bind the
`CompiledValidator` once outside the loop. -/
class HasDraft202012Schema (α : Type) [Lean.FromJson α] where
  schema : Draft202012.Schema
  compiledValidator : CompiledValidator := CompiledValidator.fromDraft202012 schema
  compiledValidator_eq : compiledValidator = CompiledValidator.fromDraft202012 schema := by rfl

/-- Typeclass associating a Lean domain type `α` (which already implements `[Lean.FromJson α]`)
with a canonical JSON Schema v1 schema and a pre-compiled `CompiledValidator`.
Monomorphic instances are CAF-cached; bind a `CompiledValidator` outside hot loops for
polymorphic containers (`List α`, `Array α`, `Option α`). -/
class HasV1Schema (α : Type) [Lean.FromJson α] where
  schema : V1.Schema
  compiledValidator : CompiledValidator := CompiledValidator.fromV1 schema
  compiledValidator_eq : compiledValidator = CompiledValidator.fromV1 schema := by rfl

-- Built-in Draft 2020-12 schema instances for standard Lean & Jsonschema types
/-- `Lean.FromJson Unit` expects the empty JSON object `{}` (`{"type": "object", "maxProperties": 0}`). -/
instance : HasDraft202012Schema Unit where
  schema := .obj { «type» := some (.single .object), maxProperties := some 0 }

instance : HasDraft202012Schema Bool where
  schema := .obj { «type» := some (.single .boolean) }

/-- Non-negative JSON Schema `"integer"`. Note: `Lean.FromJson Nat` requires exponent 0 (rejecting
`1.0`); normalize zero-fraction numbers with `Optimize.normalizeIntegralJson` if desired. -/
instance : HasDraft202012Schema Nat where
  schema := .obj { «type» := some (.single .integer), minimum := some (Decimal.ofNat 0) }

/-- JSON Schema `"integer"`. Note: `Lean.FromJson Int` requires exponent 0 (rejecting `1.0`);
normalize zero-fraction numbers with `Optimize.normalizeIntegralJson` if desired. -/
instance : HasDraft202012Schema Int where
  schema := .obj { «type» := some (.single .integer) }

instance : HasDraft202012Schema Decimal where
  schema := .obj { «type» := some (.single .number) }

instance : HasDraft202012Schema String where
  schema := .obj { «type» := some (.single .string) }

instance : HasDraft202012Schema SimpleType where
  schema := .obj {
    «type» := some (.single .string)
    «enum» := some [.str "null", .str "boolean", .str "object", .str "array",
                    .str "number", .str "string", .str "integer"]
  }

instance : HasDraft202012Schema JsonPointer where
  schema := .obj { «type» := some (.single .string) }

instance : HasDraft202012Schema Value where
  schema := .top

instance : HasDraft202012Schema Lean.Json where
  schema := .top

instance {α : Type} [Lean.FromJson α] [HasDraft202012Schema α] : HasDraft202012Schema (Option α) where
  schema := .obj {
    anyOf := some ⟨.obj { «type» := some (.single .null) }, [HasDraft202012Schema.schema (α := α)]⟩
  }

instance {α : Type} [Lean.FromJson α] [HasDraft202012Schema α] : HasDraft202012Schema (List α) where
  schema := .obj {
    «type» := some (.single .array)
    items := some (HasDraft202012Schema.schema (α := α))
  }

instance {α : Type} [Lean.FromJson α] [HasDraft202012Schema α] : HasDraft202012Schema (Array α) where
  schema := .obj {
    «type» := some (.single .array)
    items := some (HasDraft202012Schema.schema (α := α))
  }

-- Built-in JSON Schema v1 instances for standard Lean & Jsonschema types
/-- `Lean.FromJson Unit` expects the empty JSON object `{}` (`{"type": "object", "maxProperties": 0}`). -/
instance : HasV1Schema Unit where
  schema := .obj { «type» := some (.single .object), maxProperties := some 0 }

instance : HasV1Schema Bool where
  schema := .obj { «type» := some (.single .boolean) }

/-- Non-negative JSON Schema `"integer"`. Note: `Lean.FromJson Nat` requires exponent 0 (rejecting
`1.0`); normalize zero-fraction numbers with `Optimize.normalizeIntegralJson` if desired. -/
instance : HasV1Schema Nat where
  schema := .obj { «type» := some (.single .integer), minimum := some (Decimal.ofNat 0) }

/-- JSON Schema `"integer"`. Note: `Lean.FromJson Int` requires exponent 0 (rejecting `1.0`);
normalize zero-fraction numbers with `Optimize.normalizeIntegralJson` if desired. -/
instance : HasV1Schema Int where
  schema := .obj { «type» := some (.single .integer) }

instance : HasV1Schema Decimal where
  schema := .obj { «type» := some (.single .number) }

instance : HasV1Schema String where
  schema := .obj { «type» := some (.single .string) }

instance : HasV1Schema SimpleType where
  schema := .obj {
    «type» := some (.single .string)
    «enum» := some [.str "null", .str "boolean", .str "object", .str "array",
                    .str "number", .str "string", .str "integer"]
  }

instance : HasV1Schema JsonPointer where
  schema := .obj { «type» := some (.single .string) }

instance : HasV1Schema Value where
  schema := .top

instance : HasV1Schema Lean.Json where
  schema := .top

instance {α : Type} [Lean.FromJson α] [HasV1Schema α] : HasV1Schema (Option α) where
  schema := .obj {
    anyOf := some ⟨.obj { «type» := some (.single .null) }, [HasV1Schema.schema (α := α)]⟩
  }

instance {α : Type} [Lean.FromJson α] [HasV1Schema α] : HasV1Schema (List α) where
  schema := .obj {
    «type» := some (.single .array)
    items := some (HasV1Schema.schema (α := α))
  }

instance {α : Type} [Lean.FromJson α] [HasV1Schema α] : HasV1Schema (Array α) where
  schema := .obj {
    «type» := some (.single .array)
    items := some (HasV1Schema.schema (α := α))
  }

end Jsonschema.Eval
