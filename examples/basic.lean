import Jsonschema

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems

/-! ### 1. Dialect-Typed Schemas (`Draft202012.Schema` & `V1.Schema`) & Runtime Validation -/

/-- Strictly deserialize JSON into a typed `Draft202012.Schema`, then compile (total!). -/
def checkJsonExample : Except String Bool := do
  let schema ← (Draft202012.parse
    "{\"type\": \"object\", \"properties\": {\"name\": {\"type\": \"string\"}, \"age\": {\"type\": \"integer\", \"minimum\": 0}}, \"required\": [\"name\"]}").mapError toString
  let instanceJson ← Lean.Json.parse
    "{\"name\": \"Ada\", \"age\": 36}"
  let validator := Draft202012.compile schema
  validator.isValidJson instanceJson

/-! ### 2. Compile-Time Schema Literals (`draft202012%` / `v1%`) & Typed Decoding -/

structure Person where
  name : String
  age : Nat
  deriving Repr, DecidableEq, Lean.FromJson

/-- Parsed and strictly validated at Lean compile time into a typed `Draft202012.Schema`! -/
def personSchema : Draft202012.Schema := draft202012% r#"{
  "type": "object",
  "properties": {
    "name": { "type": "string", "minLength": 1 },
    "age": { "type": "integer", "minimum": 0 }
  },
  "required": ["name", "age"],
  "additionalProperties": false
}"#

instance : HasDraft202012Schema Person where
  schema := personSchema

/-- Validate JSON against `personSchema` and decode directly into a typed `Person`. -/
def decodePerson (j : Lean.Json) : Except DecodeError Person :=
  Draft202012.decodeChecked Person j

/-! ### 3. Proof-Carrying Validation & Decoding (Automatic `jsonschema_wf`) -/

def positiveEvenSchema : Draft202012.Schema := draft202012% r#"{
  "type": "integer",
  "minimum": 2,
  "multipleOf": 2
}"#

/-- Proof-carrying validation & decoding into `ValidatedJson` — `jsonschema_wf` discharges
termination automatically on `Draft202012.Schema`! -/
def decodePositiveEven (v : Value) :
    Except DecodeError (ValidatedJson Registry.empty Draft202012.defaultCtx positiveEvenSchema.toCore Nat) :=
  Draft202012.decodeValidated positiveEvenSchema Nat v

/-- Pre-compiled proof-carrying validator (`CertifiedCompiledValidator`) reused directly on
`Lean.Json` inputs (zero `ofJson → toJson` round-trip on Tiers 1–2!). -/
def personCertified :
    CertifiedCompiledValidator Registry.empty Draft202012.defaultCtx personSchema.toCore :=
  Draft202012.compileCertified personSchema

/-- Guarded recursive Draft 2020-12 schema compiled once into a `CertifiedCompiledValidator`
via `compileCertifiedRec` (discharged automatically by `jsonschema_wf`!). -/
def intListSchema : Draft202012.Schema := draft202012% r##"{
  "type": "object",
  "properties": {
    "head": { "type": "integer" },
    "tail": { "$ref": "#" }
  },
  "required": ["head"]
}"##

def intListCertified :
    CertifiedCompiledValidator (Draft202012.singletonRegistry "" intListSchema)
      (Draft202012.singletonCtx "") intListSchema.toCore :=
  Draft202012.compileCertifiedRec intListSchema

/-! ### 4. Serialization Round-Trip & Dialect-Native Simplifier Equivalence -/

/-- Unconditional round-trip: serializing `personSchema` and deserializing back recovers `personSchema`. -/
theorem personSchema_roundtrip :
    Draft202012.fromValue personSchema.toValue = .ok personSchema :=
  Draft202012.Schema.fromValue_toValue personSchema

def redundantV1Schema : V1.Schema := v1% r#"{
  "type": "integer",
  "minimum": 0,
  "exclusiveMinimum": 5,
  "minLength": 10,
  "allOf": [true]
}"#

/-- Type-preserving `V1.simplify` returns a strictly typed `V1.Schema` with unconditional `V1.SchemaEquiv`! -/
theorem redundantV1_equiv_simplified :
    V1.SchemaEquiv (V1.simplify redundantV1Schema) redundantV1Schema :=
  V1.simplify_equiv redundantV1Schema

/-! ### 5. Runtime Assertions (Verified During Compilation) -/

#guard (match checkJsonExample with | .ok true => true | _ => false)
#guard (Draft202012.compile personSchema).isUsingFastPath == true
#guard (Draft202012.compile personSchema).isValidFast (.obj [("name", .str "Ada"), ("age", .num 36)]) == true
#guard (match Lean.Json.parse "{\"name\": \"Ada\", \"age\": 36}" with
        | .ok j => match decodePerson j with
          | .ok p => p == { name := "Ada", age := 36 }
          | .error _ => false
        | .error _ => false)
#guard (match Lean.Json.parse "{\"name\": \"Ada\", \"age\": 36}" with
        | .ok j => match personCertified.decodeValidatedJson Person j with
          | .ok vd => vd.value == { name := "Ada", age := 36 }
          | .error _ => false
        | .error _ => false)
#guard (match Lean.Json.parse "{\"name\": \"\", \"age\": 36}" with
        | .ok j => match decodePerson j with
          | .error (.validationErrors errs) => !errs.isEmpty
          | _ => false
        | .error _ => false)
#guard (match decodePositiveEven (.num (Decimal.ofNat 42)) with
        | .ok vj => vj.value == 42
        | .error _ => false)
#guard (match decodePositiveEven (.num (Decimal.ofNat 3)) with
        | .error (.validationErrors errs) => !errs.isEmpty
        | _ => false)
-- Built-in `HasDraft202012Schema` / `HasV1Schema` container & primitive instances:
#guard (match Lean.Json.parse "[1, 2, 3]" with
        | .ok j => match Draft202012.decodeChecked (List Nat) j with
          | .ok xs => xs == [1, 2, 3] | .error _ => false
        | .error _ => false)
#guard (match V1.decodeChecked (Option Int) .null with
        | .ok none => true | _ => false)
#guard (match Draft202012.decodeChecked Decimal (.num ⟨314, 2⟩) with
        | .ok d => d == Decimal.mk 314 2 | .error _ => false)
-- Certified recursive Tier-3 validation:
#guard intListCertified.usingFastPath == true
#guard intListCertified.eval (.obj [("head", .num 1), ("tail", .obj [("head", .num 2)])]) == true
#guard intListCertified.eval (.obj [("head", .num 1), ("tail", .obj [("head", .str "bad")])]) == false
#guard (match (V1.compile (V1.simplify redundantV1Schema)).isValid (.num (Decimal.ofNat 6)) with
        | .ok true => true | _ => false)
#guard (match (V1.compile (V1.simplify redundantV1Schema)).isValid (.num (Decimal.ofNat 5)) with
        | .ok false => true | _ => false)
#guard ((V1.simplify redundantV1Schema).toValue ==
        (V1.Schema.obj {
          «type» := some (.single .integer)
          exclusiveMinimum := some (Decimal.ofInt 5)
        }).toValue)
