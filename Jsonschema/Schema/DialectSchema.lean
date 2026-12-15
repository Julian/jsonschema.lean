module

public import Jsonschema.Schema.Draft202012
public import Jsonschema.Schema.V1

@[expose] public section

namespace Jsonschema

/-!
# Heterogeneous Dialect-Tagged Schema (`DialectSchema`)

Combines `Draft202012.Schema` and `V1.Schema` into a single tagged sum type for
multi-dialect `Resource`s and `Registry`s (e.g. compound documents where a Draft 2020-12
schema references a v1 resource or vice versa).
-/

inductive DialectSchema where
  | draft202012 (schema : Draft202012.Schema)
  | v1 (schema : V1.Schema)
  deriving Repr, DecidableEq

namespace DialectSchema

instance : Inhabited DialectSchema := ⟨.draft202012 .top⟩

def dialect : DialectSchema → Dialect
  | .draft202012 _ => .draft202012
  | .v1 _ => .v1

def specification : DialectSchema → Specification
  | .draft202012 _ => Specification.draft202012
  | .v1 _ => Specification.v1

def toCore : DialectSchema → Schema
  | .draft202012 s => s.toCore
  | .v1 s => s.toCore

def toValue : DialectSchema → Value
  | .draft202012 s => s.toValue
  | .v1 s => s.toValue

def toJson (ds : DialectSchema) : Lean.Json :=
  ds.toValue.toJson

instance : Lean.ToJson DialectSchema := ⟨toJson⟩

def fromValue (d : Dialect) (v : Value) : Except SchemaError DialectSchema :=
  match d with
  | .draft202012 => (Draft202012.Schema.fromValue v).map .draft202012
  | .v1 => (V1.Schema.fromValue v).map .v1

def fromJson (d : Dialect) (j : Lean.Json) : Except SchemaError DialectSchema :=
  fromValue d (Value.ofJson j)

def parse (d : Dialect) (s : String) : Except SchemaError DialectSchema :=
  match Value.parse s with
  | .error e => .error (SchemaError.atPtr JsonPointer.empty s!"JSON parse error: {e}")
  | .ok v => fromValue d v

/-- Unconditional round-trip theorem for dialect-tagged schemas! -/
theorem fromValue_toValue (ds : DialectSchema) :
    fromValue ds.dialect ds.toValue = .ok ds := by
  cases ds with
  | draft202012 s =>
    simp [dialect, toValue, fromValue, Draft202012.Schema.fromValue_toValue, Except.map]
  | v1 s =>
    simp [dialect, toValue, fromValue, V1.Schema.fromValue_toValue, Except.map]

end DialectSchema

end Jsonschema
