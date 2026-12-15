module

@[expose] public section

namespace Jsonschema

/-!
# JSON Schema Dialects & Active Vocabularies

Defines `Dialect` (`draft202012`, `v1`), `Vocabularies` (Draft 2020-12 `$vocabulary` flags and v1
defaults), and `Specification` pairing a dialect with its active keyword vocabularies.
-/

/--
Supported JSON Schema specification dialects.
-/
inductive Dialect where
  | draft202012
  | v1
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/--
Active keyword vocabularies for a schema resource (Draft 2020-12 `$vocabulary` & v1).
-/
structure Vocabularies where
  core : Bool := true
  applicator : Bool := true
  unevaluated : Bool := true
  validation : Bool := true
  metaData : Bool := true
  formatAnnotation : Bool := true
  formatAssertion : Bool := false
  content : Bool := true
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Vocabularies

/-- Standard Draft 2020-12 default vocabularies (format is annotation-only). -/
def draft202012Default : Vocabularies :=
  { core := true
    applicator := true
    unevaluated := true
    validation := true
    metaData := true
    formatAnnotation := true
    formatAssertion := false
    content := true }

/-- Standard v1 vocabularies (currently format annotation-only; format assertion planned). -/
def v1Default : Vocabularies :=
  { core := true
    applicator := true
    unevaluated := true
    validation := true
    metaData := true
    formatAnnotation := true
    formatAssertion := false
    content := true }

/-- Draft 2020-12 standard vocabulary URIs. -/
def coreUri : String := "https://json-schema.org/draft/2020-12/vocab/core"
def applicatorUri : String := "https://json-schema.org/draft/2020-12/vocab/applicator"
def unevaluatedUri : String := "https://json-schema.org/draft/2020-12/vocab/unevaluated"
def validationUri : String := "https://json-schema.org/draft/2020-12/vocab/validation"
def metaDataUri : String := "https://json-schema.org/draft/2020-12/vocab/meta-data"
def formatAnnotationUri : String := "https://json-schema.org/draft/2020-12/vocab/format-annotation"
def formatAssertionUri : String := "https://json-schema.org/draft/2020-12/vocab/format-assertion"
def contentUri : String := "https://json-schema.org/draft/2020-12/vocab/content"

/--
Build an active `Vocabularies` set from a Draft 2020-12 `$vocabulary` map.
Per Draft 2020-12 §8.1.2, only listed vocabularies are enabled (core is always enabled).
Unknown optional vocabularies (`false`) are ignored; unknown required vocabularies (`true`)
are reported as errors if strict vocabulary checking is requested.
-/
def fromVocabularyMap (entries : List (String × Bool)) : Vocabularies :=
  let has (u : String) : Bool := entries.any fun (k, _) => k == u
  { core := true
    applicator := has applicatorUri
    unevaluated := has unevaluatedUri
    validation := has validationUri
    metaData := has metaDataUri
    formatAnnotation := has formatAnnotationUri
    formatAssertion := has formatAssertionUri
    content := has contentUri }

end Vocabularies

namespace Dialect

def draft202012Uri : String := "https://json-schema.org/draft/2020-12/schema"
def v1Uri : String := "https://json-schema.org/v1"
def v1_2026Uri : String := "https://json-schema.org/v1/2026"

def canonicalUri : Dialect → String
  | .draft202012 => draft202012Uri
  | .v1 => v1Uri

def defaultVocabularies : Dialect → Vocabularies
  | .draft202012 => Vocabularies.draft202012Default
  | .v1 => Vocabularies.v1Default

/-- Strip optional trailing empty fragment `'#'` when matching standard `$schema` URIs. -/
def normalizeSchemaUri (u : String) : String :=
  if u.endsWith "#" then (u.dropEnd 1).toString else u

def fromStandardUri? (uri : String) : Option Dialect :=
  match normalizeSchemaUri uri with
  | "https://json-schema.org/draft/2020-12/schema"
  | "http://json-schema.org/draft/2020-12/schema" => some .draft202012
  | "https://json-schema.org/v1"
  | "https://json-schema.org/v1/2026" => some .v1
  | _ => none

end Dialect

/--
A `Specification` pairs a JSON Schema `Dialect` with its active `Vocabularies`
(analogous to `referencing.Specification`).
-/
structure Specification where
  dialect : Dialect := .draft202012
  vocabularies : Vocabularies := Vocabularies.draft202012Default
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Specification

def draft202012 : Specification :=
  { dialect := .draft202012, vocabularies := Vocabularies.draft202012Default }

def v1 : Specification :=
  { dialect := .v1, vocabularies := Vocabularies.v1Default }

end Specification

instance : LawfulBEq Dialect where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Vocabularies where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp_all [BEq.beq, instBEqVocabularies.beq]
  rfl {a} := by cases a; simp [BEq.beq, instBEqVocabularies.beq]

instance : LawfulBEq Specification where
  eq_of_beq {a b} h := by
    cases a with | mk d1 v1 =>
    cases b with | mk d2 v2 =>
    have ⟨hd, hv⟩ : (d1 == d2) = true ∧ (v1 == v2) = true := Bool.and_eq_true _ _ |>.mp h
    rw [eq_of_beq hd, eq_of_beq hv]
  rfl {a} := by
    cases a with | mk d v =>
    exact Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true d, beq_self_eq_true v⟩

end Jsonschema
