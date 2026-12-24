module

public import Jsonschema.Data.Value
public import Jsonschema.Referencing.Resource

@[expose] public section

namespace Jsonschema.Referencing

/-!
Pre-bundled official JSON Schema meta-schemas for Draft 2020-12 and v1
so schema validation against metaschemas (`$ref: "https://json-schema.org/draft/2020-12/schema"`,
custom `$vocabulary` metaschemas, etc.) works completely offline.

In addition to the verbatim official JSON strings (`allRaw`), every official meta-schema is
provided as a strictly typed `Draft202012.Schema` / `V1.Schema` AST (`*Typed`) and pre-built
`Resource` (`standardResources`) so `Registry.standardMetaschemas` requires zero JSON parsing
at startup and is 100% transparent to the Lean kernel.
-/
namespace Metaschemas

/-- Pattern for Draft 2020-12 `$id` (no non-empty fragment). -/
def draft202012IdPattern : String := "^[^#]*#?$"

/-- Pattern for Draft 2020-12 `$anchor` / `$dynamicAnchor`. -/
def draft202012AnchorPattern : String := "^[A-Za-z_][-A-Za-z0-9._]*$"

/-- Pattern for v1 `$id` / `$schema` (no `#` allowed). -/
def v1NoFragmentPattern : String := "^[^#]*$"

/-- Pattern for v1 `x-*` extension keywords. -/
def v1ExtensionPrefixPattern : String := "^x-"

/-- Pattern for v1 allowed `propertyNames`. -/
def v1PropertyNamesPattern : String :=
  "^[^$]|^\\$(id|schema|ref|anchor|dynamicRef|dynamicAnchor|comment|defs|vocabulary)$"

/-- Pattern for v1 Unicode XML-Name-style `$anchor` / `$dynamicAnchor` / `$dynamicRef`. -/
def v1AnchorPattern : String :=
  "^[_A-Za-z\\u00C0-\\u00D6\\u00D8-\\u00F6\\u00F8-\\u02FF\\u0370-\\u037D\\u037F-\\u1FFF\\u200C-\\u200D\\u2070-\\u218F\\u2C00-\\u2FEF\\u3001-\\uD7FF\\uF900-\\uFDCF\\uFDF0-\\uFFFD\\u{10000}-\\u{EFFFF}][-_A-Za-z0-9.\\u00C0-\\u00D6\\u00D8-\\u00F6\\u00F8-\\u02FF\\u0370-\\u037D\\u037F-\\u1FFF\\u200C-\\u200D\\u2070-\\u218F\\u2C00-\\u2FEF\\u3001-\\uD7FF\\uF900-\\uFDCF\\uFDF0-\\uFFFD\\u{10000}-\\u{EFFFF}\\u00B7\\u0300-\\u036F\\u203F-\\u2040]*$"

def draft202012Core : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/core",
  "$dynamicAnchor": "meta",
  "title": "Core vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "$id": { "$ref": "#/$defs/uriReferenceString", "$comment": "Non-empty fragments not allowed.", "pattern": "^[^#]*#?$" },
    "$schema": { "$ref": "#/$defs/uriString" },
    "$ref": { "$ref": "#/$defs/uriReferenceString" },
    "$anchor": { "$ref": "#/$defs/anchorString" },
    "$dynamicRef": { "$ref": "#/$defs/uriReferenceString" },
    "$dynamicAnchor": { "$ref": "#/$defs/anchorString" },
    "$vocabulary": {
      "type": "object",
      "propertyNames": { "$ref": "#/$defs/uriString" },
      "additionalProperties": { "type": "boolean" }
    },
    "$comment": { "type": "string" },
    "$defs": {
      "type": "object",
      "additionalProperties": { "$dynamicRef": "#meta" }
    }
  },
  "$defs": {
    "anchorString": { "type": "string", "pattern": "^[A-Za-z_][-A-Za-z0-9._]*$" },
    "uriString": { "type": "string", "format": "uri" },
    "uriReferenceString": { "type": "string", "format": "uri-reference" }
  }
}"##

def draft202012Applicator : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/applicator",
  "$dynamicAnchor": "meta",
  "title": "Applicator vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "prefixItems": { "$ref": "#/$defs/schemaArray" },
    "items": { "$dynamicRef": "#meta" },
    "contains": { "$dynamicRef": "#meta" },
    "additionalProperties": { "$dynamicRef": "#meta" },
    "properties": { "type": "object", "additionalProperties": { "$dynamicRef": "#meta" }, "default": {} },
    "patternProperties": { "type": "object", "additionalProperties": { "$dynamicRef": "#meta" }, "propertyNames": { "format": "regex" }, "default": {} },
    "dependentSchemas": { "type": "object", "additionalProperties": { "$dynamicRef": "#meta" }, "default": {} },
    "propertyNames": { "$dynamicRef": "#meta" },
    "if": { "$dynamicRef": "#meta" },
    "then": { "$dynamicRef": "#meta" },
    "else": { "$dynamicRef": "#meta" },
    "allOf": { "$ref": "#/$defs/schemaArray" },
    "anyOf": { "$ref": "#/$defs/schemaArray" },
    "oneOf": { "$ref": "#/$defs/schemaArray" },
    "not": { "$dynamicRef": "#meta" }
  },
  "$defs": {
    "schemaArray": { "type": "array", "minItems": 1, "items": { "$dynamicRef": "#meta" } }
  }
}"##

def draft202012Unevaluated : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/unevaluated",
  "$dynamicAnchor": "meta",
  "title": "Unevaluated applicator vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "unevaluatedItems": { "$dynamicRef": "#meta" },
    "unevaluatedProperties": { "$dynamicRef": "#meta" }
  }
}"##

def draft202012Validation : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/validation",
  "$dynamicAnchor": "meta",
  "title": "Validation vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "type": {
      "anyOf": [
        { "$ref": "#/$defs/simpleTypes" },
        { "type": "array", "items": { "$ref": "#/$defs/simpleTypes" }, "minItems": 1, "uniqueItems": true }
      ]
    },
    "const": true,
    "enum": { "type": "array", "items": true },
    "multipleOf": { "type": "number", "exclusiveMinimum": 0 },
    "maximum": { "type": "number" },
    "exclusiveMaximum": { "type": "number" },
    "minimum": { "type": "number" },
    "exclusiveMinimum": { "type": "number" },
    "maxLength": { "$ref": "#/$defs/nonNegativeInteger" },
    "minLength": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "pattern": { "type": "string", "format": "regex" },
    "maxItems": { "$ref": "#/$defs/nonNegativeInteger" },
    "minItems": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "uniqueItems": { "type": "boolean", "default": false },
    "maxContains": { "$ref": "#/$defs/nonNegativeInteger" },
    "minContains": { "$ref": "#/$defs/nonNegativeInteger", "default": 1 },
    "maxProperties": { "$ref": "#/$defs/nonNegativeInteger" },
    "minProperties": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "required": { "$ref": "#/$defs/stringArray" },
    "dependentRequired": { "type": "object", "additionalProperties": { "$ref": "#/$defs/stringArray" } }
  },
  "$defs": {
    "nonNegativeInteger": { "type": "integer", "minimum": 0 },
    "nonNegativeIntegerDefault0": { "$ref": "#/$defs/nonNegativeInteger", "default": 0 },
    "simpleTypes": { "enum": ["array", "boolean", "integer", "null", "number", "object", "string"] },
    "stringArray": { "type": "array", "items": { "type": "string" }, "uniqueItems": true, "default": [] }
  }
}"##

def draft202012MetaData : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/meta-data",
  "$dynamicAnchor": "meta",
  "title": "Meta-data vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "title": { "type": "string" },
    "description": { "type": "string" },
    "default": true,
    "deprecated": { "type": "boolean", "default": false },
    "readOnly": { "type": "boolean", "default": false },
    "writeOnly": { "type": "boolean", "default": false },
    "examples": { "type": "array", "items": true }
  }
}"##

def draft202012FormatAnnotation : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/format-annotation",
  "$dynamicAnchor": "meta",
  "title": "Format vocabulary meta-schema for annotation results",
  "type": ["object", "boolean"],
  "properties": {
    "format": { "type": "string" }
  }
}"##

def draft202012FormatAssertion : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/format-assertion",
  "$dynamicAnchor": "meta",
  "title": "Format vocabulary meta-schema for assertion results",
  "type": ["object", "boolean"],
  "properties": {
    "format": { "type": "string" }
  }
}"##

def draft202012Content : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/meta/content",
  "$dynamicAnchor": "meta",
  "title": "Content vocabulary meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "contentEncoding": { "type": "string" },
    "contentMediaType": { "type": "string" },
    "contentSchema": { "$dynamicRef": "#meta" }
  }
}"##

def draft202012Schema : String :=
r##"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://json-schema.org/draft/2020-12/schema",
  "$vocabulary": {
    "https://json-schema.org/draft/2020-12/vocab/core": true,
    "https://json-schema.org/draft/2020-12/vocab/applicator": true,
    "https://json-schema.org/draft/2020-12/vocab/unevaluated": true,
    "https://json-schema.org/draft/2020-12/vocab/validation": true,
    "https://json-schema.org/draft/2020-12/vocab/meta-data": true,
    "https://json-schema.org/draft/2020-12/vocab/format-annotation": true,
    "https://json-schema.org/draft/2020-12/vocab/content": true
  },
  "$dynamicAnchor": "meta",
  "title": "Core and Validation specifications meta-schema",
  "allOf": [
    { "$ref": "meta/core" },
    { "$ref": "meta/applicator" },
    { "$ref": "meta/unevaluated" },
    { "$ref": "meta/validation" },
    { "$ref": "meta/meta-data" },
    { "$ref": "meta/format-annotation" },
    { "$ref": "meta/content" }
  ],
  "type": ["object", "boolean"],
  "$comment": "This meta-schema also defines keywords that have appeared in previous drafts in order to prevent incompatible extensions as they remain in common use.",
  "properties": {
    "definitions": { "$comment": "\"definitions\" has been replaced by \"$defs\".", "type": "object", "additionalProperties": { "$dynamicRef": "#meta" }, "deprecated": true, "default": {} },
    "dependencies": { "$comment": "\"dependencies\" has been split and replaced by \"dependentSchemas\" and \"dependentRequired\" in order to serve their differing semantics.", "type": "object", "additionalProperties": { "anyOf": [ { "$dynamicRef": "#meta" }, { "$ref": "meta/validation#/$defs/stringArray" } ] }, "deprecated": true, "default": {} },
    "$recursiveAnchor": { "$comment": "\"$recursiveAnchor\" has been replaced by \"$dynamicAnchor\".", "$ref": "meta/core#/$defs/anchorString", "deprecated": true },
    "$recursiveRef": { "$comment": "\"$recursiveRef\" has been replaced by \"$dynamicRef\".", "$ref": "meta/core#/$defs/uriReferenceString", "deprecated": true }
  }
}"##

def v1Schema : String :=
r##"{
  "$schema": "https://json-schema.org/v1",
  "$id": "https://json-schema.org/v1/2026",
  "$dynamicAnchor": "meta",
  "title": "JSON Schema Core and Validation specification meta-schema",
  "type": ["object", "boolean"],
  "properties": {
    "$id": { "$ref": "#/$defs/iriReferenceString", "pattern": "^[^#]*$" },
    "$schema": { "$ref": "#/$defs/iriString", "pattern": "^[^#]*$" },
    "$ref": { "$ref": "#/$defs/iriReferenceString" },
    "$anchor": { "$ref": "#/$defs/anchorString" },
    "$dynamicRef": { "$ref": "#/$defs/anchorString" },
    "$dynamicAnchor": { "$ref": "#/$defs/anchorString" },
    "$comment": { "type": "string" },
    "$defs": { "type": "object", "additionalProperties": { "$dynamicRef": "meta" } },
    "title": { "type": "string" },
    "description": { "type": "string" },
    "default": true,
    "deprecated": { "type": "boolean", "default": false },
    "readOnly": { "type": "boolean", "default": false },
    "writeOnly": { "type": "boolean", "default": false },
    "examples": { "type": "array", "items": true },
    "prefixItems": { "$ref": "#/$defs/schemaArray" },
    "items": { "$dynamicRef": "meta" },
    "maxContains": { "$ref": "#/$defs/nonNegativeInteger" },
    "minContains": { "$ref": "#/$defs/nonNegativeInteger", "default": 1 },
    "contains": { "$dynamicRef": "meta" },
    "additionalProperties": { "$dynamicRef": "meta" },
    "properties": { "type": "object", "additionalProperties": { "$dynamicRef": "meta" }, "default": {} },
    "patternProperties": { "type": "object", "additionalProperties": { "$dynamicRef": "meta" }, "propertyNames": { "format": "regex" }, "default": {} },
    "dependentSchemas": { "type": "object", "additionalProperties": { "$dynamicRef": "meta" }, "default": {} },
    "propertyNames": { "$dynamicRef": "meta" },
    "if": { "$dynamicRef": "meta" },
    "then": { "$dynamicRef": "meta" },
    "else": { "$dynamicRef": "meta" },
    "allOf": { "$ref": "#/$defs/schemaArray" },
    "anyOf": { "$ref": "#/$defs/schemaArray" },
    "oneOf": { "$ref": "#/$defs/schemaArray" },
    "not": { "$dynamicRef": "meta" },
    "unevaluatedItems": { "$dynamicRef": "meta" },
    "unevaluatedProperties": { "$dynamicRef": "meta" },
    "type": {
      "anyOf": [
        { "$ref": "#/$defs/simpleTypes" },
        { "type": "array", "items": { "$ref": "#/$defs/simpleTypes" }, "minItems": 1, "uniqueItems": true }
      ]
    },
    "const": true,
    "enum": { "type": "array", "items": true },
    "multipleOf": { "type": "number", "exclusiveMinimum": 0 },
    "maximum": { "type": "number" },
    "exclusiveMaximum": { "type": "number" },
    "minimum": { "type": "number" },
    "exclusiveMinimum": { "type": "number" },
    "maxLength": { "$ref": "#/$defs/nonNegativeInteger" },
    "minLength": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "pattern": { "type": "string", "format": "regex" },
    "maxItems": { "$ref": "#/$defs/nonNegativeInteger" },
    "minItems": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "uniqueItems": { "type": "boolean", "default": false },
    "maxProperties": { "$ref": "#/$defs/nonNegativeInteger" },
    "minProperties": { "$ref": "#/$defs/nonNegativeIntegerDefault0" },
    "required": { "$ref": "#/$defs/stringArray" },
    "dependentRequired": { "type": "object", "additionalProperties": { "$ref": "#/$defs/stringArray" } },
    "format": { "type": "string" },
    "contentEncoding": { "type": "string" },
    "contentMediaType": { "type": "string" },
    "contentSchema": { "$dynamicRef": "meta" }
  },
  "patternProperties": { "^x-": true },
  "propertyNames": { "pattern": "^[^$]|^\\$(id|schema|ref|anchor|dynamicRef|dynamicAnchor|comment|defs|vocabulary)$" },
  "$dynamicRef": "extension",
  "unevaluatedProperties": false,
  "$defs": {
    "extension": { "$dynamicAnchor": "extension" },
    "anchorString": {
      "type": "string",
      "pattern": "^[_A-Za-z\\u00C0-\\u00D6\\u00D8-\\u00F6\\u00F8-\\u02FF\\u0370-\\u037D\\u037F-\\u1FFF\\u200C-\\u200D\\u2070-\\u218F\\u2C00-\\u2FEF\\u3001-\\uD7FF\\uF900-\\uFDCF\\uFDF0-\\uFFFD\\u{10000}-\\u{EFFFF}][-_A-Za-z0-9.\\u00C0-\\u00D6\\u00D8-\\u00F6\\u00F8-\\u02FF\\u0370-\\u037D\\u037F-\\u1FFF\\u200C-\\u200D\\u2070-\\u218F\\u2C00-\\u2FEF\\u3001-\\uD7FF\\uF900-\\uFDCF\\uFDF0-\\uFFFD\\u{10000}-\\u{EFFFF}\\u00B7\\u0300-\\u036F\\u203F-\\u2040]*$"
    },
    "iriString": { "type": "string", "format": "iri" },
    "iriReferenceString": { "type": "string", "format": "iri-reference" },
    "nonNegativeInteger": { "type": "integer", "minimum": 0 },
    "nonNegativeIntegerDefault0": { "$ref": "#/$defs/nonNegativeInteger", "default": 0 },
    "schemaArray": { "type": "array", "minItems": 1, "items": { "$dynamicRef": "meta" } },
    "simpleTypes": { "enum": ["array", "boolean", "integer", "null", "number", "object", "string"] },
    "stringArray": { "type": "array", "items": { "type": "string" }, "uniqueItems": true, "default": [] }
  }
}"##

/-- All bundled standard metaschemas as `(retrievalUri, rawJson)` pairs. -/
def allRaw : List (String × String) :=
  [ ("https://json-schema.org/draft/2020-12/schema", draft202012Schema)
  , ("https://json-schema.org/draft/2020-12/meta/core", draft202012Core)
  , ("https://json-schema.org/draft/2020-12/meta/applicator", draft202012Applicator)
  , ("https://json-schema.org/draft/2020-12/meta/unevaluated", draft202012Unevaluated)
  , ("https://json-schema.org/draft/2020-12/meta/validation", draft202012Validation)
  , ("https://json-schema.org/draft/2020-12/meta/meta-data", draft202012MetaData)
  , ("https://json-schema.org/draft/2020-12/meta/format-annotation", draft202012FormatAnnotation)
  , ("https://json-schema.org/draft/2020-12/meta/format-assertion", draft202012FormatAssertion)
  , ("https://json-schema.org/draft/2020-12/meta/content", draft202012Content)
  , ("https://json-schema.org/v1", v1Schema)
  , ("https://json-schema.org/v1/2026", v1Schema)
  ]

/-! ### Kernel-Transparent Typed Official Meta-Schemas & Pre-Built Resources -/

def objOrBoolType : TypeConstraint :=
  .many ⟨.object, [.boolean]⟩ (by decide)

def draft202012IdRegex : RegexPattern := RegexPattern.ofValid draft202012IdPattern (by decide)
def draft202012AnchorRegex : RegexPattern := RegexPattern.ofValid draft202012AnchorPattern (by decide)
def v1NoFragmentRegex : RegexPattern := RegexPattern.ofValid v1NoFragmentPattern (by decide)
def v1ExtensionPrefixRegex : RegexPattern := RegexPattern.ofValid v1ExtensionPrefixPattern (by decide)
def v1PropertyNamesRegex : RegexPattern := RegexPattern.ofValid v1PropertyNamesPattern (by decide)
set_option maxRecDepth 8000 in
def v1AnchorRegex : RegexPattern := RegexPattern.ofValid v1AnchorPattern (by decide)

def d2020Ref (r : String) : Draft202012.Schema := .obj { ref := some ⟨r⟩ }
def d2020DynMeta : Draft202012.Schema := .obj { dynamicRef := some ⟨"#meta"⟩ }
def d2020Type (t : SimpleType) : Draft202012.Schema := .obj { «type» := some (.single t) }

/-- Strictly typed Draft 2020-12 Core vocabulary meta-schema (`meta/core`). -/
def draft202012CoreTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/core", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Core vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("$id", .obj {
        ref := some ⟨"#/$defs/uriReferenceString"⟩
        comment := some "Non-empty fragments not allowed."
        pattern := some draft202012IdRegex
      }),
      ("$schema", d2020Ref "#/$defs/uriString"),
      ("$ref", d2020Ref "#/$defs/uriReferenceString"),
      ("$anchor", d2020Ref "#/$defs/anchorString"),
      ("$dynamicRef", d2020Ref "#/$defs/uriReferenceString"),
      ("$dynamicAnchor", d2020Ref "#/$defs/anchorString"),
      ("$vocabulary", .obj {
        «type» := some (.single .object)
        propertyNames := some (d2020Ref "#/$defs/uriString")
        additionalProperties := some (d2020Type .boolean)
      }),
      ("$comment", d2020Type .string),
      ("$defs", .obj {
        «type» := some (.single .object)
        additionalProperties := some d2020DynMeta
      })
    ]
    defs := some [
      ("anchorString", .obj { «type» := some (.single .string), pattern := some draft202012AnchorRegex }),
      ("uriString", .obj { «type» := some (.single .string), format := some "uri" }),
      ("uriReferenceString", .obj { «type» := some (.single .string), format := some "uri-reference" })
    ]
  }

/-- Strictly typed Draft 2020-12 Applicator vocabulary meta-schema (`meta/applicator`). -/
def draft202012ApplicatorTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/applicator", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Applicator vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("prefixItems", d2020Ref "#/$defs/schemaArray"),
      ("items", d2020DynMeta),
      ("contains", d2020DynMeta),
      ("additionalProperties", d2020DynMeta),
      ("properties", .obj {
        «type» := some (.single .object)
        additionalProperties := some d2020DynMeta
        default := some (.obj [])
      }),
      ("patternProperties", .obj {
        «type» := some (.single .object)
        additionalProperties := some d2020DynMeta
        propertyNames := some (.obj { format := some "regex" })
        default := some (.obj [])
      }),
      ("dependentSchemas", .obj {
        «type» := some (.single .object)
        additionalProperties := some d2020DynMeta
        default := some (.obj [])
      }),
      ("propertyNames", d2020DynMeta),
      ("if", d2020DynMeta),
      ("then", d2020DynMeta),
      ("else", d2020DynMeta),
      ("allOf", d2020Ref "#/$defs/schemaArray"),
      ("anyOf", d2020Ref "#/$defs/schemaArray"),
      ("oneOf", d2020Ref "#/$defs/schemaArray"),
      ("not", d2020DynMeta)
    ]
    defs := some [
      ("schemaArray", .obj {
        «type» := some (.single .array)
        minItems := some 1
        items := some d2020DynMeta
      })
    ]
  }

/-- Strictly typed Draft 2020-12 Unevaluated vocabulary meta-schema (`meta/unevaluated`). -/
def draft202012UnevaluatedTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/unevaluated", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Unevaluated applicator vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("unevaluatedItems", d2020DynMeta),
      ("unevaluatedProperties", d2020DynMeta)
    ]
  }

/-- Strictly typed Draft 2020-12 Validation vocabulary meta-schema (`meta/validation`). -/
def draft202012ValidationTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/validation", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Validation vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("type", .obj {
        anyOf := some ⟨d2020Ref "#/$defs/simpleTypes", [
          .obj {
            «type» := some (.single .array)
            items := some (d2020Ref "#/$defs/simpleTypes")
            minItems := some 1
            uniqueItems := some true
          }
        ]⟩
      }),
      ("const", .bool true),
      ("enum", .obj { «type» := some (.single .array), items := some (.bool true) }),
      ("multipleOf", .obj { «type» := some (.single .number), exclusiveMinimum := some (Decimal.ofInt 0) }),
      ("maximum", d2020Type .number),
      ("exclusiveMaximum", d2020Type .number),
      ("minimum", d2020Type .number),
      ("exclusiveMinimum", d2020Type .number),
      ("maxLength", d2020Ref "#/$defs/nonNegativeInteger"),
      ("minLength", d2020Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("pattern", .obj { «type» := some (.single .string), format := some "regex" }),
      ("maxItems", d2020Ref "#/$defs/nonNegativeInteger"),
      ("minItems", d2020Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("uniqueItems", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("maxContains", d2020Ref "#/$defs/nonNegativeInteger"),
      ("minContains", .obj { ref := some ⟨"#/$defs/nonNegativeInteger"⟩, default := some (.num (Decimal.ofInt 1)) }),
      ("maxProperties", d2020Ref "#/$defs/nonNegativeInteger"),
      ("minProperties", d2020Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("required", d2020Ref "#/$defs/stringArray"),
      ("dependentRequired", .obj {
        «type» := some (.single .object)
        additionalProperties := some (d2020Ref "#/$defs/stringArray")
      })
    ]
    defs := some [
      ("nonNegativeInteger", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) }),
      ("nonNegativeIntegerDefault0", .obj {
        ref := some ⟨"#/$defs/nonNegativeInteger"⟩
        default := some (.num (Decimal.ofInt 0))
      }),
      ("simpleTypes", .obj {
        «enum» := some [.str "array", .str "boolean", .str "integer", .str "null", .str "number", .str "object", .str "string"]
      }),
      ("stringArray", .obj {
        «type» := some (.single .array)
        items := some (d2020Type .string)
        uniqueItems := some true
        default := some (.arr [])
      })
    ]
  }

/-- Strictly typed Draft 2020-12 Meta-Data vocabulary meta-schema (`meta/meta-data`). -/
def draft202012MetaDataTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/meta-data", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Meta-data vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("title", d2020Type .string),
      ("description", d2020Type .string),
      ("default", .bool true),
      ("deprecated", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("readOnly", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("writeOnly", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("examples", .obj { «type» := some (.single .array), items := some (.bool true) })
    ]
  }

/-- Strictly typed Draft 2020-12 Format-Annotation vocabulary meta-schema (`meta/format-annotation`). -/
def draft202012FormatAnnotationTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/format-annotation", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Format vocabulary meta-schema for annotation results"
    «type» := some objOrBoolType
    properties := some [
      ("format", d2020Type .string)
    ]
  }

/-- Strictly typed Draft 2020-12 Format-Assertion vocabulary meta-schema (`meta/format-assertion`). -/
def draft202012FormatAssertionTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/format-assertion", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Format vocabulary meta-schema for assertion results"
    «type» := some objOrBoolType
    properties := some [
      ("format", d2020Type .string)
    ]
  }

/-- Strictly typed Draft 2020-12 Content vocabulary meta-schema (`meta/content`). -/
def draft202012ContentTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/meta/content", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Content vocabulary meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("contentEncoding", d2020Type .string),
      ("contentMediaType", d2020Type .string),
      ("contentSchema", d2020DynMeta)
    ]
  }

/-- Strictly typed official Draft 2020-12 root meta-schema (`https://json-schema.org/draft/2020-12/schema`). -/
def draft202012SchemaTyped : Draft202012.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/draft/2020-12/schema"⟩
    id := some ⟨"https://json-schema.org/draft/2020-12/schema", by decide⟩
    vocabulary := some [
      (⟨"https://json-schema.org/draft/2020-12/vocab/core"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/applicator"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/unevaluated"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/validation"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/meta-data"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/format-annotation"⟩, true),
      (⟨"https://json-schema.org/draft/2020-12/vocab/content"⟩, true)
    ]
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "Core and Validation specifications meta-schema"
    allOf := some ⟨d2020Ref "meta/core", [
      d2020Ref "meta/applicator",
      d2020Ref "meta/unevaluated",
      d2020Ref "meta/validation",
      d2020Ref "meta/meta-data",
      d2020Ref "meta/format-annotation",
      d2020Ref "meta/content"
    ]⟩
    «type» := some objOrBoolType
    comment := some "This meta-schema also defines keywords that have appeared in previous drafts in order to prevent incompatible extensions as they remain in common use."
    properties := some [
      ("definitions", .obj {
        comment := some "\"definitions\" has been replaced by \"$defs\"."
        «type» := some (.single .object)
        additionalProperties := some d2020DynMeta
        deprecated := some true
        default := some (.obj [])
      }),
      ("dependencies", .obj {
        comment := some "\"dependencies\" has been split and replaced by \"dependentSchemas\" and \"dependentRequired\" in order to serve their differing semantics."
        «type» := some (.single .object)
        additionalProperties := some (.obj {
          anyOf := some ⟨d2020DynMeta, [d2020Ref "meta/validation#/$defs/stringArray"]⟩
        })
        deprecated := some true
        default := some (.obj [])
      }),
      ("$recursiveAnchor", .obj {
        comment := some "\"$recursiveAnchor\" has been replaced by \"$dynamicAnchor\"."
        ref := some ⟨"meta/core#/$defs/anchorString"⟩
        deprecated := some true
      }),
      ("$recursiveRef", .obj {
        comment := some "\"$recursiveRef\" has been replaced by \"$dynamicRef\"."
        ref := some ⟨"meta/core#/$defs/uriReferenceString"⟩
        deprecated := some true
      })
    ]
  }

def v1Ref (r : String) : V1.Schema := .obj { ref := some ⟨r⟩ }
def v1DynMeta : V1.Schema := .obj { dynamicRef := some (.anchor ⟨"meta", by decide⟩) }
def v1Type (t : SimpleType) : V1.Schema := .obj { «type» := some (.single t) }

/-- The `#/$defs/extension` dynamic-anchor target inside the official v1 meta-schema. -/
def v1ExtensionTyped : V1.Schema :=
  .obj { dynamicAnchor := some ⟨"extension", by decide⟩ }

/-- Strictly typed official JSON Schema v1 meta-schema (`https://json-schema.org/v1/2026`). -/
def v1SchemaTyped : V1.Schema :=
  .obj {
    schemaUri := some ⟨"https://json-schema.org/v1", by decide⟩
    id := some ⟨"https://json-schema.org/v1/2026", by decide⟩
    dynamicAnchor := some ⟨"meta", by decide⟩
    title := some "JSON Schema Core and Validation specification meta-schema"
    «type» := some objOrBoolType
    properties := some [
      ("$id", .obj { ref := some ⟨"#/$defs/iriReferenceString"⟩, pattern := some v1NoFragmentRegex }),
      ("$schema", .obj { ref := some ⟨"#/$defs/iriString"⟩, pattern := some v1NoFragmentRegex }),
      ("$ref", v1Ref "#/$defs/iriReferenceString"),
      ("$anchor", v1Ref "#/$defs/anchorString"),
      ("$dynamicRef", v1Ref "#/$defs/anchorString"),
      ("$dynamicAnchor", v1Ref "#/$defs/anchorString"),
      ("$comment", v1Type .string),
      ("$defs", .obj { «type» := some (.single .object), additionalProperties := some v1DynMeta }),
      ("title", v1Type .string),
      ("description", v1Type .string),
      ("default", .bool true),
      ("deprecated", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("readOnly", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("writeOnly", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("examples", .obj { «type» := some (.single .array), items := some (.bool true) }),
      ("prefixItems", v1Ref "#/$defs/schemaArray"),
      ("items", v1DynMeta),
      ("maxContains", v1Ref "#/$defs/nonNegativeInteger"),
      ("minContains", .obj { ref := some ⟨"#/$defs/nonNegativeInteger"⟩, default := some (.num (Decimal.ofInt 1)) }),
      ("contains", v1DynMeta),
      ("additionalProperties", v1DynMeta),
      ("properties", .obj {
        «type» := some (.single .object)
        additionalProperties := some v1DynMeta
        default := some (.obj [])
      }),
      ("patternProperties", .obj {
        «type» := some (.single .object)
        additionalProperties := some v1DynMeta
        propertyNames := some (.obj { format := some "regex" })
        default := some (.obj [])
      }),
      ("dependentSchemas", .obj {
        «type» := some (.single .object)
        additionalProperties := some v1DynMeta
        default := some (.obj [])
      }),
      ("propertyNames", v1DynMeta),
      ("if", v1DynMeta),
      ("then", v1DynMeta),
      ("else", v1DynMeta),
      ("allOf", v1Ref "#/$defs/schemaArray"),
      ("anyOf", v1Ref "#/$defs/schemaArray"),
      ("oneOf", v1Ref "#/$defs/schemaArray"),
      ("not", v1DynMeta),
      ("unevaluatedItems", v1DynMeta),
      ("unevaluatedProperties", v1DynMeta),
      ("type", .obj {
        anyOf := some ⟨v1Ref "#/$defs/simpleTypes", [
          .obj {
            «type» := some (.single .array)
            items := some (v1Ref "#/$defs/simpleTypes")
            minItems := some 1
            uniqueItems := some true
          }
        ]⟩
      }),
      ("const", .bool true),
      ("enum", .obj { «type» := some (.single .array), items := some (.bool true) }),
      ("multipleOf", .obj { «type» := some (.single .number), exclusiveMinimum := some (Decimal.ofInt 0) }),
      ("maximum", v1Type .number),
      ("exclusiveMaximum", v1Type .number),
      ("minimum", v1Type .number),
      ("exclusiveMinimum", v1Type .number),
      ("maxLength", v1Ref "#/$defs/nonNegativeInteger"),
      ("minLength", v1Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("pattern", .obj { «type» := some (.single .string), format := some "regex" }),
      ("maxItems", v1Ref "#/$defs/nonNegativeInteger"),
      ("minItems", v1Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("uniqueItems", .obj { «type» := some (.single .boolean), default := some (.bool false) }),
      ("maxProperties", v1Ref "#/$defs/nonNegativeInteger"),
      ("minProperties", v1Ref "#/$defs/nonNegativeIntegerDefault0"),
      ("required", v1Ref "#/$defs/stringArray"),
      ("dependentRequired", .obj {
        «type» := some (.single .object)
        additionalProperties := some (v1Ref "#/$defs/stringArray")
      }),
      ("format", v1Type .string),
      ("contentEncoding", v1Type .string),
      ("contentMediaType", v1Type .string),
      ("contentSchema", v1DynMeta)
    ]
    patternProperties := some [(v1ExtensionPrefixRegex, .bool true)]
    propertyNames := some (.obj { pattern := some v1PropertyNamesRegex })
    dynamicRef := some (.anchor ⟨"extension", by decide⟩)
    unevaluatedProperties := some (.bool false)
    defs := some [
      ("extension", v1ExtensionTyped),
      ("anchorString", .obj { «type» := some (.single .string), pattern := some v1AnchorRegex }),
      ("iriString", .obj { «type» := some (.single .string), format := some "iri" }),
      ("iriReferenceString", .obj { «type» := some (.single .string), format := some "iri-reference" }),
      ("nonNegativeInteger", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) }),
      ("nonNegativeIntegerDefault0", .obj {
        ref := some ⟨"#/$defs/nonNegativeInteger"⟩
        default := some (.num (Decimal.ofInt 0))
      }),
      ("schemaArray", .obj {
        «type» := some (.single .array)
        minItems := some 1
        items := some v1DynMeta
      }),
      ("simpleTypes", .obj {
        «enum» := some [.str "array", .str "boolean", .str "integer", .str "null", .str "number", .str "object", .str "string"]
      }),
      ("stringArray", .obj {
        «type» := some (.single .array)
        items := some (v1Type .string)
        uniqueItems := some true
        default := some (.arr [])
      })
    ]
  }

/-- Build a Draft 2020-12 meta-schema `Resource` with its root `"meta"` `$dynamicAnchor`. -/
def mkDraft202012MetaResource (baseUri : String) (s : Draft202012.Schema) : Resource :=
  let v := s.toValue
  let c := s.toCore
  { baseUri := baseUri
    spec := Specification.draft202012
    contents := v
    schema := c
    typedSchema := some (.draft202012 s)
    anchors := {}
    dynamicAnchors := ({} : Std.HashMap String AnchorTarget).insert "meta" ⟨JsonPointer.empty, v, c⟩ }

/-- Build the official JSON Schema v1 meta-schema `Resource` with `"meta"` and `"extension"` `$dynamicAnchor`s. -/
def v1MetaResource : Resource :=
  let v := v1SchemaTyped.toValue
  let c := v1SchemaTyped.toCore
  let ev := v1ExtensionTyped.toValue
  let ec := v1ExtensionTyped.toCore
  { baseUri := "https://json-schema.org/v1/2026"
    spec := Specification.v1
    contents := v
    schema := c
    typedSchema := some (.v1 v1SchemaTyped)
    anchors := {}
    dynamicAnchors :=
      (({} : Std.HashMap String AnchorTarget).insert "meta" ⟨JsonPointer.empty, v, c⟩).insert
        "extension" ⟨JsonPointer.mk ["$defs", "extension"], ev, ec⟩ }

def draft202012SchemaResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/schema" draft202012SchemaTyped
def draft202012CoreResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/core" draft202012CoreTyped
def draft202012ApplicatorResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/applicator" draft202012ApplicatorTyped
def draft202012UnevaluatedResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/unevaluated" draft202012UnevaluatedTyped
def draft202012ValidationResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/validation" draft202012ValidationTyped
def draft202012MetaDataResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/meta-data" draft202012MetaDataTyped
def draft202012FormatAnnotationResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/format-annotation" draft202012FormatAnnotationTyped
def draft202012FormatAssertionResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/format-assertion" draft202012FormatAssertionTyped
def draft202012ContentResource : Resource :=
  mkDraft202012MetaResource "https://json-schema.org/draft/2020-12/meta/content" draft202012ContentTyped

/-- All 11 pre-built standard meta-schema `(retrievalUri, Resource)` entries for `Registry.standardMetaschemas`. -/
def standardResources : List (String × Resource) :=
  [ ("https://json-schema.org/draft/2020-12/schema", draft202012SchemaResource)
  , ("https://json-schema.org/draft/2020-12/meta/core", draft202012CoreResource)
  , ("https://json-schema.org/draft/2020-12/meta/applicator", draft202012ApplicatorResource)
  , ("https://json-schema.org/draft/2020-12/meta/unevaluated", draft202012UnevaluatedResource)
  , ("https://json-schema.org/draft/2020-12/meta/validation", draft202012ValidationResource)
  , ("https://json-schema.org/draft/2020-12/meta/meta-data", draft202012MetaDataResource)
  , ("https://json-schema.org/draft/2020-12/meta/format-annotation", draft202012FormatAnnotationResource)
  , ("https://json-schema.org/draft/2020-12/meta/format-assertion", draft202012FormatAssertionResource)
  , ("https://json-schema.org/draft/2020-12/meta/content", draft202012ContentResource)
  , ("https://json-schema.org/v1", v1MetaResource)
  , ("https://json-schema.org/v1/2026", v1MetaResource)
  ]

end Metaschemas

end Jsonschema.Referencing
