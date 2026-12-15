module

public meta import Lean.Elab.Term
public import Jsonschema.Schema.Draft202012
public import Jsonschema.Schema.V1
public meta import Jsonschema.Schema.Draft202012
public meta import Jsonschema.Schema.V1

public meta section

namespace Jsonschema.Macro

open Lean Elab Term

/-!
# Compile-Time JSON Schema Literal Elaborators (`draft202012%` & `v1%`)

Provides compile-time-validated JSON Schema literal syntax:

```lean
def userSchema : Draft202012.Schema := draft202012% r#"{
  "type": "object",
  "properties": {
    "name": { "type": "string", "minLength": 1 },
    "email": { "type": "string", "pattern": "^[^@]+@[^@]+$" }
  },
  "required": ["name", "email"]
}"#

def v1EventSchema : V1.Schema := v1% r#"{
  "$id": "https://example.com/schemas/event",
  "type": "object",
  "required": ["id"]
}"#
```

At Lean compile time, the string literal is parsed and **strictly validated** against the
target dialect (`Draft202012.Schema.parse` or `V1.Schema.parse`):
- Invalid JSON, unknown type names, `multipleOf ≤ 0`, invalid ECMA-262 regexes, duplicate
  `required` keys, empty `allOf`/`anyOf`/`oneOf`/`prefixItems`, fragments in v1 `$id`/`$schema`,
  or invalid anchors fail **at compile time** with the exact JSON Pointer diagnostic (`SchemaError`).
- Valid schemas elaborate directly into transparent, minimal `Draft202012.Schema` / `V1.Schema`
  AST terms whose refined invariants (`PosDecimal`, `TypeConstraint`, `UniqueStrings`,
  `RegexPattern`, `Draft202012Id`, `V1Id`, `UnknownFields`, etc.) are discharged purely in the
  Lean kernel (`by decide`) with **zero `sorry`s and zero extra axioms**.
-/

private def quoteBoolTerm (b : Bool) : Term :=
  if b then mkIdent ``true else mkIdent ``false

private def quoteNatTerm (n : Nat) : Term :=
  Syntax.mkNumLit (toString n)

private def quoteIntTerm (i : Int) : TermElabM Term :=
  match i with
  | Int.ofNat n => `(Int.ofNat $(quoteNatTerm n))
  | Int.negSucc n => `(Int.negSucc $(quoteNatTerm n))

private def quoteStrTerm (s : String) : Term :=
  Syntax.mkStrLit s

private def quoteDecimalTerm (d : Decimal) : TermElabM Term := do
  let m ← quoteIntTerm d.mantissa
  let s := quoteNatTerm d.scale
  `(Jsonschema.Decimal.mk $m $s)

private def quoteListTerm (xs : List Term) : TermElabM Term := do
  `([$xs.toArray,*])

private partial def quoteValueTerm : Value → TermElabM Term
  | .null => `(Jsonschema.Value.null)
  | .bool b => `(Jsonschema.Value.bool $(quoteBoolTerm b))
  | .num d => do `(Jsonschema.Value.num $(← quoteDecimalTerm d))
  | .str s => `(Jsonschema.Value.str $(quoteStrTerm s))
  | .arr xs => do
    let ts ← xs.mapM quoteValueTerm
    `(Jsonschema.Value.arr $(← quoteListTerm ts))
  | .obj fs => do
    let ps ← fs.mapM fun (k, v) => do
      let vt ← quoteValueTerm v
      `(($(quoteStrTerm k), $vt))
    `(Jsonschema.Value.obj $(← quoteListTerm ps))

private def quoteSimpleTypeTerm : SimpleType → Term
  | .null => mkIdent ``SimpleType.null
  | .boolean => mkIdent ``SimpleType.boolean
  | .object => mkIdent ``SimpleType.object
  | .array => mkIdent ``SimpleType.array
  | .number => mkIdent ``SimpleType.number
  | .string => mkIdent ``SimpleType.string
  | .integer => mkIdent ``SimpleType.integer

private def quoteNelTerm {α : Type} (q : α → TermElabM Term) (nel : NonEmptyList α) : TermElabM Term := do
  let hd ← q nel.head
  let tl ← nel.tail.mapM q
  `(Jsonschema.NonEmptyList.mk $hd $(← quoteListTerm tl))

private def quotePosDecimalTerm (p : PosDecimal) : TermElabM Term := do
  `(Jsonschema.PosDecimal.mk $(← quoteDecimalTerm p.val) (by decide))

private def quoteTypeConstraintTerm : TypeConstraint → TermElabM Term
  | .single t => `(Jsonschema.TypeConstraint.single $(quoteSimpleTypeTerm t))
  | .many nel _ => do
    let nelT ← quoteNelTerm (fun t => pure (quoteSimpleTypeTerm t)) nel
    `(Jsonschema.TypeConstraint.many $nelT (by decide))

private def quoteUniqueStringsTerm (u : UniqueStrings) : TermElabM Term := do
  let itemsT ← quoteListTerm (u.items.map quoteStrTerm)
  `(Jsonschema.UniqueStrings.mk $itemsT (by decide))

private def quoteRegexPatternTerm (p : RegexPattern) : TermElabM Term :=
  `(Jsonschema.RegexPattern.ofValid $(quoteStrTerm p.source) (by decide))

private def quoteUriRefTerm (u : UriRef) : TermElabM Term :=
  `(Jsonschema.UriRef.mk $(quoteStrTerm u.raw))

private def quoteDraft202012IdTerm (x : Draft202012Id) : TermElabM Term :=
  `(Jsonschema.Draft202012Id.mk $(quoteStrTerm x.raw) (by decide))

private def quoteDraft202012AnchorTerm (x : Draft202012Anchor) : TermElabM Term :=
  `(Jsonschema.Draft202012Anchor.mk $(quoteStrTerm x.name) (by decide))

private def quoteV1IdTerm (x : V1Id) : TermElabM Term :=
  `(Jsonschema.V1Id.mk $(quoteStrTerm x.raw) (by decide))

private def quoteV1SchemaUriTerm (x : V1SchemaUri) : TermElabM Term :=
  `(Jsonschema.V1SchemaUri.mk $(quoteStrTerm x.raw) (by decide))

private def quoteV1AnchorTerm (x : V1Anchor) : TermElabM Term :=
  `(Jsonschema.V1Anchor.mk $(quoteStrTerm x.name) (by decide))

private def quoteV1DynamicRefTerm : V1DynamicRef → TermElabM Term
  | .anchor a => do `(Jsonschema.V1DynamicRef.anchor $(← quoteV1AnchorTerm a))
  | .fragmentAnchor a => do `(Jsonschema.V1DynamicRef.fragmentAnchor $(← quoteV1AnchorTerm a))

private def quoteUnknownFieldsTerm {known : List String} (u : UnknownFields known) : TermElabM Term := do
  let ps ← u.entries.mapM fun (k, v) => do
    let vt ← quoteValueTerm v
    `(($(quoteStrTerm k), $vt))
  `(Jsonschema.UnknownFields.mk $(← quoteListTerm ps) (by decide))

private abbrev FieldStx := TSyntax ``Lean.Parser.Term.structInstField

private def mkFieldStx (name : Name) (val : Term) : TermElabM FieldStx := do
  let id := mkIdent name
  `(Lean.Parser.Term.structInstField| $id:ident := $val)

private def pushOptField {α : Type} (acc : Array FieldStx) (name : Name)
    (x : Option α) (q : α → TermElabM Term) : TermElabM (Array FieldStx) := do
  match x with
  | none => pure acc
  | some a =>
    let vt ← `(some $(← q a))
    pure (acc.push (← mkFieldStx name vt))

private def quoteAssocTerm {α β : Type} (qa : α → TermElabM Term) (qb : β → TermElabM Term)
    (ps : List (α × β)) : TermElabM Term := do
  let items ← ps.mapM fun (a, b) => do
    `(($(← qa a), $(← qb b)))
  quoteListTerm items

private partial def quoteDraft202012Term : Draft202012.Schema → TermElabM Term
  | .bool b => `(Jsonschema.Draft202012.Schema.bool $(quoteBoolTerm b))
  | .obj o => do
    let mut fs : Array FieldStx := #[]
    fs ← pushOptField fs `id o.id quoteDraft202012IdTerm
    fs ← pushOptField fs `schemaUri o.schemaUri quoteUriRefTerm
    fs ← pushOptField fs `anchor o.anchor quoteDraft202012AnchorTerm
    fs ← pushOptField fs `dynamicAnchor o.dynamicAnchor quoteDraft202012AnchorTerm
    fs ← pushOptField fs `ref o.ref quoteUriRefTerm
    fs ← pushOptField fs `dynamicRef o.dynamicRef quoteUriRefTerm
    fs ← pushOptField fs `defs o.defs (quoteAssocTerm (pure ∘ quoteStrTerm) quoteDraft202012Term)
    fs ← pushOptField fs `vocabulary o.vocabulary (quoteAssocTerm quoteUriRefTerm (pure ∘ quoteBoolTerm))
    fs ← pushOptField fs `comment o.comment (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `allOf o.allOf (quoteNelTerm quoteDraft202012Term)
    fs ← pushOptField fs `anyOf o.anyOf (quoteNelTerm quoteDraft202012Term)
    fs ← pushOptField fs `oneOf o.oneOf (quoteNelTerm quoteDraft202012Term)
    fs ← pushOptField fs `not o.«not» quoteDraft202012Term
    fs ← pushOptField fs `if o.«if» quoteDraft202012Term
    fs ← pushOptField fs `then o.«then» quoteDraft202012Term
    fs ← pushOptField fs `else o.«else» quoteDraft202012Term
    fs ← pushOptField fs `dependentSchemas o.dependentSchemas (quoteAssocTerm (pure ∘ quoteStrTerm) quoteDraft202012Term)
    fs ← pushOptField fs `prefixItems o.prefixItems (quoteNelTerm quoteDraft202012Term)
    fs ← pushOptField fs `items o.items quoteDraft202012Term
    fs ← pushOptField fs `contains o.contains quoteDraft202012Term
    fs ← pushOptField fs `maxContains o.maxContains (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minContains o.minContains (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `properties o.properties (quoteAssocTerm (pure ∘ quoteStrTerm) quoteDraft202012Term)
    fs ← pushOptField fs `patternProperties o.patternProperties (quoteAssocTerm quoteRegexPatternTerm quoteDraft202012Term)
    fs ← pushOptField fs `additionalProperties o.additionalProperties quoteDraft202012Term
    fs ← pushOptField fs `propertyNames o.propertyNames quoteDraft202012Term
    fs ← pushOptField fs `unevaluatedItems o.unevaluatedItems quoteDraft202012Term
    fs ← pushOptField fs `unevaluatedProperties o.unevaluatedProperties quoteDraft202012Term
    fs ← pushOptField fs `type o.«type» quoteTypeConstraintTerm
    fs ← pushOptField fs `enum o.«enum» (fun vs => do quoteListTerm (← vs.mapM quoteValueTerm))
    fs ← pushOptField fs `const o.«const» quoteValueTerm
    fs ← pushOptField fs `multipleOf o.multipleOf quotePosDecimalTerm
    fs ← pushOptField fs `maximum o.maximum quoteDecimalTerm
    fs ← pushOptField fs `exclusiveMaximum o.exclusiveMaximum quoteDecimalTerm
    fs ← pushOptField fs `minimum o.minimum quoteDecimalTerm
    fs ← pushOptField fs `exclusiveMinimum o.exclusiveMinimum quoteDecimalTerm
    fs ← pushOptField fs `maxLength o.maxLength (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minLength o.minLength (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `pattern o.pattern quoteRegexPatternTerm
    fs ← pushOptField fs `maxItems o.maxItems (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minItems o.minItems (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `uniqueItems o.uniqueItems (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `maxProperties o.maxProperties (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minProperties o.minProperties (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `required o.required quoteUniqueStringsTerm
    fs ← pushOptField fs `dependentRequired o.dependentRequired (quoteAssocTerm (pure ∘ quoteStrTerm) quoteUniqueStringsTerm)
    fs ← pushOptField fs `format o.format (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentEncoding o.contentEncoding (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentMediaType o.contentMediaType (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentSchema o.contentSchema quoteDraft202012Term
    fs ← pushOptField fs `title o.title (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `description o.description (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `default o.default quoteValueTerm
    fs ← pushOptField fs `deprecated o.deprecated (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `readOnly o.readOnly (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `writeOnly o.writeOnly (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `examples o.examples (fun vs => do quoteListTerm (← vs.mapM quoteValueTerm))
    if !o.unknown.entries.isEmpty then
      fs := fs.push (← mkFieldStx `unknown (← quoteUnknownFieldsTerm o.unknown))
    if fs.isEmpty then
      `(Jsonschema.Draft202012.Schema.obj {})
    else
      `(Jsonschema.Draft202012.Schema.obj { $[$fs:structInstField],* })

private partial def quoteV1Term : V1.Schema → TermElabM Term
  | .bool b => `(Jsonschema.V1.Schema.bool $(quoteBoolTerm b))
  | .obj o => do
    let mut fs : Array FieldStx := #[]
    fs ← pushOptField fs `id o.id quoteV1IdTerm
    fs ← pushOptField fs `schemaUri o.schemaUri quoteV1SchemaUriTerm
    fs ← pushOptField fs `anchor o.anchor quoteV1AnchorTerm
    fs ← pushOptField fs `dynamicAnchor o.dynamicAnchor quoteV1AnchorTerm
    fs ← pushOptField fs `ref o.ref quoteUriRefTerm
    fs ← pushOptField fs `dynamicRef o.dynamicRef quoteV1DynamicRefTerm
    fs ← pushOptField fs `defs o.defs (quoteAssocTerm (pure ∘ quoteStrTerm) quoteV1Term)
    fs ← pushOptField fs `comment o.comment (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `allOf o.allOf (quoteNelTerm quoteV1Term)
    fs ← pushOptField fs `anyOf o.anyOf (quoteNelTerm quoteV1Term)
    fs ← pushOptField fs `oneOf o.oneOf (quoteNelTerm quoteV1Term)
    fs ← pushOptField fs `not o.«not» quoteV1Term
    fs ← pushOptField fs `if o.«if» quoteV1Term
    fs ← pushOptField fs `then o.«then» quoteV1Term
    fs ← pushOptField fs `else o.«else» quoteV1Term
    fs ← pushOptField fs `dependentSchemas o.dependentSchemas (quoteAssocTerm (pure ∘ quoteStrTerm) quoteV1Term)
    fs ← pushOptField fs `prefixItems o.prefixItems (quoteNelTerm quoteV1Term)
    fs ← pushOptField fs `items o.items quoteV1Term
    fs ← pushOptField fs `contains o.contains quoteV1Term
    fs ← pushOptField fs `maxContains o.maxContains (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minContains o.minContains (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `properties o.properties (quoteAssocTerm (pure ∘ quoteStrTerm) quoteV1Term)
    fs ← pushOptField fs `patternProperties o.patternProperties (quoteAssocTerm quoteRegexPatternTerm quoteV1Term)
    fs ← pushOptField fs `additionalProperties o.additionalProperties quoteV1Term
    fs ← pushOptField fs `propertyNames o.propertyNames quoteV1Term
    fs ← pushOptField fs `unevaluatedItems o.unevaluatedItems quoteV1Term
    fs ← pushOptField fs `unevaluatedProperties o.unevaluatedProperties quoteV1Term
    fs ← pushOptField fs `type o.«type» quoteTypeConstraintTerm
    fs ← pushOptField fs `enum o.«enum» (fun vs => do quoteListTerm (← vs.mapM quoteValueTerm))
    fs ← pushOptField fs `const o.«const» quoteValueTerm
    fs ← pushOptField fs `multipleOf o.multipleOf quotePosDecimalTerm
    fs ← pushOptField fs `maximum o.maximum quoteDecimalTerm
    fs ← pushOptField fs `exclusiveMaximum o.exclusiveMaximum quoteDecimalTerm
    fs ← pushOptField fs `minimum o.minimum quoteDecimalTerm
    fs ← pushOptField fs `exclusiveMinimum o.exclusiveMinimum quoteDecimalTerm
    fs ← pushOptField fs `maxLength o.maxLength (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minLength o.minLength (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `pattern o.pattern quoteRegexPatternTerm
    fs ← pushOptField fs `maxItems o.maxItems (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minItems o.minItems (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `uniqueItems o.uniqueItems (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `maxProperties o.maxProperties (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `minProperties o.minProperties (pure ∘ quoteNatTerm)
    fs ← pushOptField fs `required o.required quoteUniqueStringsTerm
    fs ← pushOptField fs `dependentRequired o.dependentRequired (quoteAssocTerm (pure ∘ quoteStrTerm) quoteUniqueStringsTerm)
    fs ← pushOptField fs `format o.format (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentEncoding o.contentEncoding (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentMediaType o.contentMediaType (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `contentSchema o.contentSchema quoteV1Term
    fs ← pushOptField fs `title o.title (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `description o.description (pure ∘ quoteStrTerm)
    fs ← pushOptField fs `default o.default quoteValueTerm
    fs ← pushOptField fs `deprecated o.deprecated (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `readOnly o.readOnly (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `writeOnly o.writeOnly (pure ∘ quoteBoolTerm)
    fs ← pushOptField fs `examples o.examples (fun vs => do quoteListTerm (← vs.mapM quoteValueTerm))
    if !o.unknown.entries.isEmpty then
      fs := fs.push (← mkFieldStx `unknown (← quoteUnknownFieldsTerm o.unknown))
    if fs.isEmpty then
      `(Jsonschema.V1.Schema.obj {})
    else
      `(Jsonschema.V1.Schema.obj { $[$fs:structInstField],* })

end Jsonschema.Macro

/-- Compile-time-validated Draft 2020-12 JSON Schema literal (`Draft202012.Schema`). -/
syntax (name := draft202012SchemaLit) "draft202012% " str : term

/-- Compile-time-validated JSON Schema v1 literal (`V1.Schema`). -/
syntax (name := v1SchemaLit) "v1% " str : term

elab_rules : term
  | `(draft202012% $s:str) => do
    match Jsonschema.Draft202012.Schema.parse s.getString with
    | .error err =>
      Lean.throwErrorAt s m!"invalid Draft 2020-12 JSON Schema: {err}"
    | .ok sch =>
      let stx ← Jsonschema.Macro.quoteDraft202012Term sch
      Lean.Elab.Term.elabTerm stx (some (Lean.mkConst ``Jsonschema.Draft202012.Schema))
  | `(v1% $s:str) => do
    match Jsonschema.V1.Schema.parse s.getString with
    | .error err =>
      Lean.throwErrorAt s m!"invalid JSON Schema v1: {err}"
    | .ok sch =>
      let stx ← Jsonschema.Macro.quoteV1Term sch
      Lean.Elab.Term.elabTerm stx (some (Lean.mkConst ``Jsonschema.V1.Schema))
