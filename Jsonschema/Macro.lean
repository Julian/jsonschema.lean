module

public meta import Lean.Elab.Term
public import Jsonschema.Schema
public import Jsonschema.Schema.Draft202012
public import Jsonschema.Schema.V1
public meta import Jsonschema.Schema
public meta import Jsonschema.Schema.Draft202012
public meta import Jsonschema.Schema.V1

public meta section

/-!
# Lean-Native JSON Schema DSL (`schema%`, `draft202012%`, `v1%`)

Provides a unified, compile-time-validated JSON Schema syntax combining ergonomic typed
record/refinement notation with full 1:1 coverage of every Draft 2020-12 and JSON Schema v1
keyword:

```lean
def emailSchema : Draft202012.Schema := schema%
  string { minLength 1, pattern "^[^@]+@[^@]+$" }

def personSchema : Draft202012.Schema := schema%
  object {
    name   : string { minLength 1 }
    age    : integer { ≥ 0 }
    email? : $(emailSchema)
    closed
  }

def v1EventSchema : V1.Schema := schema%
  (object | null) {
    id "https://example.com/v1/event"
    anchor "eventRoot"
    if object then { required ["id"] } else true
  }
```

Key properties:
- **Zero global keyword pollution**: all schema keyword names use non-reserved parsers, so
  identifiers like `object`, `string`, `items`, `default`, `format`, `closed`, `ref`, `id`, etc.
  remain ordinary Lean identifiers everywhere outside `schema%`.
- **Expected-type dialect dispatch**: `schema%` targets `Draft202012.Schema`, `V1.Schema`, or core
  `Jsonschema.Schema` from the Lean expected type; `draft202012%` and `v1%` pin the dialect in
  untyped contexts.
- **Strict compile-time validation with exact token spans**: invalid `multipleOf ≤ 0`, malformed
  ECMA-262 regexes, empty `allOf`/`anyOf`/`oneOf`/`prefixItems`, duplicate `type`/`required`/
  property/keyword entries, `$vocabulary` in v1, `#` in v1 `$id`/`$schema`, invalid anchors, and
  known keywords passed to `ext` fail at compile time on the exact offending token.
- **Composable splicing**: `$(expr)` (or `$ident`) splices arbitrary Lean `Schema`, `Value`,
  `Decimal`, `PosDecimal`, or `Nat` expressions.
- **Transparent kernel ASTs**: elaborates directly to minimal `Draft202012.Schema`, `V1.Schema`, or
  `Jsonschema.Schema` terms whose refined invariants are discharged in the kernel (`by decide`)
  with zero `sorry`s and zero extra axioms.
-/

declare_syntax_cat jschema_numLit
declare_syntax_cat jschema_num
declare_syntax_cat jschema_nat
declare_syntax_cat jschema_valEntry
declare_syntax_cat jschema_val
declare_syntax_cat jschema_defEntry
declare_syntax_cat jschema_propEntry
declare_syntax_cat jschema_patPropEntry
declare_syntax_cat jschema_depReqEntry
declare_syntax_cat jschema_vocabEntry
declare_syntax_cat jschema_field
declare_syntax_cat jschema

namespace Jsonschema.Macro

open Lean Parser Elab Term

/-! ### 1. Non-Reserved Parser Helpers (Zero Global Reserved Keywords) -/

/-- Match a non-reserved keyword `s` only when not immediately followed by `:` (so property
declarations like `items : ...`, `type : ...`, `id : ...`, `default : ...` always parse cleanly). -/
def jkw (s : String) : Parser :=
  atomic (nonReservedSymbolNoAntiquot s true >> notFollowedBy (symbol ":") ":")

/-- Match a non-reserved keyword `s` unconditionally in its category. -/
def jkwExact (s : String) : Parser :=
  nonReservedSymbolNoAntiquot s true

/-- Match a non-reserved `true` or `false` boolean literal not followed by `:`. -/
def jboolOpt : Parser :=
  atomic ((jkwExact "true" <|> jkwExact "false") >> notFollowedBy (symbol ":") ":")

/-- Match a comma- or newline-separated `{ ... }` block of entries from `cat`. -/
def jbraceEntries (cat : Name) : Parser :=
  symbol "{" >> many (group (categoryParser cat 0 >> optional (symbol ","))) >> symbol "}"

/-- Match a bracketed `[ ... ]` comma-separated list (allowing trailing comma). -/
def jbracketList (p : Parser) : Parser :=
  symbol "[" >> sepBy p "," (allowTrailingSep := true) >> symbol "]"

/-! ### 2. Numbers (`jschema_numLit`, `jschema_num`, `jschema_nat`) -/

syntax (name := jnumNat) num : jschema_numLit
syntax (name := jnumSci) scientific : jschema_numLit
syntax (name := jnumNegNat) "-" num : jschema_numLit
syntax (name := jnumNegSci) "-" scientific : jschema_numLit

syntax (name := jnumFromLit) jschema_numLit : jschema_num
syntax (name := jnatLit) num : jschema_nat

/-! ### 3. JSON Values (`jschema_val`) -/

syntax (name := jvalEntryIdent) atomic(rawIdent ":") jschema_val : jschema_valEntry
syntax (name := jvalEntryStr) atomic(str ":") jschema_val : jschema_valEntry

syntax (name := jvalNum) jschema_numLit : jschema_val
syntax (name := jvalStr) str : jschema_val
syntax (name := jvalArr) "[" jschema_val,* "]" : jschema_val
syntax (name := jvalObj) "{" (jschema_valEntry ","?)* "}" : jschema_val

@[jschema_val_parser] def jvalNull : Parser := leading_parser jkwExact "null"
@[jschema_val_parser] def jvalTrue : Parser := leading_parser jkwExact "true"
@[jschema_val_parser] def jvalFalse : Parser := leading_parser jkwExact "false"

/-! ### 4. Map Entry Sub-Grammars (`defs`, `properties`, `patternProperties`, `dependentRequired`, `vocabulary`) -/

syntax (name := jdefEntryIdent) atomic(rawIdent ":=") jschema : jschema_defEntry
syntax (name := jdefEntryStr) atomic(str ":=") jschema : jschema_defEntry

syntax (name := jpropEntryIdent) atomic(rawIdent ":") jschema : jschema_propEntry
syntax (name := jpropEntryStr) atomic(str ":") jschema : jschema_propEntry

syntax (name := jpatPropEntry) str ":" jschema : jschema_patPropEntry

syntax (name := jdepReqEntryIdent) atomic(rawIdent ":") "[" str,* "]" : jschema_depReqEntry
syntax (name := jdepReqEntryStr) atomic(str ":") "[" str,* "]" : jschema_depReqEntry

@[jschema_vocabEntry_parser] def jvocabEntry : Parser := leading_parser
  strLit >> (symbol ":=" <|> symbol ":") >> (jkwExact "true" <|> jkwExact "false")

/-! ### 5. Schema Object Fields (`jschema_field`) -/

-- Direct property declarations (`name : s` required, `email? : s` / `email ? : s` / `"k"? : s` optional)
syntax (name := jfieldPropIdent) atomic(rawIdent ":") jschema : jschema_field
syntax (name := jfieldPropIdentOpt) atomic(rawIdent "?" ":") jschema : jschema_field
syntax (name := jfieldPropStr) atomic(str ":") jschema : jschema_field
syntax (name := jfieldPropStrOpt) atomic(str "?" ":") jschema : jschema_field

-- Numeric comparison shorthands
syntax (name := jfieldGe) "≥" jschema_num : jschema_field
syntax (name := jfieldGeAscii) ">=" jschema_num : jschema_field
syntax (name := jfieldGt) ">" jschema_num : jschema_field
syntax (name := jfieldLe) "≤" jschema_num : jschema_field
syntax (name := jfieldLeAscii) "<=" jschema_num : jschema_field
syntax (name := jfieldLt) "<" jschema_num : jschema_field

-- Conditionals (`if`/`then`/`else` using existing Lean keywords)
syntax (name := jfieldIf) "if" jschema
  (atomic("then" notFollowedBy(":")) jschema)?
  (atomic("else" notFollowedBy(":")) jschema)? : jschema_field
syntax (name := jfieldThen) "then" jschema : jschema_field
syntax (name := jfieldElse) "else" jschema : jschema_field

-- Core keywords (non-reserved)
@[jschema_field_parser] def jfieldId : Parser := leading_parser jkw "id" >> strLit
@[jschema_field_parser] def jfieldSchema : Parser := leading_parser (jkw "schema" <|> jkw "schemaUri") >> strLit
@[jschema_field_parser] def jfieldAnchor : Parser := leading_parser jkw "anchor" >> strLit
@[jschema_field_parser] def jfieldDynAnchor : Parser := leading_parser jkw "dynamicAnchor" >> strLit
@[jschema_field_parser] def jfieldRef : Parser := leading_parser jkw "ref" >> strLit
@[jschema_field_parser] def jfieldDynRef : Parser := leading_parser jkw "dynamicRef" >> strLit
@[jschema_field_parser] def jfieldDefs : Parser := leading_parser jkw "defs" >> jbraceEntries `jschema_defEntry
@[jschema_field_parser] def jfieldVocab : Parser := leading_parser jkw "vocabulary" >> jbraceEntries `jschema_vocabEntry
@[jschema_field_parser] def jfieldComment : Parser := leading_parser jkw "comment" >> strLit

-- In-place applicators
@[jschema_field_parser] def jfieldAllOf : Parser := leading_parser jkw "allOf" >> jbracketList (categoryParser `jschema 0)
@[jschema_field_parser] def jfieldAnyOf : Parser := leading_parser jkw "anyOf" >> jbracketList (categoryParser `jschema 0)
@[jschema_field_parser] def jfieldOneOf : Parser := leading_parser jkw "oneOf" >> jbracketList (categoryParser `jschema 0)
@[jschema_field_parser] def jfieldNot : Parser := leading_parser jkw "not" >> categoryParser `jschema 0
@[jschema_field_parser] def jfieldDepSchemas : Parser := leading_parser jkw "dependentSchemas" >> jbraceEntries `jschema_propEntry

-- Child applicators
@[jschema_field_parser] def jfieldPrefixItems : Parser := leading_parser jkw "prefixItems" >> jbracketList (categoryParser `jschema 0)
@[jschema_field_parser] def jfieldItems : Parser := leading_parser jkw "items" >> categoryParser `jschema 0
@[jschema_field_parser] def jfieldContains : Parser := leading_parser jkw "contains" >> categoryParser `jschema 0
@[jschema_field_parser] def jfieldMaxContains : Parser := leading_parser jkw "maxContains" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldMinContains : Parser := leading_parser jkw "minContains" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldProperties : Parser := leading_parser jkw "properties" >> jbraceEntries `jschema_propEntry
@[jschema_field_parser] def jfieldPatProps : Parser := leading_parser jkw "patternProperties" >> jbraceEntries `jschema_patPropEntry
@[jschema_field_parser] def jfieldAddProps : Parser := leading_parser jkw "additionalProperties" >> categoryParser `jschema 0
@[jschema_field_parser] def jfieldClosed : Parser := leading_parser jkw "closed"
@[jschema_field_parser] def jfieldPropNames : Parser := leading_parser jkw "propertyNames" >> categoryParser `jschema 0

-- Unevaluated
@[jschema_field_parser] def jfieldUnevItems : Parser := leading_parser jkw "unevaluatedItems" >> categoryParser `jschema 0
@[jschema_field_parser] def jfieldUnevProps : Parser := leading_parser jkw "unevaluatedProperties" >> categoryParser `jschema 0

-- Validation (general)
@[jschema_field_parser] def jfieldTypeSingle : Parser :=
  leading_parser atomic (jkw "type" >> notFollowedBy (symbol "[") "[") >> Parser.ident
@[jschema_field_parser] def jfieldTypeMany : Parser :=
  leading_parser atomic (jkw "type" >> symbol "[") >> sepBy Parser.ident "," (allowTrailingSep := true) >> symbol "]"
@[jschema_field_parser] def jfieldEnum : Parser := leading_parser jkw "enum" >> jbracketList (categoryParser `jschema_val 0)
@[jschema_field_parser] def jfieldConst : Parser := leading_parser jkw "const" >> categoryParser `jschema_val 0

-- Validation (numeric)
@[jschema_field_parser] def jfieldMultipleOf : Parser := leading_parser jkw "multipleOf" >> categoryParser `jschema_num 0
@[jschema_field_parser] def jfieldMaximum : Parser := leading_parser jkw "maximum" >> categoryParser `jschema_num 0
@[jschema_field_parser] def jfieldExclMax : Parser := leading_parser jkw "exclusiveMaximum" >> categoryParser `jschema_num 0
@[jschema_field_parser] def jfieldMinimum : Parser := leading_parser jkw "minimum" >> categoryParser `jschema_num 0
@[jschema_field_parser] def jfieldExclMin : Parser := leading_parser jkw "exclusiveMinimum" >> categoryParser `jschema_num 0

-- Validation (string)
@[jschema_field_parser] def jfieldMaxLength : Parser := leading_parser jkw "maxLength" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldMinLength : Parser := leading_parser jkw "minLength" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldPattern : Parser := leading_parser jkw "pattern" >> strLit

-- Validation (array)
@[jschema_field_parser] def jfieldMaxItems : Parser := leading_parser jkw "maxItems" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldMinItems : Parser := leading_parser jkw "minItems" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldUniqueItems : Parser := leading_parser jkw "uniqueItems" >> optional jboolOpt

-- Validation (object)
@[jschema_field_parser] def jfieldMaxProps : Parser := leading_parser jkw "maxProperties" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldMinProps : Parser := leading_parser jkw "minProperties" >> categoryParser `jschema_nat 0
@[jschema_field_parser] def jfieldRequired : Parser := leading_parser jkw "required" >> jbracketList strLit
@[jschema_field_parser] def jfieldDepReq : Parser := leading_parser jkw "dependentRequired" >> jbraceEntries `jschema_depReqEntry

-- Format & Content
@[jschema_field_parser] def jfieldFormat : Parser := leading_parser jkw "format" >> strLit
@[jschema_field_parser] def jfieldContentEnc : Parser := leading_parser jkw "contentEncoding" >> strLit
@[jschema_field_parser] def jfieldContentMedia : Parser := leading_parser jkw "contentMediaType" >> strLit
@[jschema_field_parser] def jfieldContentSchema : Parser := leading_parser jkw "contentSchema" >> categoryParser `jschema 0

-- Meta-data
@[jschema_field_parser] def jfieldTitle : Parser := leading_parser jkw "title" >> strLit
@[jschema_field_parser] def jfieldDesc : Parser := leading_parser jkw "description" >> strLit
@[jschema_field_parser] def jfieldDefault : Parser := leading_parser jkw "default" >> categoryParser `jschema_val 0
@[jschema_field_parser] def jfieldDeprecated : Parser := leading_parser jkw "deprecated" >> optional jboolOpt
@[jschema_field_parser] def jfieldReadOnly : Parser := leading_parser jkw "readOnly" >> optional jboolOpt
@[jschema_field_parser] def jfieldWriteOnly : Parser := leading_parser jkw "writeOnly" >> optional jboolOpt
@[jschema_field_parser] def jfieldExamples : Parser := leading_parser jkw "examples" >> jbracketList (categoryParser `jschema_val 0)

-- Extension / unknown keyword
@[jschema_field_parser] def jfieldExt : Parser := leading_parser jkw "ext" >> strLit >> categoryParser `jschema_val 0

/-! ### 6. Top-Level & Subschema Grammar (`jschema`) -/

-- Structural atoms & combinators (using existing Lean punctuation/keywords)
syntax:max (name := jschParen) "(" jschema ")" : jschema
syntax:max (name := jschBlock) "{" (jschema_field ","?)* "}" : jschema
syntax:80 (name := jschRefine) jschema:80 "{" (jschema_field ","?)* "}" : jschema
syntax:75 (name := jschNotBang) "!" jschema:75 : jschema
syntax:75 (name := jschNotSym) "¬" jschema:75 : jschema
syntax:35 (name := jschAnd) jschema:36 " & " jschema:35 : jschema
syntax:35 (name := jschAndSym) jschema:36 " ∧ " jschema:35 : jschema
syntax:32 (name := jschXorSym) jschema:33 " ⊕ " jschema:32 : jschema
syntax:30 (name := jschOr) jschema:31 " | " jschema:30 : jschema
syntax:30 (name := jschOrSym) jschema:31 " ∨ " jschema:30 : jschema
syntax:20 (name := jschIf) "if" jschema "then" jschema
  (atomic("else" notFollowedBy(":")) jschema)? : jschema

-- Non-reserved schema atoms & keyword-headed schemas
@[jschema_parser] def jschTrue : Parser := leading_parser jkwExact "true"
@[jschema_parser] def jschFalse : Parser := leading_parser jkwExact "false"
@[jschema_parser] def jschNull : Parser := leading_parser jkwExact "null"
@[jschema_parser] def jschBoolean : Parser := leading_parser jkwExact "boolean"
@[jschema_parser] def jschObject : Parser := leading_parser jkwExact "object"
@[jschema_parser] def jschArray : Parser := leading_parser jkwExact "array"
@[jschema_parser] def jschNumber : Parser := leading_parser jkwExact "number"
@[jschema_parser] def jschString : Parser := leading_parser jkwExact "string"
@[jschema_parser] def jschInteger : Parser := leading_parser jkwExact "integer"

@[jschema_parser] def jschArrayOf : Parser := leading_parser:75
  atomic (jkwExact "array" >> symbol "of" >> notFollowedBy (symbol ":") ":") >> categoryParser `jschema 75
@[jschema_parser] def jschNotWord : Parser := leading_parser:75
  jkw "not" >> categoryParser `jschema 75
@[jschema_parser] def jschRef : Parser := leading_parser jkw "ref" >> strLit
@[jschema_parser] def jschDynRef : Parser := leading_parser jkw "dynamicRef" >> strLit
@[jschema_parser] def jschConst : Parser := leading_parser jkw "const" >> categoryParser `jschema_val 0
@[jschema_parser] def jschEnum : Parser := leading_parser jkw "enum" >> jbracketList (categoryParser `jschema_val 0)
@[jschema_parser] def jschAllOf : Parser := leading_parser jkw "allOf" >> jbracketList (categoryParser `jschema 0)
@[jschema_parser] def jschAnyOf : Parser := leading_parser jkw "anyOf" >> jbracketList (categoryParser `jschema 0)
@[jschema_parser] def jschOneOf : Parser := leading_parser jkw "oneOf" >> jbracketList (categoryParser `jschema 0)

/-! ### 7. Target Dialect & Elaboration Helpers -/

private inductive Target where
  | draft202012
  | v1
  | core
  deriving BEq

private def Target.constName : Target → Name
  | .draft202012 => ``Jsonschema.Draft202012.Schema
  | .v1 => ``Jsonschema.V1.Schema
  | .core => ``Jsonschema.Schema

private def Target.label : Target → String
  | .draft202012 => "Draft 2020-12 JSON Schema"
  | .v1 => "JSON Schema v1"
  | .core => "core JSON Schema"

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

private def quoteSimpleTypeTerm : SimpleType → Term
  | .null => mkIdent ``SimpleType.null
  | .boolean => mkIdent ``SimpleType.boolean
  | .object => mkIdent ``SimpleType.object
  | .array => mkIdent ``SimpleType.array
  | .number => mkIdent ``SimpleType.number
  | .string => mkIdent ``SimpleType.string
  | .integer => mkIdent ``SimpleType.integer

private def parseSimpleTypeIdent (stx : Syntax) : TermElabM SimpleType := do
  let name := match stx.getId.eraseMacroScopes with
    | .str .anonymous s => s
    | n => n.toString
  match SimpleType.ofString? name with
  | some t => pure t
  | none =>
    throwErrorAt stx m!"unknown JSON Schema type '{name}' (expected one of: null, boolean, object, array, number, string, integer)"

private def rawIdentToKey (stx : Syntax) : String :=
  match stx.getId.eraseMacroScopes with
  | .str .anonymous s => s
  | n => n.toString

private def getStrLitVal (stx : Syntax) : TermElabM String :=
  match stx.isStrLit? with
  | some s => pure s
  | none => throwErrorAt stx "expected string literal"

private def getNatLitVal (stx : Syntax) : TermElabM Nat :=
  match stx.isNatLit? with
  | some n => pure n
  | none => throwErrorAt stx "expected natural number literal"

private def getBoolKwVal (stx : Syntax) : TermElabM Bool := do
  let tok := stx.getAtomVal
  if tok == "true" then pure true
  else if tok == "false" then pure false
  else throwErrorAt stx m!"expected 'true' or 'false', got '{tok}'"

private def getOptBoolFlag (stx : Syntax) : TermElabM Bool := do
  if stx.isNone then pure true
  else
    let inner := stx[0]
    getBoolKwVal inner

/-- Parse a `jschema_numLit` syntax node into an exact `Decimal` (and quoted `Decimal` term). -/
private def parseNumLit (stx : Syntax) : TermElabM (Decimal × Term) := do
  let mkSci (neg : Bool) (sciStx : Syntax) : TermElabM (Decimal × Term) := do
    match sciStx.isScientificLit? with
    | none => throwErrorAt sciStx "invalid scientific numeric literal"
    | some (m, negExp, e) =>
      if negExp then
        let mant : Int := if neg then -(Int.ofNat m) else Int.ofNat m
        let d : Decimal := ⟨mant, e⟩
        pure (d, ← quoteDecimalTerm d)
      else if e ≤ 100 then
        let scaled : Nat := m * 10 ^ e
        let mant : Int := if neg then -(Int.ofNat scaled) else Int.ofNat scaled
        let d : Decimal := ⟨mant, 0⟩
        pure (d, ← quoteDecimalTerm d)
      else
        throwErrorAt sciStx m!"scientific exponent e+{e} is too large for a compile-time literal; use $(Decimal.mk ...)"
  match stx.getKind with
  | ``jnumNat =>
    let n ← getNatLitVal stx[0]
    let d := Decimal.ofNat n
    pure (d, ← quoteDecimalTerm d)
  | ``jnumSci => mkSci false stx[0]
  | ``jnumNegNat =>
    let n ← getNatLitVal stx[1]
    let d := Decimal.ofInt (-(Int.ofNat n))
    pure (d, ← quoteDecimalTerm d)
  | ``jnumNegSci => mkSci true stx[1]
  | _ => throwErrorAt stx "expected numeric literal"

/-- Elaborate a `jschema_num` into a `Decimal` term (either literal or spliced `$(expr)`). -/
private def elabJNum (stx : Syntax) : TermElabM Term := do
  if stx.isAntiquot then
    let t : Term := ⟨stx.getAntiquotTerm⟩
    `(($t : Jsonschema.Decimal))
  else if stx.getKind == ``jnumFromLit then
    return (← parseNumLit stx[0]).2
  else
    throwErrorAt stx "expected numeric literal or $(Decimal)"

/-- Elaborate a `multipleOf` argument into `PosDecimal` (for `Draft202012`/`V1`) or `Decimal` (for `core`). -/
private def elabMultipleOf (target : Target) (stx : Syntax) : TermElabM Term := do
  if stx.isAntiquot then
    let t : Term := ⟨stx.getAntiquotTerm⟩
    match target with
    | .core => `(($t : Jsonschema.Decimal))
    | .draft202012 | .v1 => `(($t : Jsonschema.PosDecimal))
  else if stx.getKind == ``jnumFromLit then
    let (d, dt) ← parseNumLit stx[0]
    match target with
    | .core => pure dt
    | .draft202012 | .v1 =>
      if 0 < d.mantissa then
        `(Jsonschema.PosDecimal.mk $dt (by decide))
      else
        throwErrorAt stx m!"invalid {target.label}: 'multipleOf' must be strictly greater than 0, got {d}"
  else
    throwErrorAt stx "expected strictly positive number or $(PosDecimal)"

/-- Elaborate a `jschema_nat` into a `Nat` term (literal or spliced `$(expr)`). -/
private def elabJNat (stx : Syntax) : TermElabM Term := do
  if stx.isAntiquot then
    let t : Term := ⟨stx.getAntiquotTerm⟩
    `(($t : Nat))
  else if stx.getKind == ``jnatLit then
    return quoteNatTerm (← getNatLitVal stx[0])
  else
    throwErrorAt stx "expected natural number literal or $(Nat)"

/-- Elaborate a `jschema_val` JSON value literal (with optional `$(expr)` splicing) into a `Value` term. -/
private partial def elabJVal (stx : Syntax) : TermElabM Term := do
  if stx.isAntiquot then
    let t : Term := ⟨stx.getAntiquotTerm⟩
    `(($t : Jsonschema.Value))
  else
    match stx.getKind with
    | ``jvalNull => `(Jsonschema.Value.null)
    | ``jvalTrue => `(Jsonschema.Value.bool true)
    | ``jvalFalse => `(Jsonschema.Value.bool false)
    | ``jvalNum => do
      let (_, dt) ← parseNumLit stx[0]
      `(Jsonschema.Value.num $dt)
    | ``jvalStr => do
      let s ← getStrLitVal stx[0]
      `(Jsonschema.Value.str $(quoteStrTerm s))
    | ``jvalArr => do
      let elems ← stx[1].getSepArgs.toList.mapM elabJVal
      `(Jsonschema.Value.arr $(← quoteListTerm elems))
    | ``jvalObj => do
      let mut pairs : List Term := []
      for item in stx[1].getArgs do
        let entry := item[0]
        let (k, valStx) ← match entry.getKind with
          | ``jvalEntryIdent => pure (rawIdentToKey entry[0], entry[2])
          | ``jvalEntryStr => pure (← getStrLitVal entry[0], entry[2])
          | _ => throwErrorAt entry "expected JSON object entry 'key: value'"
        let vt ← elabJVal valStx
        pairs := pairs ++ [← `(($(quoteStrTerm k), $vt))]
      `(Jsonschema.Value.obj $(← quoteListTerm pairs))
    | _ => throwErrorAt stx "expected JSON value"

private def validateRegex (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 | .v1 =>
    match RegexPattern.parse s with
    | .ok _ => `(Jsonschema.RegexPattern.ofValid $(quoteStrTerm s) (by decide))
    | .error e =>
      throwErrorAt strStx m!"invalid {target.label}: invalid ECMA-262 regex '{s}': {e}"

private def validateUniqueStrings (target : Target) (kwName : String)
    (items : List (Syntax × String)) : TermElabM Term := do
  let mut seen : List String := []
  for (stx, s) in items do
    if seen.contains s then
      if target != .core then
        throwErrorAt stx m!"invalid {target.label}: duplicate key '{s}' in '{kwName}'"
    seen := seen ++ [s]
  let listT ← quoteListTerm (items.map fun (_, s) => quoteStrTerm s)
  match target with
  | .core => pure listT
  | .draft202012 | .v1 => `(Jsonschema.UniqueStrings.mk $listT (by decide))

private def validateTypeList (target : Target) (errStx : Syntax)
    (items : List (Syntax × SimpleType)) : TermElabM Term := do
  match target with
  | .core =>
    quoteListTerm (items.map fun (_, t) => quoteSimpleTypeTerm t)
  | .draft202012 | .v1 =>
    match items with
    | [] =>
      throwErrorAt errStx m!"invalid {target.label}: 'type' array must be non-empty"
    | [(_, t)] =>
      `(Jsonschema.TypeConstraint.single $(quoteSimpleTypeTerm t))
    | (_, hd) :: tl =>
      let mut seen : List SimpleType := [hd]
      for (stx, t) in tl do
        if seen.contains t then
          throwErrorAt stx m!"invalid {target.label}: duplicate type '{t}' in 'type' constraint"
        seen := seen ++ [t]
      let tlTerms := tl.map fun (_, t) => quoteSimpleTypeTerm t
      `(Jsonschema.TypeConstraint.many (Jsonschema.NonEmptyList.mk $(quoteSimpleTypeTerm hd) $(← quoteListTerm tlTerms)) (by decide))

private def buildNelOrList (target : Target) (kwName : String) (errStx : Syntax)
    (elems : List Term) : TermElabM Term := do
  match target with
  | .core => quoteListTerm elems
  | .draft202012 | .v1 =>
    match elems with
    | [] =>
      throwErrorAt errStx m!"invalid {target.label}: '{kwName}' must be a non-empty array of schemas"
    | hd :: tl =>
      `(Jsonschema.NonEmptyList.mk $hd $(← quoteListTerm tl))

private abbrev FieldStx := TSyntax ``Lean.Parser.Term.structInstField

private def mkFieldStx (name : Name) (val : Term) : TermElabM FieldStx := do
  let id := mkIdent name
  `(Lean.Parser.Term.structInstField| $id:ident := $val)

private def pushOptTermField (acc : Array FieldStx) (name : Name)
    (x : Option Term) : TermElabM (Array FieldStx) := do
  match x with
  | none => pure acc
  | some t =>
    let vt ← `(some $t)
    pure (acc.push (← mkFieldStx name vt))

/-- Mutable accumulator while elaborating a single schema object `{ ... }` block. -/
private structure ObjBuilder where
  -- Core
  id : Option Term := none
  schemaUri : Option Term := none
  anchor : Option Term := none
  dynamicAnchor : Option Term := none
  ref : Option Term := none
  dynamicRef : Option Term := none
  defs : Option (List (String × Term)) := none
  vocabulary : Option (List (String × Bool)) := none
  comment : Option Term := none
  -- In-place applicators
  allOf : Option Term := none
  anyOf : Option Term := none
  oneOf : Option Term := none
  «not» : Option Term := none
  «if» : Option Term := none
  «then» : Option Term := none
  «else» : Option Term := none
  dependentSchemas : Option (List (String × Term)) := none
  -- Child applicators
  prefixItems : Option Term := none
  items : Option Term := none
  contains : Option Term := none
  maxContains : Option Term := none
  minContains : Option Term := none
  properties : Option (List (Syntax × String × Term)) := none
  patternProperties : Option (List (Syntax × String × Term × Term)) := none -- (stx, patStr, patTerm, schTerm)
  additionalProperties : Option Term := none
  propertyNames : Option Term := none
  -- Unevaluated
  unevaluatedItems : Option Term := none
  unevaluatedProperties : Option Term := none
  -- Validation (general)
  «type» : Option Term := none
  «enum» : Option Term := none
  «const» : Option Term := none
  -- Validation (numeric)
  multipleOf : Option Term := none
  maximum : Option Term := none
  exclusiveMaximum : Option Term := none
  minimum : Option Term := none
  exclusiveMinimum : Option Term := none
  -- Validation (string)
  maxLength : Option Term := none
  minLength : Option Term := none
  pattern : Option Term := none
  -- Validation (array)
  maxItems : Option Term := none
  minItems : Option Term := none
  uniqueItems : Option Term := none
  -- Validation (object)
  maxProperties : Option Term := none
  minProperties : Option Term := none
  required : Option (List (Syntax × String)) := none
  dependentRequired : Option (List (String × Term)) := none
  -- Format & Content
  format : Option Term := none
  contentEncoding : Option Term := none
  contentMediaType : Option Term := none
  contentSchema : Option Term := none
  -- Meta-data
  title : Option Term := none
  description : Option Term := none
  default : Option Term := none
  deprecated : Option Term := none
  readOnly : Option Term := none
  writeOnly : Option Term := none
  examples : Option Term := none
  -- Extension keywords (`ext`)
  unknown : List (Syntax × String × Term) := []

private def setOnce {α : Type} (cur : Option α) (stx : Syntax) (kwName : String) (val : α) :
    TermElabM (Option α) := do
  if cur.isSome then
    throwErrorAt stx m!"duplicate keyword '{kwName}' in schema object"
  pure (some val)

private def addProperty (b : ObjBuilder) (keyStx : Syntax) (k : String) (schT : Term) :
    TermElabM ObjBuilder := do
  let existing := b.properties.getD []
  if existing.any fun (_, k', _) => k' == k then
    throwErrorAt keyStx m!"duplicate property '{k}' in schema object"
  pure { b with properties := some (existing ++ [(keyStx, k, schT)]) }

private def addRequiredKey (target : Target) (b : ObjBuilder) (keyStx : Syntax) (k : String) :
    TermElabM ObjBuilder := do
  let existing := b.required.getD []
  if target != .core && existing.any fun (_, k') => k' == k then
    throwErrorAt keyStx m!"invalid {target.label}: duplicate key '{k}' in 'required'"
  pure { b with required := some (existing ++ [(keyStx, k)]) }

private def buildObjTerm (target : Target) (b : ObjBuilder) : TermElabM Term := do
  let mut fs : Array FieldStx := #[]
  fs ← pushOptTermField fs `id b.id
  fs ← pushOptTermField fs `schemaUri b.schemaUri
  fs ← pushOptTermField fs `anchor b.anchor
  fs ← pushOptTermField fs `dynamicAnchor b.dynamicAnchor
  fs ← pushOptTermField fs `ref b.ref
  fs ← pushOptTermField fs `dynamicRef b.dynamicRef
  if let some ds := b.defs then
    let ps ← ds.mapM fun (k, vt) => `(($(quoteStrTerm k), $vt))
    let lt ← quoteListTerm ps
    match target with
    | .core => fs := fs.push (← mkFieldStx `defs lt)
    | .draft202012 | .v1 => fs := fs.push (← mkFieldStx `defs (← `(some $lt)))
  if let some vs := b.vocabulary then
    let ps ← vs.mapM fun (u, fl) =>
      match target with
      | .core => `(($(quoteStrTerm u), $(quoteBoolTerm fl)))
      | .draft202012 => `((Jsonschema.UriRef.mk $(quoteStrTerm u), $(quoteBoolTerm fl)))
      | .v1 => `(($(quoteStrTerm u), $(quoteBoolTerm fl)))
    let lt ← quoteListTerm ps
    fs := fs.push (← mkFieldStx `vocabulary (← `(some $lt)))
  fs ← pushOptTermField fs `comment b.comment
  fs ← pushOptTermField fs `allOf b.allOf
  fs ← pushOptTermField fs `anyOf b.anyOf
  fs ← pushOptTermField fs `oneOf b.oneOf
  fs ← pushOptTermField fs `not b.«not»
  fs ← pushOptTermField fs `if b.«if»
  fs ← pushOptTermField fs `then b.«then»
  fs ← pushOptTermField fs `else b.«else»
  if let some ds := b.dependentSchemas then
    let ps ← ds.mapM fun (k, vt) => `(($(quoteStrTerm k), $vt))
    fs := fs.push (← mkFieldStx `dependentSchemas (← `(some $(← quoteListTerm ps))))
  fs ← pushOptTermField fs `prefixItems b.prefixItems
  fs ← pushOptTermField fs `items b.items
  fs ← pushOptTermField fs `contains b.contains
  fs ← pushOptTermField fs `maxContains b.maxContains
  fs ← pushOptTermField fs `minContains b.minContains
  if let some ps := b.properties then
    let pairs ← ps.mapM fun (_, k, vt) => `(($(quoteStrTerm k), $vt))
    fs := fs.push (← mkFieldStx `properties (← `(some $(← quoteListTerm pairs))))
  if let some ps := b.patternProperties then
    let pairs ← ps.mapM fun (_, _, pt, vt) => `(($pt, $vt))
    fs := fs.push (← mkFieldStx `patternProperties (← `(some $(← quoteListTerm pairs))))
  fs ← pushOptTermField fs `additionalProperties b.additionalProperties
  fs ← pushOptTermField fs `propertyNames b.propertyNames
  fs ← pushOptTermField fs `unevaluatedItems b.unevaluatedItems
  fs ← pushOptTermField fs `unevaluatedProperties b.unevaluatedProperties
  fs ← pushOptTermField fs `type b.«type»
  fs ← pushOptTermField fs `enum b.«enum»
  fs ← pushOptTermField fs `const b.«const»
  fs ← pushOptTermField fs `multipleOf b.multipleOf
  fs ← pushOptTermField fs `maximum b.maximum
  fs ← pushOptTermField fs `exclusiveMaximum b.exclusiveMaximum
  fs ← pushOptTermField fs `minimum b.minimum
  fs ← pushOptTermField fs `exclusiveMinimum b.exclusiveMinimum
  fs ← pushOptTermField fs `maxLength b.maxLength
  fs ← pushOptTermField fs `minLength b.minLength
  fs ← pushOptTermField fs `pattern b.pattern
  fs ← pushOptTermField fs `maxItems b.maxItems
  fs ← pushOptTermField fs `minItems b.minItems
  fs ← pushOptTermField fs `uniqueItems b.uniqueItems
  fs ← pushOptTermField fs `maxProperties b.maxProperties
  fs ← pushOptTermField fs `minProperties b.minProperties
  if let some reqs := b.required then
    let reqT ← validateUniqueStrings target "required" reqs
    fs := fs.push (← mkFieldStx `required (← `(some $reqT)))
  if let some drs := b.dependentRequired then
    let pairs ← drs.mapM fun (k, ut) => `(($(quoteStrTerm k), $ut))
    fs := fs.push (← mkFieldStx `dependentRequired (← `(some $(← quoteListTerm pairs))))
  fs ← pushOptTermField fs `format b.format
  fs ← pushOptTermField fs `contentEncoding b.contentEncoding
  fs ← pushOptTermField fs `contentMediaType b.contentMediaType
  fs ← pushOptTermField fs `contentSchema b.contentSchema
  fs ← pushOptTermField fs `title b.title
  fs ← pushOptTermField fs `description b.description
  fs ← pushOptTermField fs `default b.default
  fs ← pushOptTermField fs `deprecated b.deprecated
  fs ← pushOptTermField fs `readOnly b.readOnly
  fs ← pushOptTermField fs `writeOnly b.writeOnly
  fs ← pushOptTermField fs `examples b.examples
  if !b.unknown.isEmpty then
    let pairs ← b.unknown.mapM fun (_, k, vt) => `(($(quoteStrTerm k), $vt))
    let lt ← quoteListTerm pairs
    match target with
    | .core => fs := fs.push (← mkFieldStx `unknown lt)
    | .draft202012 | .v1 =>
      fs := fs.push (← mkFieldStx `unknown (← `(Jsonschema.UnknownFields.mk $lt (by decide))))
  match target with
  | .draft202012 =>
    if fs.isEmpty then `(Jsonschema.Draft202012.Schema.obj {})
    else `(Jsonschema.Draft202012.Schema.obj { $[$fs:structInstField],* })
  | .v1 =>
    if fs.isEmpty then `(Jsonschema.V1.Schema.obj {})
    else `(Jsonschema.V1.Schema.obj { $[$fs:structInstField],* })
  | .core =>
    if fs.isEmpty then `(Jsonschema.Schema.obj {})
    else `(Jsonschema.Schema.obj { $[$fs:structInstField],* })

private def quoteBoolSchema (target : Target) (b : Bool) : TermElabM Term :=
  match target with
  | .draft202012 => `(Jsonschema.Draft202012.Schema.bool $(quoteBoolTerm b))
  | .v1 => `(Jsonschema.V1.Schema.bool $(quoteBoolTerm b))
  | .core => `(Jsonschema.Schema.bool $(quoteBoolTerm b))

private def validateId (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 =>
    match Draft202012Id.parse s with
    | .ok _ => `(Jsonschema.Draft202012Id.mk $(quoteStrTerm s) (by decide))
    | .error e => throwErrorAt strStx m!"invalid Draft 2020-12 JSON Schema: {e}"
  | .v1 =>
    match V1Id.parse s with
    | .ok _ => `(Jsonschema.V1Id.mk $(quoteStrTerm s) (by decide))
    | .error e => throwErrorAt strStx m!"invalid JSON Schema v1: {e}"

private def validateSchemaUri (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 => `(Jsonschema.UriRef.mk $(quoteStrTerm s))
  | .v1 =>
    match V1SchemaUri.parse s with
    | .ok _ => `(Jsonschema.V1SchemaUri.mk $(quoteStrTerm s) (by decide))
    | .error e => throwErrorAt strStx m!"invalid JSON Schema v1: {e}"

private def validateAnchor (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 =>
    match Draft202012Anchor.parse s with
    | .ok _ => `(Jsonschema.Draft202012Anchor.mk $(quoteStrTerm s) (by decide))
    | .error e => throwErrorAt strStx m!"invalid Draft 2020-12 JSON Schema: {e}"
  | .v1 =>
    match V1Anchor.parse s with
    | .ok _ => `(Jsonschema.V1Anchor.mk $(quoteStrTerm s) (by decide))
    | .error e => throwErrorAt strStx m!"invalid JSON Schema v1: {e}"

private def validateRef (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 | .v1 => `(Jsonschema.UriRef.mk $(quoteStrTerm s))

private def validateDynRef (target : Target) (strStx : Syntax) : TermElabM Term := do
  let s ← getStrLitVal strStx
  match target with
  | .core => pure (quoteStrTerm s)
  | .draft202012 => `(Jsonschema.UriRef.mk $(quoteStrTerm s))
  | .v1 =>
    match V1DynamicRef.parse s with
    | .ok (.anchor a) =>
      `(Jsonschema.V1DynamicRef.anchor (Jsonschema.V1Anchor.mk $(quoteStrTerm a.name) (by decide)))
    | .ok (.fragmentAnchor a) =>
      `(Jsonschema.V1DynamicRef.fragmentAnchor (Jsonschema.V1Anchor.mk $(quoteStrTerm a.name) (by decide)))
    | .error e => throwErrorAt strStx m!"invalid JSON Schema v1: {e}"

/-- Try to interpret a `jschema` atom as a bare `SimpleType`. -/
private def asBareType? (stx : Syntax) : Option SimpleType :=
  match stx.getKind with
  | ``jschNull => some .null
  | ``jschBoolean => some .boolean
  | ``jschObject => some .object
  | ``jschArray => some .array
  | ``jschNumber => some .number
  | ``jschString => some .string
  | ``jschInteger => some .integer
  | _ => none

/-- Strip enclosing parentheses `(...)` from a `jschema` node. -/
private partial def unwrapParens (stx : Syntax) : Syntax :=
  if stx.getKind == ``jschParen then unwrapParens stx[1] else stx

/-- Flatten a chain of `|` / `∨` branches (unwrapping parens around nested `|`). -/
private partial def collectOrBranches (stx : Syntax) : List Syntax :=
  let s := unwrapParens stx
  if s.getKind == ``jschOr || s.getKind == ``jschOrSym then
    collectOrBranches s[0] ++ collectOrBranches s[2]
  else
    [s]

/-- Flatten a chain of `&` / `∧` branches. -/
private partial def collectAndBranches (stx : Syntax) : List Syntax :=
  let s := unwrapParens stx
  if s.getKind == ``jschAnd || s.getKind == ``jschAndSym then
    collectAndBranches s[0] ++ collectAndBranches s[2]
  else
    [s]

/-- Flatten a chain of `⊕` branches. -/
private partial def collectXorBranches (stx : Syntax) : List Syntax :=
  let s := unwrapParens stx
  if s.getKind == ``jschXorSym then
    collectXorBranches s[0] ++ collectXorBranches s[2]
  else
    [s]

/-- If every branch in `xs` is a bare `SimpleType`, return `some [(stx, t), ...]`. -/
private def allBareTypes? (xs : List Syntax) : Option (List (Syntax × SimpleType)) :=
  xs.mapM fun s => (asBareType? s).map (s, ·)

mutual

/-- Apply a single `jschema_field` entry to an `ObjBuilder`. -/
private partial def elabJField (target : Target) (b : ObjBuilder) (stx : Syntax) :
    TermElabM ObjBuilder := do
  if stx.isAntiquot then
    throwErrorAt stx "in 'schema%' blocks, write core keywords without '$' (e.g. 'id', 'ref', 'defs', 'anchor', 'schema', 'dynamicRef', 'dynamicAnchor', 'vocabulary', 'comment')"
  match stx.getKind with
  -- Direct property declarations
  | ``jfieldPropIdent =>
    let keyStx := stx[0]
    let raw := rawIdentToKey keyStx
    let schT ← elabJSchema target stx[2]
    if raw.endsWith "?" && raw.length > 1 then
      let k := (raw.dropEnd 1).toString
      addProperty b keyStx k schT
    else
      let b ← addProperty b keyStx raw schT
      addRequiredKey target b keyStx raw
  | ``jfieldPropIdentOpt =>
    let keyStx := stx[0]
    let k := rawIdentToKey keyStx
    let schT ← elabJSchema target stx[3]
    addProperty b keyStx k schT
  | ``jfieldPropStr =>
    let keyStx := stx[0]
    let k ← getStrLitVal keyStx
    let schT ← elabJSchema target stx[2]
    let b ← addProperty b keyStx k schT
    addRequiredKey target b keyStx k
  | ``jfieldPropStrOpt =>
    let keyStx := stx[0]
    let k ← getStrLitVal keyStx
    let schT ← elabJSchema target stx[3]
    addProperty b keyStx k schT

  -- Numeric comparison sugar
  | ``jfieldGe | ``jfieldGeAscii =>
    pure { b with minimum := ← setOnce b.minimum stx "minimum" (← elabJNum stx[1]) }
  | ``jfieldGt =>
    pure { b with exclusiveMinimum := ← setOnce b.exclusiveMinimum stx "exclusiveMinimum" (← elabJNum stx[1]) }
  | ``jfieldLe | ``jfieldLeAscii =>
    pure { b with maximum := ← setOnce b.maximum stx "maximum" (← elabJNum stx[1]) }
  | ``jfieldLt =>
    pure { b with exclusiveMaximum := ← setOnce b.exclusiveMaximum stx "exclusiveMaximum" (← elabJNum stx[1]) }

  -- Conditionals
  | ``jfieldIf =>
    let mut b := { b with «if» := ← setOnce b.«if» stx "if" (← elabJSchema target stx[1]) }
    let thenOpt := stx[2]
    if !thenOpt.isNone then
      let thenSch := thenOpt[1]
      b := { b with «then» := ← setOnce b.«then» thenOpt "then" (← elabJSchema target thenSch) }
    let elseOpt := stx[3]
    if !elseOpt.isNone then
      let elseSch := elseOpt[1]
      b := { b with «else» := ← setOnce b.«else» elseOpt "else" (← elabJSchema target elseSch) }
    pure b
  | ``jfieldThen =>
    pure { b with «then» := ← setOnce b.«then» stx "then" (← elabJSchema target stx[1]) }
  | ``jfieldElse =>
    pure { b with «else» := ← setOnce b.«else» stx "else" (← elabJSchema target stx[1]) }

  -- Core keywords
  | ``jfieldId =>
    pure { b with id := ← setOnce b.id stx "$id" (← validateId target stx[1]) }
  | ``jfieldSchema =>
    pure { b with schemaUri := ← setOnce b.schemaUri stx "$schema" (← validateSchemaUri target stx[1]) }
  | ``jfieldAnchor =>
    pure { b with anchor := ← setOnce b.anchor stx "$anchor" (← validateAnchor target stx[1]) }
  | ``jfieldDynAnchor =>
    pure { b with dynamicAnchor := ← setOnce b.dynamicAnchor stx "$dynamicAnchor" (← validateAnchor target stx[1]) }
  | ``jfieldRef =>
    pure { b with ref := ← setOnce b.ref stx "$ref" (← validateRef target stx[1]) }
  | ``jfieldDynRef =>
    pure { b with dynamicRef := ← setOnce b.dynamicRef stx "$dynamicRef" (← validateDynRef target stx[1]) }
  | ``jfieldDefs =>
    let mut entries : List (String × Term) := []
    let mut seen : List String := []
    for item in stx[2].getArgs do
      let entry := item[0]
      let (kStx, k, schStx) ← match entry.getKind with
        | ``jdefEntryIdent => pure (entry[0], rawIdentToKey entry[0], entry[2])
        | ``jdefEntryStr => pure (entry[0], ← getStrLitVal entry[0], entry[2])
        | _ => throwErrorAt entry "expected definition 'name := <schema>'"
      if seen.contains k then
        throwErrorAt kStx m!"duplicate definition '{k}' in 'defs'"
      seen := seen ++ [k]
      entries := entries ++ [(k, ← elabJSchema target schStx)]
    pure { b with defs := ← setOnce b.defs stx "$defs" entries }
  | ``jfieldVocab =>
    if target == .v1 then
      throwErrorAt stx "invalid JSON Schema v1: '$vocabulary' is removed in JSON Schema v1 (use 'ext \"$vocabulary\" ...' if you intentionally want an unknown annotation)"
    let mut entries : List (String × Bool) := []
    let mut seen : List String := []
    for item in stx[2].getArgs do
      let entry := item[0]
      let uStx := entry[0]
      let u ← getStrLitVal uStx
      if seen.contains u then
        throwErrorAt uStx m!"duplicate URI '{u}' in 'vocabulary'"
      seen := seen ++ [u]
      let fl ← getBoolKwVal entry[2]
      entries := entries ++ [(u, fl)]
    pure { b with vocabulary := ← setOnce b.vocabulary stx "$vocabulary" entries }
  | ``jfieldComment =>
    let s ← getStrLitVal stx[1]
    pure { b with comment := ← setOnce b.comment stx "$comment" (quoteStrTerm s) }

  -- In-place applicators
  | ``jfieldAllOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "allOf" stx elems
    pure { b with allOf := ← setOnce b.allOf stx "allOf" t }
  | ``jfieldAnyOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "anyOf" stx elems
    pure { b with anyOf := ← setOnce b.anyOf stx "anyOf" t }
  | ``jfieldOneOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "oneOf" stx elems
    pure { b with oneOf := ← setOnce b.oneOf stx "oneOf" t }
  | ``jfieldNot =>
    pure { b with «not» := ← setOnce b.«not» stx "not" (← elabJSchema target stx[1]) }
  | ``jfieldDepSchemas =>
    let mut entries : List (String × Term) := []
    let mut seen : List String := []
    for item in stx[2].getArgs do
      let entry := item[0]
      let (kStx, k, schStx) ← match entry.getKind with
        | ``jpropEntryIdent => pure (entry[0], rawIdentToKey entry[0], entry[2])
        | ``jpropEntryStr => pure (entry[0], ← getStrLitVal entry[0], entry[2])
        | _ => throwErrorAt entry "expected dependent schema entry 'key : <schema>'"
      if seen.contains k then
        throwErrorAt kStx m!"duplicate key '{k}' in 'dependentSchemas'"
      seen := seen ++ [k]
      entries := entries ++ [(k, ← elabJSchema target schStx)]
    pure { b with dependentSchemas := ← setOnce b.dependentSchemas stx "dependentSchemas" entries }

  -- Child applicators
  | ``jfieldPrefixItems =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "prefixItems" stx elems
    pure { b with prefixItems := ← setOnce b.prefixItems stx "prefixItems" t }
  | ``jfieldItems =>
    pure { b with items := ← setOnce b.items stx "items" (← elabJSchema target stx[1]) }
  | ``jfieldContains =>
    pure { b with contains := ← setOnce b.contains stx "contains" (← elabJSchema target stx[1]) }
  | ``jfieldMaxContains =>
    pure { b with maxContains := ← setOnce b.maxContains stx "maxContains" (← elabJNat stx[1]) }
  | ``jfieldMinContains =>
    pure { b with minContains := ← setOnce b.minContains stx "minContains" (← elabJNat stx[1]) }
  | ``jfieldProperties =>
    let mut b := b
    let items := stx[2].getArgs
    if items.isEmpty && b.properties.isNone then
      b := { b with properties := some [] }
    for item in items do
      let entry := item[0]
      let (kStx, k, schStx) ← match entry.getKind with
        | ``jpropEntryIdent => pure (entry[0], rawIdentToKey entry[0], entry[2])
        | ``jpropEntryStr => pure (entry[0], ← getStrLitVal entry[0], entry[2])
        | _ => throwErrorAt entry "expected property entry 'key : <schema>'"
      b ← addProperty b kStx k (← elabJSchema target schStx)
    pure b
  | ``jfieldPatProps =>
    let mut entries : List (Syntax × String × Term × Term) := []
    for item in stx[2].getArgs do
      let entry := item[0]
      let patStx := entry[0]
      let patStr ← getStrLitVal patStx
      if entries.any fun (_, p, _, _) => p == patStr then
        throwErrorAt patStx m!"duplicate pattern '{patStr}' in 'patternProperties'"
      let patT ← validateRegex target patStx
      let schT ← elabJSchema target entry[2]
      entries := entries ++ [(patStx, patStr, patT, schT)]
    pure { b with patternProperties := ← setOnce b.patternProperties stx "patternProperties" entries }
  | ``jfieldAddProps =>
    pure { b with additionalProperties := ← setOnce b.additionalProperties stx "additionalProperties" (← elabJSchema target stx[1]) }
  | ``jfieldClosed =>
    let botT ← quoteBoolSchema target false
    pure { b with additionalProperties := ← setOnce b.additionalProperties stx "additionalProperties" botT }
  | ``jfieldPropNames =>
    pure { b with propertyNames := ← setOnce b.propertyNames stx "propertyNames" (← elabJSchema target stx[1]) }

  -- Unevaluated
  | ``jfieldUnevItems =>
    pure { b with unevaluatedItems := ← setOnce b.unevaluatedItems stx "unevaluatedItems" (← elabJSchema target stx[1]) }
  | ``jfieldUnevProps =>
    pure { b with unevaluatedProperties := ← setOnce b.unevaluatedProperties stx "unevaluatedProperties" (← elabJSchema target stx[1]) }

  -- Validation (general)
  | ``jfieldTypeSingle =>
    let t ← parseSimpleTypeIdent stx[1]
    let tyT ← validateTypeList target stx [(stx[1], t)]
    pure { b with «type» := ← setOnce b.«type» stx "type" tyT }
  | ``jfieldTypeMany =>
    let ts ← stx[2].getSepArgs.toList.mapM fun idStx => do
      pure (idStx, ← parseSimpleTypeIdent idStx)
    let tyT ← validateTypeList target stx ts
    pure { b with «type» := ← setOnce b.«type» stx "type" tyT }
  | ``jfieldEnum =>
    let vs ← stx[2].getSepArgs.toList.mapM elabJVal
    pure { b with «enum» := ← setOnce b.«enum» stx "enum" (← quoteListTerm vs) }
  | ``jfieldConst =>
    pure { b with «const» := ← setOnce b.«const» stx "const" (← elabJVal stx[1]) }

  -- Validation (numeric)
  | ``jfieldMultipleOf =>
    pure { b with multipleOf := ← setOnce b.multipleOf stx "multipleOf" (← elabMultipleOf target stx[1]) }
  | ``jfieldMaximum =>
    pure { b with maximum := ← setOnce b.maximum stx "maximum" (← elabJNum stx[1]) }
  | ``jfieldExclMax =>
    pure { b with exclusiveMaximum := ← setOnce b.exclusiveMaximum stx "exclusiveMaximum" (← elabJNum stx[1]) }
  | ``jfieldMinimum =>
    pure { b with minimum := ← setOnce b.minimum stx "minimum" (← elabJNum stx[1]) }
  | ``jfieldExclMin =>
    pure { b with exclusiveMinimum := ← setOnce b.exclusiveMinimum stx "exclusiveMinimum" (← elabJNum stx[1]) }

  -- Validation (string)
  | ``jfieldMaxLength =>
    pure { b with maxLength := ← setOnce b.maxLength stx "maxLength" (← elabJNat stx[1]) }
  | ``jfieldMinLength =>
    pure { b with minLength := ← setOnce b.minLength stx "minLength" (← elabJNat stx[1]) }
  | ``jfieldPattern =>
    pure { b with pattern := ← setOnce b.pattern stx "pattern" (← validateRegex target stx[1]) }

  -- Validation (array)
  | ``jfieldMaxItems =>
    pure { b with maxItems := ← setOnce b.maxItems stx "maxItems" (← elabJNat stx[1]) }
  | ``jfieldMinItems =>
    pure { b with minItems := ← setOnce b.minItems stx "minItems" (← elabJNat stx[1]) }
  | ``jfieldUniqueItems =>
    let fl ← getOptBoolFlag stx[1]
    pure { b with uniqueItems := ← setOnce b.uniqueItems stx "uniqueItems" (quoteBoolTerm fl) }

  -- Validation (object)
  | ``jfieldMaxProps =>
    pure { b with maxProperties := ← setOnce b.maxProperties stx "maxProperties" (← elabJNat stx[1]) }
  | ``jfieldMinProps =>
    pure { b with minProperties := ← setOnce b.minProperties stx "minProperties" (← elabJNat stx[1]) }
  | ``jfieldRequired =>
    let mut b := b
    let elems := stx[2].getSepArgs
    if elems.isEmpty && b.required.isNone then
      b := { b with required := some [] }
    for sStx in elems do
      let s ← getStrLitVal sStx
      b ← addRequiredKey target b sStx s
    pure b
  | ``jfieldDepReq =>
    let mut entries : List (String × Term) := []
    let mut seen : List String := []
    for item in stx[2].getArgs do
      let entry := item[0]
      let (kStx, k, arrStx) ← match entry.getKind with
        | ``jdepReqEntryIdent => pure (entry[0], rawIdentToKey entry[0], entry[3])
        | ``jdepReqEntryStr => pure (entry[0], ← getStrLitVal entry[0], entry[3])
        | _ => throwErrorAt entry "expected dependentRequired entry 'key : [\"a\", ...]'"
      if seen.contains k then
        throwErrorAt kStx m!"duplicate key '{k}' in 'dependentRequired'"
      seen := seen ++ [k]
      let strs ← arrStx.getSepArgs.toList.mapM fun sStx => do
        pure (sStx, ← getStrLitVal sStx)
      let uT ← validateUniqueStrings target s!"dependentRequired.{k}" strs
      entries := entries ++ [(k, uT)]
    pure { b with dependentRequired := ← setOnce b.dependentRequired stx "dependentRequired" entries }

  -- Format & Content
  | ``jfieldFormat =>
    let s ← getStrLitVal stx[1]
    pure { b with format := ← setOnce b.format stx "format" (quoteStrTerm s) }
  | ``jfieldContentEnc =>
    let s ← getStrLitVal stx[1]
    pure { b with contentEncoding := ← setOnce b.contentEncoding stx "contentEncoding" (quoteStrTerm s) }
  | ``jfieldContentMedia =>
    let s ← getStrLitVal stx[1]
    pure { b with contentMediaType := ← setOnce b.contentMediaType stx "contentMediaType" (quoteStrTerm s) }
  | ``jfieldContentSchema =>
    let csT ← match target with
      | .core =>
        let sub ← elabJSchema .draft202012 stx[1]
        `(Jsonschema.Draft202012.Schema.toValue $sub)
      | .draft202012 | .v1 => elabJSchema target stx[1]
    pure { b with contentSchema := ← setOnce b.contentSchema stx "contentSchema" csT }

  -- Meta-data
  | ``jfieldTitle =>
    let s ← getStrLitVal stx[1]
    pure { b with title := ← setOnce b.title stx "title" (quoteStrTerm s) }
  | ``jfieldDesc =>
    let s ← getStrLitVal stx[1]
    pure { b with description := ← setOnce b.description stx "description" (quoteStrTerm s) }
  | ``jfieldDefault =>
    pure { b with default := ← setOnce b.default stx "default" (← elabJVal stx[1]) }
  | ``jfieldDeprecated =>
    let fl ← getOptBoolFlag stx[1]
    pure { b with deprecated := ← setOnce b.deprecated stx "deprecated" (quoteBoolTerm fl) }
  | ``jfieldReadOnly =>
    let fl ← getOptBoolFlag stx[1]
    pure { b with readOnly := ← setOnce b.readOnly stx "readOnly" (quoteBoolTerm fl) }
  | ``jfieldWriteOnly =>
    let fl ← getOptBoolFlag stx[1]
    pure { b with writeOnly := ← setOnce b.writeOnly stx "writeOnly" (quoteBoolTerm fl) }
  | ``jfieldExamples =>
    let vs ← stx[2].getSepArgs.toList.mapM elabJVal
    pure { b with examples := ← setOnce b.examples stx "examples" (← quoteListTerm vs) }

  -- Extension / unknown keyword
  | ``jfieldExt =>
    let kStx := stx[1]
    let k ← getStrLitVal kStx
    match target with
    | .draft202012 =>
      if Draft202012.knownKeywords.contains k then
        throwErrorAt kStx m!"'{k}' is a known Draft 2020-12 keyword; use its dedicated keyword syntax instead of 'ext'"
    | .v1 =>
      if V1.knownKeywords.contains k then
        throwErrorAt kStx m!"'{k}' is a known JSON Schema v1 keyword; use its dedicated keyword syntax instead of 'ext'"
    | .core => pure ()
    if b.unknown.any fun (_, k', _) => k' == k then
      throwErrorAt kStx m!"duplicate extension keyword '{k}'"
    let vT ← elabJVal stx[2]
    pure { b with unknown := b.unknown ++ [(kStx, k, vT)] }

  | _ => throwErrorAt stx m!"unexpected schema field syntax ({stx.getKind})"

/-- Elaborate a `{ field₁, field₂, ... }` list of `jschema_field` entries on top of `init`. -/
private partial def elabJFieldBlock (target : Target) (init : ObjBuilder) (fieldsNode : Syntax) :
    TermElabM Term := do
  let mut b := init
  for item in fieldsNode.getArgs do
    b ← elabJField target b item[0]
  buildObjTerm target b

/-- Elaborate a `jschema` AST into a Lean `Term` of the target schema type. -/
private partial def elabJSchema (target : Target) (stx : Syntax) : TermElabM Term := do
  if stx.isAntiquot then
    let t : Term := ⟨stx.getAntiquotTerm⟩
    let tyId := mkIdent target.constName
    return ← `(($t : $tyId))
  match stx.getKind with
  | ``jschParen => elabJSchema target stx[1]
  | ``jschTrue => quoteBoolSchema target true
  | ``jschFalse => quoteBoolSchema target false
  | ``jschNull | ``jschBoolean | ``jschObject | ``jschArray
  | ``jschNumber | ``jschString | ``jschInteger =>
    let t := (asBareType? stx).get!
    let tyT ← validateTypeList target stx [(stx, t)]
    buildObjTerm target { «type» := some tyT }
  | ``jschBlock =>
    elabJFieldBlock target {} stx[1]
  | ``jschRefine =>
    let lhs := unwrapParens stx[0]
    let fieldsNode := stx[2]
    if let some t := asBareType? lhs then
      let tyT ← validateTypeList target lhs [(lhs, t)]
      elabJFieldBlock target { «type» := some tyT } fieldsNode
    else if lhs.getKind == ``jschOr || lhs.getKind == ``jschOrSym then
      let branches := collectOrBranches lhs
      match allBareTypes? branches with
      | some ts =>
        let tyT ← validateTypeList target lhs ts
        elabJFieldBlock target { «type» := some tyT } fieldsNode
      | none =>
        throwErrorAt stx[0] "constraint block '\{ ... }' can only refine a type, a union of types (e.g. '(object | null) \{ ... }'), or 'array of <schema>'"
    else if lhs.getKind == ``jschArrayOf then
      let tyT ← validateTypeList target lhs [(lhs, .array)]
      let itemT ← elabJSchema target lhs[2]
      elabJFieldBlock target { «type» := some tyT, items := some itemT } fieldsNode
    else
      throwErrorAt stx[0] "constraint block '\{ ... }' can only refine a type, a union of types (e.g. '(object | null) \{ ... }'), or 'array of <schema>'"
  | ``jschArrayOf =>
    let tyT ← validateTypeList target stx [(stx, .array)]
    let itemT ← elabJSchema target stx[2]
    buildObjTerm target { «type» := some tyT, items := some itemT }
  | ``jschNotBang | ``jschNotSym | ``jschNotWord =>
    let sub ← elabJSchema target stx[1]
    buildObjTerm target { «not» := some sub }
  | ``jschAnd | ``jschAndSym =>
    let branches ← (collectAndBranches stx).mapM (elabJSchema target)
    let t ← buildNelOrList target "allOf" stx branches
    buildObjTerm target { allOf := some t }
  | ``jschXorSym =>
    let branches ← (collectXorBranches stx).mapM (elabJSchema target)
    let t ← buildNelOrList target "oneOf" stx branches
    buildObjTerm target { oneOf := some t }
  | ``jschOr | ``jschOrSym =>
    let branches := collectOrBranches stx
    match allBareTypes? branches with
    | some ts =>
      let tyT ← validateTypeList target stx ts
      buildObjTerm target { «type» := some tyT }
    | none =>
      let subTerms ← branches.mapM (elabJSchema target)
      let t ← buildNelOrList target "anyOf" stx subTerms
      buildObjTerm target { anyOf := some t }
  | ``jschIf =>
    let condT ← elabJSchema target stx[1]
    let thenT ← elabJSchema target stx[3]
    let elseOpt := stx[4]
    let elseT ← if elseOpt.isNone then pure none
      else pure (some (← elabJSchema target elseOpt[1]))
    buildObjTerm target { «if» := some condT, «then» := some thenT, «else» := elseT }
  | ``jschRef =>
    buildObjTerm target { ref := some (← validateRef target stx[1]) }
  | ``jschDynRef =>
    buildObjTerm target { dynamicRef := some (← validateDynRef target stx[1]) }
  | ``jschConst =>
    buildObjTerm target { «const» := some (← elabJVal stx[1]) }
  | ``jschEnum =>
    let vs ← stx[2].getSepArgs.toList.mapM elabJVal
    buildObjTerm target { «enum» := some (← quoteListTerm vs) }
  | ``jschAllOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "allOf" stx elems
    buildObjTerm target { allOf := some t }
  | ``jschAnyOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "anyOf" stx elems
    buildObjTerm target { anyOf := some t }
  | ``jschOneOf =>
    let elems ← stx[2].getSepArgs.toList.mapM (elabJSchema target)
    let t ← buildNelOrList target "oneOf" stx elems
    buildObjTerm target { oneOf := some t }
  | _ => throwErrorAt stx m!"unexpected schema syntax ({stx.getKind})"

end

/-- Resolve target schema dialect from the Lean expected type for `schema%`. -/
private def resolveExpectedTarget (errStx : Syntax) (expectedType? : Option Expr) :
    TermElabM Target := do
  tryPostponeIfNoneOrMVar expectedType?
  match expectedType? with
  | none =>
    throwErrorAt errStx "cannot infer target schema type for 'schema%'; add a type annotation (Draft202012.Schema, V1.Schema, or Jsonschema.Schema) or use 'draft202012%' / 'v1%'"
  | some expectedType =>
    let ty ← Meta.whnf expectedType
    if ty.isMVar then
      throwErrorAt errStx "cannot infer target schema type for 'schema%'; add a type annotation (Draft202012.Schema, V1.Schema, or Jsonschema.Schema) or use 'draft202012%' / 'v1%'"
    else if ty.isConstOf ``Jsonschema.Draft202012.Schema then
      pure .draft202012
    else if ty.isConstOf ``Jsonschema.V1.Schema then
      pure .v1
    else if ty.isConstOf ``Jsonschema.Schema then
      pure .core
    else
      throwErrorAt errStx m!"'schema%' expects target type Draft202012.Schema, V1.Schema, or Jsonschema.Schema, got {ty}"

private def elabForTarget (target : Target) (schStx : Syntax) : TermElabM Expr := do
  let termStx ← elabJSchema target schStx
  elabTerm termStx (some (Lean.mkConst target.constName))

def elabSchema (stx : Syntax) (expectedType? : Option Expr) : TermElabM Expr := do
  let target ← resolveExpectedTarget stx expectedType?
  elabForTarget target stx[1]

def elabDraft202012 (stx : Syntax) : TermElabM Expr :=
  elabForTarget .draft202012 stx[1]

def elabV1 (stx : Syntax) : TermElabM Expr :=
  elabForTarget .v1 stx[1]

end Jsonschema.Macro

/-- Type-directed compile-time JSON Schema literal (`Draft202012.Schema`, `V1.Schema`, or core `Jsonschema.Schema`). -/
syntax (name := schemaLit) "schema% " jschema : term

/-- Compile-time-validated Draft 2020-12 JSON Schema literal (`Draft202012.Schema`). -/
syntax (name := draft202012SchemaLit) "draft202012% " jschema : term

/-- Compile-time-validated JSON Schema v1 literal (`V1.Schema`). -/
syntax (name := v1SchemaLit) "v1% " jschema : term

@[term_elab schemaLit]
def elabSchemaLit : Lean.Elab.Term.TermElab := fun stx expectedType? =>
  Jsonschema.Macro.elabSchema stx expectedType?

@[term_elab draft202012SchemaLit]
def elabDraft202012SchemaLit : Lean.Elab.Term.TermElab := fun stx _ =>
  Jsonschema.Macro.elabDraft202012 stx

@[term_elab v1SchemaLit]
def elabV1SchemaLit : Lean.Elab.Term.TermElab := fun stx _ =>
  Jsonschema.Macro.elabV1 stx
