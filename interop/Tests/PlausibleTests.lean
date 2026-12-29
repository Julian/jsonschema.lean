import JsonschemaInterop.Plausible

/-!
# Executable `Plausible` Property-Based Fuzzing & `hypothesis-jsonschema` Suite (`interop_fuzz`)

Exercises the full `JsonschemaInterop.Plausible` library across five suites (deterministic seed,
shrinking enabled, strict failure on any give-up, constant-output collapse, or counterexample):

1. **Core Data `Arbitrary` & `Shrinkable` Properties** (direct quantification over `Decimal`,
   `PosDecimal`, `Value`, `UriRef`, `JsonPointer`, `RegexPattern`, `TypeConstraint`,
   `UniqueStrings`, `Draft202012Id`, `Draft202012Anchor`, `V1Id`, `V1Anchor`, `V1DynamicRef`)
2. **`hypothesis-jsonschema`-Style Schema-Directed Instance Generation (`fromSchema`, `fromV1Schema`,
   `fromCoreSchema`, `fromSchemaJson`)** — including all adversarial cases:
   - Tight exclusive fractional bounds (`0.01 < x < 0.02`, `0 < x < 0.00001`), fractional &
     combined `allOf` `multipleOf` (`lcm(2, 3) = 6`)
   - Anchored, half-anchored (`^foo` + `minLength: 6`), `^[a-z]+$` + `minLength: 5`, and negated
     character class (`^[^0-9a-z]+$`) regexes
   - `prefixItems` + `contains` (matching index 0!), `contains` + `unevaluatedItems: false`,
     `maxContains: 0`, `uniqueItems`
   - `properties` + `patternProperties` + `required` + `dependentRequired` + `dependentSchemas`
     (adding `required` and forbidding `"bad": false`) + `propertyNames` + `allOf` scoping with
     `additionalProperties: false`
   - Sibling `anyOf` + `oneOf`, `anyOf: [{"not": true}, {"const": 42}]`, untyped
     `{"minimum": 10, "maximum": 5}`, `if`/`then`/`else`
   - Tier-2 `$defs`/`$ref` + JSON Pointer `$ref` (both `fromSchema` and `fromCoreSchema`) +
     external `$ref` via custom `Registry`
   - Tier-3 `unevaluatedProperties: false`, recursive `#` linked list & binary tree, `V1.Schema`
   - Unsatisfiable schemas (`false`, `min > max`, `allOf [int, str]`, `minContains > maxContains`)
3. **Proof-Carrying Generation & Native `Plausible` `subtypeVarTestable`**:
   - Direct `∀ (v : Value), Draft202012.ValidatesClosed s v → P v` and `V1.ValidatesClosed`
   - Direct `fromDraft202012Certified`, `fromV1Certified`, and recursive `fromDraft202012CertifiedRec`
   - Validity-preserving & `multipleOf`-aware shrinking (asserting non-empty valid shrinks)
4. **Full Recursive Valid Schema Generation (`Draft202012.Schema` & `V1.Schema`), Metaschema
   Conformance, Differential Compiler Fuzzing & End-to-End Meta-Property**:
   - Strict round-trip, official Draft 2020-12 & v1 metaschema validation, differential compiler
     agreement, and 240/240 end-to-end meta-property on BOTH Draft 2020-12 and v1!
5. **Structural Shrinker Progress, Minimization & Closedness Preservation**:
   - Strict progress (`Value.structEq`, `Decimal`, `PosDecimal`, `Draft202012.Schema`, `V1.Schema`)
   - Multi-step counterexample minimization via `Testable.checkIO`
   - Every shrink of arbitrary `Draft202012.Schema` / `V1.Schema` stays metaschema-valid and
     free of dangling `$ref`s / unguarded `#` cycles!
-/

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize
open JsonschemaInterop.PlausibleBridge
open Plausible Plausible.Decorations

private def runCheck (name : String) (p : Prop)
    (p' : Decorations.DecorationsOf p := by mk_decorations) [Testable p']
    (cfg : Configuration := { numInst := 150, maxSize := 40, randomSeed := some 20261215, quiet := true }) :
    IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .success _ =>
    IO.println s!"  [PASS] {name}"
    return true
  | .gaveUp n =>
    IO.println s!"  [FAIL] {name}: gave up after {n} discarded inputs"
    return false
  | .failure _ xs n =>
    IO.println s!"  [FAIL] {name}: counterexample found after {n} shrinks: {xs}"
    return false

private def runCheckExpectFail (name : String) (p : Prop)
    (p' : Decorations.DecorationsOf p := by mk_decorations) [Testable p']
    (cfg : Configuration := { numInst := 50, maxSize := 30, randomSeed := some 20261215, quiet := true }) :
    IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .failure _ xs n =>
    IO.println s!"  [PASS] {name} ({n} shrinks → {xs})"
    return true
  | .success _ =>
    IO.println s!"  [FAIL] {name}: unexpectedly passed"
    return false
  | .gaveUp n =>
    IO.println s!"  [FAIL] {name}: gave up after {n} discarded inputs"
    return false

private def okEqBool : Except String Bool → Except String Bool → Bool
  | .ok a, .ok b => a == b
  | _, _ => false

private def isOkTrue : Except String Bool → Bool
  | .ok true => true
  | _ => false

/-- Run a `Gen α` deterministically starting from seed `seed` at size `sz`. -/
private def runGenDet {α : Type} (g : Gen α) (seed sz : Nat) : Except GenError α :=
  match ReaderT.run (StateT.run g ⟨mkStdGen seed⟩) ⟨sz⟩ with
  | .ok (a, _) => .ok a
  | .error e => .error e

mutual
private def equivMutateWF : Value → Value
  | .null => .null
  | .bool b => .bool b
  | .num d => .num ⟨d.mantissa * 10, d.scale + 1⟩
  | .str s => .str s
  | .arr xs => .arr (equivMutateArr xs)
  | .obj fs => .obj (equivMutateObj fs).reverse

private def equivMutateArr : List Value → List Value
  | [] => []
  | v :: vs => equivMutateWF v :: equivMutateArr vs

private def equivMutateObj : List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: rest => (k, equivMutateWF v) :: equivMutateObj rest
end

private def equivMutate (v : Value) : Value :=
  equivMutateWF (Value.ofJson v.toJson)

private def matchStepUnanchored (r : Regex.Compiled) (s : String) : Bool :=
  let chars := s.toList.toArray
  let initCaps : Array (Option (Nat × Nat)) := Array.replicate (r.groupCount + 1) none
  let fuel := (chars.size + r.patSize + 4) * 16 + 256
  if r.anchoredStart then
    !(Regex.matchStep chars fuel r.pattern { pos := 0, captures := initCaps }).isEmpty
  else
    Id.run do
      for start in [:chars.size + 1] do
        if !(Regex.matchStep chars fuel r.pattern { pos := start, captures := initCaps }).isEmpty then
          return true
      return false

/-! ### Suite 1: Core Data `Arbitrary` & `Shrinkable` Properties -/

private def checkCoreDataSuite : IO Bool := do
  IO.println "--- Suite 1: Core Data Arbitrary & Shrinkable ---"
  let r1 ← runCheck "Decimal.normalize preserves beqFast (Arbitrary Decimal incl. k≥19 scaled mantissas)"
    (∀ (d : Decimal), d.normalize.beqFast d = true)
  let r2 ← runCheck "Decimal.beqFast / bleFast / bltFast match exact cross-multiplication"
    (∀ (d1 d2 : Decimal),
      d1.beqFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale = d2.mantissa * Decimal.pow10 d1.scale) ∧
      d1.bleFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale ≤ d2.mantissa * Decimal.pow10 d1.scale) ∧
      d1.bltFast d2 = decide (d1.mantissa * Decimal.pow10 d2.scale < d2.mantissa * Decimal.pow10 d1.scale))
  let r3 ← runCheck "Decimal.isMultipleOfB matches exact divisibility (Arbitrary Decimal & wide-scale PosDecimal)"
    (∀ (d : Decimal) (p : PosDecimal),
      let lhs := d.mantissa * Decimal.pow10 p.val.scale
      let rhs := p.val.mantissa * Decimal.pow10 d.scale
      d.isMultipleOfB p.val = decide (lhs % rhs = 0))
  let r4 ← runCheck "Value.ofJson (v.toJson) eqvB v on Arbitrary recursive/wide Values"
    (∀ (v : Value), (Value.ofJson v.toJson).eqvB v = true)
  let r5 ← runCheck "Value.eqvB holds across key-permuted & decimal-rescaled Values (incl. ≥8-key HashMap)"
    (∀ (v1 v2 : Value),
      let v1' := equivMutate v1
      v1.eqvB v1' = true ∧ v1'.eqvB v1 = true ∧ v1.eqvB v2 = v2.eqvB v1)
  let r6 ← runCheck "Value.ofJson (v.toJson) eqvB v on duplicate-key Values (genValueWithDupKeys)"
    (∀ (seed : Nat),
      (match runGenDet (genValueWithDupKeys 3) (seed + 17) 25 with
      | .ok v => (Value.ofJson v.toJson).eqvB v
      | .error _ => false) = true)
  let r7 ← runCheck "Url.RFC3986.stripFragment idempotent (Arbitrary UriRef incl. queries & fragments)"
    (∀ (u : UriRef), Url.RFC3986.stripFragment (Url.RFC3986.stripFragment u.raw) = Url.RFC3986.stripFragment u.raw)
  let r8 ← runCheck "JsonPointer.parse (p.toString) round-trip (Arbitrary JsonPointer)"
    (∀ (p : JsonPointer),
      (match JsonPointer.parse p.toString with | .ok q => q == p | .error _ => false) = true)
  let r9 ← runCheck "Regex Thompson NFA agrees with matchStep on Arbitrary RegexPattern × random & witness strings"
    (∀ (rp : RegexPattern) (s : String),
      let witnessOk :=
        match runGenDet (genStringForRegex rp.compiled) (s.length * 97 + 13) 20 with
        | .ok w => Regex.isMatch rp.compiled w && matchStepUnanchored rp.compiled w
        | .error _ => true
      (Regex.isMatch rp.compiled s == matchStepUnanchored rp.compiled s && witnessOk) = true)
  let r10 ← runCheck "Dialect identifier wrappers (Draft202012Id/Anchor, V1Id/Anchor/DynamicRef) round-trip cleanly"
    (∀ (id1 : Draft202012Id) (a1 : Draft202012Anchor) (id2 : V1Id) (a2 : V1Anchor) (tc : TypeConstraint) (u : UniqueStrings),
      ((match Draft202012Id.parse id1.raw with | .ok _ => true | .error _ => false) &&
       (match Draft202012Anchor.parse a1.name with | .ok _ => true | .error _ => false) &&
       (match V1Id.parse id2.raw with | .ok _ => true | .error _ => false) &&
       (match V1Anchor.parse a2.name with | .ok _ => true | .error _ => false) &&
       !tc.toList.isEmpty && allDistinct u.items) = true)
  return r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10

/-! ### Suite 2: `hypothesis-jsonschema`-Style Schema-Directed Instance Generation -/

private def checkFromDraft202012Schema (label : String) (s : Draft202012.Schema)
    (samples : Nat := 40) (minDistinct : Nat := 2)
    (reg : Registry := Draft202012.defaultRegistry) (seedBase : Nat := 1000) : IO Bool := do
  let cv := Draft202012.compile s reg
  let val := Draft202012.validator s reg
  let mut failures := 0
  let mut distinct : List Value := []
  for i in [:samples] do
    let sz := 5 + (i % 35)
    match runGenDet (fromSchema s reg) (seedBase + i * 7919) sz with
    | .ok v =>
      if !isOkTrue (cv.isValid v) || !isOkTrue (val.isValid v) then
        failures := failures + 1
      if !(distinct.any (v.eqvB ·)) then
        distinct := v :: distinct
    | .error _ =>
      failures := failures + 1
  if failures == 0 && distinct.length ≥ minDistinct then
    IO.println s!"  [PASS] fromSchema [{label}]: {samples}/{samples} valid ({distinct.length} distinct)"
    return true
  else
    IO.println s!"  [FAIL] fromSchema [{label}]: {failures}/{samples} failed, {distinct.length} distinct (min {minDistinct})"
    return false

private def checkFromV1Schema (label : String) (s : V1.Schema)
    (samples : Nat := 40) (minDistinct : Nat := 2) (seedBase : Nat := 5000) : IO Bool := do
  let cv := V1.compile s
  let val := V1.validator s
  let mut failures := 0
  let mut distinct : List Value := []
  for i in [:samples] do
    let sz := 5 + (i % 35)
    match runGenDet (fromV1Schema s) (seedBase + i * 7919) sz with
    | .ok v =>
      if !isOkTrue (cv.isValid v) || !isOkTrue (val.isValid v) then
        failures := failures + 1
      if !(distinct.any (v.eqvB ·)) then
        distinct := v :: distinct
    | .error _ =>
      failures := failures + 1
  if failures == 0 && distinct.length ≥ minDistinct then
    IO.println s!"  [PASS] fromV1Schema [{label}]: {samples}/{samples} valid ({distinct.length} distinct)"
    return true
  else
    IO.println s!"  [FAIL] fromV1Schema [{label}]: {failures}/{samples} failed, {distinct.length} distinct"
    return false

private def checkUnsatisfiableRejects (label : String) (s : Draft202012.Schema) : IO Bool := do
  let mut unexpected := 0
  for i in [:15] do
    match runGenDet (fromSchema s (maxAttempts := 6)) (9000 + i * 97) 20 with
    | .ok _ => unexpected := unexpected + 1
    | .error _ => pure ()
  if unexpected == 0 then
    IO.println s!"  [PASS] fromSchema unsatisfiable [{label}]: cleanly rejected 15/15"
    return true
  else
    IO.println s!"  [FAIL] fromSchema unsatisfiable [{label}]: unexpectedly produced {unexpected} values"
    return false

private def checkSchemaDirectedSuite : IO Bool := do
  IO.println "--- Suite 2: hypothesis-jsonschema Schema-Directed Instance Generation ---"
  -- A1: Tight exclusive fractional bounds (`0.01 < x < 0.02` & `0 < x < 0.00001`)
  let sTightFrac1 : Draft202012.Schema := .obj {
    «type» := some (.single .number)
    exclusiveMinimum := some ⟨1, 2⟩
    exclusiveMaximum := some ⟨2, 2⟩
  }
  let sTightFrac2 : Draft202012.Schema := .obj {
    «type» := some (.single .number)
    exclusiveMinimum := some (Decimal.ofInt 0)
    exclusiveMaximum := some ⟨1, 5⟩
  }
  -- A2: Fractional multipleOf 0.25 + combined `allOf` multipleOf (2 & 3 => multiples of 6)
  let sFracNum : Draft202012.Schema := .obj {
    «type» := some (.single .number)
    minimum := some (Decimal.ofInt (-10))
    exclusiveMaximum := some (Decimal.ofInt 25)
    multipleOf := some ⟨⟨25, 2⟩, by decide⟩
  }
  let sLcmMult : Draft202012.Schema := .obj {
    «type» := some (.single .integer)
    minimum := some (Decimal.ofInt 1)
    maximum := some (Decimal.ofInt 60)
    allOf := some ⟨.obj { multipleOf := some (PosDecimal.ofNat 2) },
                   [.obj { multipleOf := some (PosDecimal.ofNat 3) }]⟩
  }
  -- B: Regex + minLength/maxLength (anchored `^[a-z]+$`+minLen 5, half-anchored `^foo`+minLen 6, negated class)
  let sRegex1 : Draft202012.Schema := .obj {
    «type» := some (.single .string)
    pattern := some (RegexPattern.ofValid "^[a-z]+$")
    minLength := some 5
    maxLength := some 10
  }
  let sRegex2 : Draft202012.Schema := .obj {
    «type» := some (.single .string)
    pattern := some (RegexPattern.ofValid "^foo")
    minLength := some 6
    maxLength := some 10
  }
  let sRegex3 : Draft202012.Schema := .obj {
    «type» := some (.single .string)
    pattern := some (RegexPattern.ofValid "^[^0-9a-z]+$")
    minLength := some 2
    maxLength := some 5
  }
  -- C: Array prefixItems + contains at index 0 + uniqueItems + contains/unevaluatedItems: false + maxContains: 0
  let sArrPrefixContains : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    prefixItems := some ⟨.obj { «type» := some (.single .string), minLength := some 1 },
                         [.obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) }]⟩
    contains := some (.obj { «type» := some (.single .string) })
    minItems := some 2
    maxItems := some 2
  }
  let sArrContainsUneval : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    contains := some (.obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 1) })
    unevaluatedItems := some (.bool false)
    minItems := some 2
    maxItems := some 4
  }
  let sArrMaxContains0 : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    contains := some (.obj { «type» := some (.single .integer) })
    minContains := some 0
    maxContains := some 0
    minItems := some 1
    maxItems := some 3
  }
  let sArrUnique : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    items := some (.obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0), maximum := some (Decimal.ofInt 50) })
    minItems := some 3
    maxItems := some 5
    uniqueItems := some true
  }
  -- D: Rich object with `properties`, multiple `patternProperties`, `propertyNames`, `dependentRequired`,
  -- `dependentSchemas` (adding `required` AND forbidding `"bad": false`), and `allOf` + `additionalProperties: false`
  let sObject : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    properties := some [
      ("id", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 1) }),
      ("name", .obj { «type» := some (.single .string), minLength := some 2, maxLength := some 10 }),
      ("bad", .obj { «type» := some (.single .string) }),
      ("trigger", .obj { «type» := some (.single .boolean) })
    ]
    patternProperties := some [
      (RegexPattern.ofValid "^x_[a-z]{1,2}$", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) }),
      (RegexPattern.ofValid "^y_[0-9]{1,2}$", .obj { «type» := some (.single .string), minLength := some 1 })
    ]
    propertyNames := some (.obj { minLength := some 2, maxLength := some 10 })
    required := some ⟨["id"], by decide⟩
    dependentRequired := some [("trigger", ⟨["name"], by decide⟩)]
    dependentSchemas := some [
      ("bad", .bool false),
      ("trigger", .obj { required := some ⟨["name"], by decide⟩ })
    ]
    additionalProperties := some (.bool false)
    minProperties := some 2
    maxProperties := some 5
  }
  let sAllOfAddlScope : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    allOf := some ⟨.obj { properties := some [("a", .obj { «type» := some (.single .integer) })], additionalProperties := some (.bool false) },
                   [.obj { properties := some [("b", .obj { «type» := some (.single .string) })] }]⟩
  }
  -- E: Sibling `anyOf` + `oneOf`, `anyOf: [{"not": true}, {"const": 42}]`, untyped `{"minimum": 10, "maximum": 5}`
  let sSiblingBranch : Draft202012.Schema := .obj {
    anyOf := some ⟨.obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) },
                   [.obj { «type» := some (.single .string), minLength := some 2 }]⟩
    oneOf := some ⟨.obj { «type» := some (.single .integer), maximum := some (Decimal.ofInt 100) },
                   [.obj { «type» := some (.single .string), maxLength := some 8 }]⟩
  }
  let sNotBacktrack : Draft202012.Schema := .obj {
    anyOf := some ⟨.obj { «not» := some (.bool true) },
                   [.obj { «const» := some (.num (Decimal.ofInt 42)) }]⟩
  }
  let sUntypedImpossibleBounds : Draft202012.Schema := .obj {
    minimum := some (Decimal.ofInt 10)
    maximum := some (Decimal.ofInt 5)
  }
  -- F: Tier-2 `$defs`, JSON Pointer `$ref`, external `$ref` via custom `Registry`
  let sDefs : Draft202012.Schema := .obj {
    defs := some [
      ("posInt", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 1), maximum := some (Decimal.ofInt 100) }),
      ("tag", .obj { «type» := some (.single .string), pattern := some (RegexPattern.ofValid "^[a-z]{3}$") })
    ]
    «type» := some (.single .object)
    properties := some [
      ("count", .obj { ref := some ⟨"#/$defs/posInt"⟩ }),
      ("label", .obj { ref := some ⟨"#/$defs/tag"⟩ }),
      ("backup", .obj { ref := some ⟨"#/properties/label"⟩ })
    ]
    required := some ⟨["count", "label"], by decide⟩
    additionalProperties := some (.bool false)
  }
  let extSchemaVal : Value := .obj [
    ("$defs", .obj [
      ("inner", .obj [
        ("type", .str "integer"),
        ("minimum", .num (Decimal.ofInt 100)),
        ("maximum", .num (Decimal.ofInt 120))
      ])
    ]),
    ("type", .str "object"),
    ("properties", .obj [
      ("innerVal", .obj [("$ref", .str "#/$defs/inner")])
    ]),
    ("required", .arr [.str "innerVal"]),
    ("additionalProperties", .bool false)
  ]
  let extReg := Draft202012.defaultRegistry.withResource "https://example.com/ext.json" Specification.draft202012 extSchemaVal
  let sExtRef : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    properties := some [("x", .obj { ref := some ⟨"https://example.com/ext.json"⟩ })]
    required := some ⟨["x"], by decide⟩
    additionalProperties := some (.bool false)
  }
  -- Second-pass adversarial regression schemas (Findings #1-#6 & #11):
  -- #1: Deep `$ref` chain inside `not` (must NOT falsely mark as impossible `not`!)
  let sDeepRefNot : Draft202012.Schema := .obj {
    defs := some [
      ("a", .obj { ref := some ⟨"#/$defs/b"⟩ }),
      ("b", .obj { ref := some ⟨"#/$defs/c"⟩ }),
      ("c", .obj { ref := some ⟨"#/$defs/d"⟩ }),
      ("d", .obj { ref := some ⟨"#/$defs/e"⟩ }),
      ("e", .obj { «type» := some (.single .integer) })
    ]
    «not» := some (.obj { ref := some ⟨"#/$defs/a"⟩ })
  }
  -- #2: `allOf` with `patternProperties` + sibling `additionalProperties: false`
  let sPatAddlScope : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    allOf := some ⟨
      .obj { patternProperties := some [(RegexPattern.ofValid "^x_", .obj { «type» := some (.single .integer) })] },
      [.obj { properties := some [("a", .obj { «type» := some (.single .string) })], additionalProperties := some (.bool false) }]
    ⟩
  }
  -- #3a: `anyOf` with `{ type: null, not: { const: null } }` backtracking cleanly to `{ const: 42 }`
  let sNullNotBacktrack : Draft202012.Schema := .obj {
    anyOf := some ⟨
      .obj { «type» := some (.single .null), «not» := some (.obj { «const» := some .null }) },
      [.obj { «const» := some (.num (Decimal.ofInt 42)) }]
    ⟩
  }
  -- #3b: `oneOf: [{ type: integer }, { type: number }]` (requires non-integer numbers like `1.5`!)
  let sOneOfIntNum : Draft202012.Schema := .obj {
    oneOf := some ⟨.obj { «type» := some (.single .integer) },
                   [.obj { «type» := some (.single .number) }]⟩
  }
  -- #4a: `availProp` starvation (`dependentRequired` pushes `"a"` over `maxProperties: 2`)
  let sAvailPropStarve : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    properties := some [("a", .obj { «type» := some (.single .integer) })]
    dependentRequired := some [("a", ⟨["x", "y", "z"], by decide⟩)]
    minProperties := some 1
    maxProperties := some 2
  }
  -- #4b: `validPatProps` starvation (single-match regex `^x_$` with `minProperties: 2`)
  let sPatPropStarve : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    patternProperties := some [(RegexPattern.ofValid "^x_$", .obj { «type» := some (.single .integer) })]
    minProperties := some 2
  }
  -- #5: `dependentSchemas` with combinator `anyOf` + `not: true` forbidden key
  let sDepSchemaComb : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    required := some ⟨["a"], by decide⟩
    dependentSchemas := some [
      ("a", .obj {
        anyOf := some ⟨.obj { required := some ⟨["b"], by decide⟩ },
                       [.obj { required := some ⟨["c"], by decide⟩ }]⟩
      }),
      ("bad", .obj { «not» := some (.bool true) })
    ]
  }
  -- #6a: 4 incompatible `prefixItems` + `contains: integer`
  let sPrefix4Contains : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    prefixItems := some ⟨
      .obj { «type» := some (.single .string) },
      [.obj { «type» := some (.single .string) },
       .obj { «type» := some (.single .string) },
       .obj { «type» := some (.single .string) }]
    ⟩
    contains := some (.obj { «type» := some (.single .integer) })
  }
  -- #6b: `minContains: 1, maxContains: 1` with `minItems: 3` (non-contains slots must avoid `contains`!)
  let sExact1Contains : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    contains := some (.obj { «type» := some (.single .integer) })
    minContains := some 1
    maxContains := some 1
    minItems := some 3
    maxItems := some 4
  }
  -- #11: Mixed-anchor alternation `^a|b$` + `minLength: 4`
  let sMixedAnchor : Draft202012.Schema := .obj {
    «type» := some (.single .string)
    pattern := some (RegexPattern.ofValid "^a|b$")
    minLength := some 4
    maxLength := some 6
  }
  -- G & H: Tier-3 `unevaluatedProperties`, recursive `#` linked list & binary tree, V1 schema
  let sUneval : Draft202012.Schema := .obj {
    defs := some [
      ("base", .obj {
        properties := some [("a", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0) })]
        required := some ⟨["a"], by decide⟩
      })
    ]
    «type» := some (.single .object)
    allOf := some ⟨.obj { ref := some ⟨"#/$defs/base"⟩ },
                   [.obj { properties := some [("b", .obj { «type» := some (.single .string), minLength := some 1 })] }]⟩
    unevaluatedProperties := some (.bool false)
  }
  let sTree : Draft202012.Schema := .obj {
    «type» := some (.single .object)
    properties := some [
      ("val", .obj { «type» := some (.single .string), minLength := some 1, maxLength := some 4 }),
      ("left", .obj { ref := some ⟨"#"⟩ }),
      ("right", .obj { ref := some ⟨"#"⟩ })
    ]
    required := some ⟨["val"], by decide⟩
    additionalProperties := some (.bool false)
  }
  let sV1 : V1.Schema := .obj {
    defs := some [("pos", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 1) })]
    «type» := some (.single .array)
    prefixItems := some ⟨.obj { ref := some ⟨"#/$defs/pos"⟩ }, []⟩
    unevaluatedItems := some (.obj { «type» := some (.single .string), minLength := some 1 })
    minItems := some 1
    maxItems := some 4
  }
  -- Unsatisfiable schemas
  let sUnsat1 : Draft202012.Schema := .bool false
  let sUnsat2 : Draft202012.Schema := .obj {
    «type» := some (.single .integer)
    minimum := some (Decimal.ofInt 10)
    maximum := some (Decimal.ofInt 5)
  }
  let sUnsat3 : Draft202012.Schema := .obj {
    «type» := some (.single .array)
    contains := some (.obj { «type» := some (.single .integer) })
    minContains := some 3
    maxContains := some 1
  }

  let c1 ← checkFromDraft202012Schema "tight excl fractional (0.01, 0.02)" sTightFrac1
  let c2 ← checkFromDraft202012Schema "tight excl fractional (0, 0.00001)" sTightFrac2
  let c3 ← checkFromDraft202012Schema "fractional multipleOf 0.25 + excl max" sFracNum
  let c4 ← checkFromDraft202012Schema "allOf multipleOf 2 & 3 (LCM 6)" sLcmMult
  let c5 ← checkFromDraft202012Schema "regex ^[a-z]+$ + minLength 5" sRegex1
  let c6 ← checkFromDraft202012Schema "regex ^foo + minLength 6 (right-pad)" sRegex2
  let c7 ← checkFromDraft202012Schema "regex ^[^0-9a-z]+$ (negated class)" sRegex3
  let c8 ← checkFromDraft202012Schema "prefixItems [str, int] + contains str" sArrPrefixContains
  let c9 ← checkFromDraft202012Schema "contains int + unevaluatedItems: false" sArrContainsUneval
  let c10 ← checkFromDraft202012Schema "contains int + maxContains: 0" sArrMaxContains0
  let c11 ← checkFromDraft202012Schema "array uniqueItems: true" sArrUnique
  let c12 ← checkFromDraft202012Schema "object patProps/propNames/depSchemas(false)" sObject
  let c13 ← checkFromDraft202012Schema "allOf additionalProperties: false scoping" sAllOfAddlScope
  let c14 ← checkFromDraft202012Schema "sibling anyOf + oneOf" sSiblingBranch
  let c15 ← checkFromDraft202012Schema "anyOf [{not: true}, {const: 42}]" sNotBacktrack 40 1
  let c16 ← checkFromDraft202012Schema "untyped {min: 10, max: 5} -> non-numbers" sUntypedImpossibleBounds
  let c17 ← checkFromDraft202012Schema "Tier-2 $defs + pointer $ref" sDefs
  let c18 ← checkFromDraft202012Schema "external $ref with nested #/$defs/inner" sExtRef 40 2 extReg
  let c19 ← checkFromDraft202012Schema "Tier-3 unevaluatedProperties + allOf" sUneval
  let c20 ← checkFromDraft202012Schema "Tier-3 recursive # binary tree" sTree
  let c21 ← checkFromV1Schema "V1 prefixItems + unevaluatedItems + $defs" sV1
  let c22 ← checkUnsatisfiableRejects "false" sUnsat1
  let c23 ← checkUnsatisfiableRejects "integer min 10 > max 5" sUnsat2
  let c24 ← checkUnsatisfiableRejects "minContains 3 > maxContains 1" sUnsat3
  let c25 ← checkFromDraft202012Schema "deep $ref chain inside not" sDeepRefNot
  let c26 ← checkFromDraft202012Schema "allOf patternProperties + sibling addlProps: false" sPatAddlScope
  let c27 ← checkFromDraft202012Schema "anyOf [{type: null, not: {const: null}}, {const: 42}]" sNullNotBacktrack 40 1
  let c28 ← checkFromDraft202012Schema "oneOf [integer, number] (non-integer exclusivity)" sOneOfIntNum
  let c29 ← checkFromDraft202012Schema "availProp dependentRequired/maxProperties non-starving" sAvailPropStarve
  let c30 ← checkFromDraft202012Schema "patternProperties ^x_$ + minProperties 2 non-starving" sPatPropStarve
  let c31 ← checkFromDraft202012Schema "dependentSchemas with anyOf + not: true" sDepSchemaComb
  let c32 ← checkFromDraft202012Schema "4 incompatible prefixItems + contains integer" sPrefix4Contains
  let c33 ← checkFromDraft202012Schema "minContains 1, maxContains 1 + minItems 3" sExact1Contains
  let c34 ← checkFromDraft202012Schema "mixed-anchor ^a|b$ + minLength 4" sMixedAnchor

  -- Also exercise `fromCoreSchema` (with JSON Pointer `#/properties/label`) and `fromSchemaJson`!
  let coreVal := validatorFromCoreSchema sDefs.toCore
  let mut coreOk := true
  for i in [:20] do
    match runGenDet (fromCoreSchema sDefs.toCore) (7000 + i * 37) 20 with
    | .ok v => if !isOkTrue (coreVal.isValid v) then coreOk := false
    | .error _ => coreOk := false
  if coreOk then IO.println "  [PASS] fromCoreSchema (with JSON Pointer #/properties/label): 20/20 valid"
  else IO.println "  [FAIL] fromCoreSchema"

  let cvDefs := Draft202012.compile sDefs
  let mut jsonOk := true
  for i in [:20] do
    match runGenDet (fromSchemaJson sDefs) (8000 + i * 41) 20 with
    | .ok j => if !isOkTrue (cvDefs.isValidJson j) then jsonOk := false
    | .error _ => jsonOk := false
  if jsonOk then IO.println "  [PASS] fromSchemaJson: 20/20 valid Lean.Json"
  else IO.println "  [FAIL] fromSchemaJson"

  return c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10 && c11 && c12 &&
         c13 && c14 && c15 && c16 && c17 && c18 && c19 && c20 && c21 && c22 && c23 && c24 &&
         c25 && c26 && c27 && c28 && c29 && c30 && c31 && c32 && c33 && c34 &&
         coreOk && jsonOk

/-! ### Suite 3: Proof-Carrying Generation, `subtypeVarTestable` & Recursive Certification -/

private def userRecordSchema : Draft202012.Schema := .obj {
  «type» := some (.single .object)
  properties := some [
    ("name", .obj { «type» := some (.single .string), minLength := some 2, maxLength := some 12 }),
    ("age", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0), maximum := some (Decimal.ofInt 120) })
  ]
  required := some ⟨["name", "age"], by decide⟩
  additionalProperties := some (.bool false)
}

private instance instHasGuardedUserRecord :
    HasGuarded Registry.empty Draft202012.defaultCtx userRecordSchema.toCore :=
  ⟨by jsonschema_wf⟩

private def mult7V1Schema : V1.Schema := .obj {
  «type» := some (.single .integer)
  minimum := some (Decimal.ofInt 7)
  maximum := some (Decimal.ofInt 210)
  multipleOf := some (PosDecimal.ofNat 7)
}

private instance instHasGuardedMult7V1 :
    HasGuarded Registry.empty V1.defaultCtx mult7V1Schema.toCore :=
  ⟨by jsonschema_wf⟩

private def recListSchema : Draft202012.Schema := .obj {
  «type» := some (.single .object)
  properties := some [
    ("head", .obj { «type» := some (.single .integer), minimum := some (Decimal.ofInt 0), maximum := some (Decimal.ofInt 99) }),
    ("tail", .obj { ref := some ⟨"#"⟩ })
  ]
  required := some ⟨["head"], by decide⟩
  additionalProperties := some (.bool false)
}

private def checkProofCarryingSuite : IO Bool := do
  IO.println "--- Suite 3: Proof-Carrying Generation & subtypeVarTestable ---"
  -- Directly uses Plausible's `subtypeVarTestable` via `instSampleableExtDraft202012ValidatesClosed`!
  let r1 ← runCheck "subtypeVarTestable: ∀ v, Draft202012.ValidatesClosed userRecordSchema v → exact 2 fields + valid age"
    (∀ (v : Value), Draft202012.ValidatesClosed userRecordSchema v →
      (match v with
      | .obj fs =>
        fs.length == 2 &&
        (match fs.find? (·.1 == "name") with
        | some (_, .str s) => decide (2 ≤ s.length ∧ s.length ≤ 12)
        | _ => false) &&
        (match fs.find? (·.1 == "age") with
        | some (_, .num d) =>
          d.isIntegerB && (Decimal.ofInt 0).bleFast d && d.bleFast (Decimal.ofInt 120)
        | _ => false)
      | _ => false) = true)
    (cfg := { numInst := 80, maxSize := 30, randomSeed := some 20261215, quiet := true })
  -- Directly uses Plausible's `subtypeVarTestable` via `instSampleableExtV1ValidatesClosed`!
  let r2 ← runCheck "subtypeVarTestable: ∀ v, V1.ValidatesClosed mult7V1Schema v → multiple of 7 in [7, 210]"
    (∀ (v : Value), V1.ValidatesClosed mult7V1Schema v →
      (match v with
      | .num d =>
        d.isIntegerB && d.isMultipleOfB (Decimal.ofInt 7) &&
        (Decimal.ofInt 7).bleFast d && d.bleFast (Decimal.ofInt 210)
      | _ => false) = true)
    (cfg := { numInst := 80, maxSize := 30, randomSeed := some 20261215, quiet := true })
  -- Direct certified generation + direct Shrinkable (NO cast!) + assert `shrinkSeen > 0`
  let mut certOk := true
  let mut shrinkSeen := 0
  for i in [:25] do
    match runGenDet (fromDraft202012Certified userRecordSchema (by jsonschema_wf)) (3000 + i * 31) 20 with
    | .ok vi =>
      let shrinks := Shrinkable.shrink vi
      shrinkSeen := shrinkSeen + shrinks.length
      if shrinks.any (fun s => Value.structEq s.val vi.val) then
        certOk := false
    | .error _ =>
      certOk := false
  certOk := certOk && shrinkSeen > 0
  if certOk then
    IO.println s!"  [PASS] fromDraft202012Certified + validity-preserving shrinker (25/25 certified, {shrinkSeen} valid shrinks)"
  else
    IO.println s!"  [FAIL] fromDraft202012Certified + validity-preserving shrinker (shrinkSeen={shrinkSeen})"
  -- `fromV1Certified` + `multipleOf: 7` schema-aware shrinking (21 -> 14!)
  let mut v1CertOk := true
  let mut v1ShrinkSeen := 0
  for i in [:20] do
    match runGenDet (fromV1Certified mult7V1Schema (by jsonschema_wf)) (3500 + i * 29) 20 with
    | .ok vi =>
      let shrinks := Shrinkable.shrink vi
      v1ShrinkSeen := v1ShrinkSeen + shrinks.length
    | .error _ =>
      v1CertOk := false
  v1CertOk := v1CertOk && v1ShrinkSeen > 0
  if v1CertOk then
    IO.println s!"  [PASS] fromV1Certified + multipleOf-aware shrinker (20/20 certified, {v1ShrinkSeen} valid shrinks)"
  else
    IO.println "  [FAIL] fromV1Certified + multipleOf-aware shrinker"
  -- Guarded recursive `#` certified generation via `fromDraft202012CertifiedRec`!
  let mut recOk := true
  for i in [:20] do
    match runGenDet (fromDraft202012CertifiedRec recListSchema "" (by jsonschema_wf)) (3900 + i * 43) 20 with
    | .ok _ => pure ()
    | .error _ => recOk := false
  if recOk then
    IO.println "  [PASS] fromDraft202012CertifiedRec on recursive # linked list (20/20 kernel-certified)"
  else
    IO.println "  [FAIL] fromDraft202012CertifiedRec"
  return r1 && r2 && certOk && v1CertOk && recOk

/-! ### Suite 4: Full Recursive Valid Schema Generation, Metaschema Validation & End-to-End Meta-Property -/

private def checkValidSchemasAndMetaSuite : IO Bool := do
  IO.println "--- Suite 4: Recursive Valid Schemas, Metaschemas & End-to-End Meta-Property ---"
  let meta2020 := Draft202012.compile (.obj { ref := some ⟨Dialect.draft202012Uri⟩ })
  let metaV1 := V1.compile (.obj { ref := some ⟨Dialect.v1Uri⟩ })
  let r1 ← runCheck "Draft202012.Schema (Arbitrary recursive): strict round-trip fromValue s.toValue == .ok s"
    (∀ (s : Draft202012.Schema),
      (match Draft202012.fromValue s.toValue with | .ok s' => s' == s | .error _ => false) = true)
  let r2 ← runCheck "V1.Schema (Arbitrary recursive): strict round-trip fromValue s.toValue == .ok s"
    (∀ (s : V1.Schema),
      (match V1.fromValue s.toValue with | .ok s' => s' == s | .error _ => false) = true)
  let r3 ← runCheck "Draft202012.Schema (Arbitrary recursive): EVERY generated schema passes official Draft 2020-12 metaschema!"
    (∀ (s : Draft202012.Schema), isOkTrue (meta2020.isValid s.toValue) = true)
    (cfg := { numInst := 80, maxSize := 30, randomSeed := some 20261215, quiet := true })
  let r4 ← runCheck "V1.Schema (Arbitrary recursive): EVERY generated schema passes official v1 metaschema!"
    (∀ (s : V1.Schema), isOkTrue (metaV1.isValid s.toValue) = true)
    (cfg := { numInst := 80, maxSize := 30, randomSeed := some 20261215, quiet := true })
  let r5 ← runCheck "Draft202012 (Arbitrary Schema × Value): compile, simplify, isValidJson agree with Validator"
    (∀ (s : Draft202012.Schema) (v : Value),
      let dVal := Draft202012.validator s
      let dComp := Draft202012.compile s
      let dSimp := Draft202012.compile (Draft202012.simplify s)
      let vw := Value.ofJson v.toJson
      (okEqBool (dVal.isValid vw) (dComp.isValid vw) &&
       okEqBool (dComp.isValid vw) (dSimp.isValid vw) &&
       okEqBool (dComp.isValidJson vw.toJson) (dComp.isValid vw)) = true)
    (cfg := { numInst := 120, maxSize := 30, randomSeed := some 20261215, quiet := true })
  let r6 ← runCheck "V1 (Arbitrary Schema × Value): compile, simplify, isValidJson agree with Validator"
    (∀ (s : V1.Schema) (v : Value),
      let v1Val := V1.validator s
      let v1Comp := V1.compile s
      let v1Simp := V1.compile (V1.simplify s)
      let vw := Value.ofJson v.toJson
      (okEqBool (v1Val.isValid vw) (v1Comp.isValid vw) &&
       okEqBool (v1Comp.isValid vw) (v1Simp.isValid vw) &&
       okEqBool (v1Comp.isValidJson vw.toJson) (v1Comp.isValid vw)) = true)
    (cfg := { numInst := 120, maxSize := 30, randomSeed := some 20261215, quiet := true })
  -- End-to-end `hypothesis-jsonschema` meta-property (Draft 2020-12 & v1)
  let mut meta2020Fail := 0
  let mut meta2020Total := 0
  for i in [:80] do
    match runGenDet genSatisfiableDraft202012Schema (10000 + i * 101) (10 + i % 25) with
    | .error _ => meta2020Fail := meta2020Fail + 1
    | .ok s =>
      let cv := Draft202012.compile s
      let val := Draft202012.validator s
      for j in [:3] do
        meta2020Total := meta2020Total + 1
        match runGenDet (fromSchema s) (20000 + i * 313 + j * 17) 20 with
        | .ok v =>
          if !isOkTrue (cv.isValid v) || !isOkTrue (val.isValid v) then
            meta2020Fail := meta2020Fail + 1
        | .error e =>
          if meta2020Fail < 3 then
            IO.println s!"    [DEBUG 2020-12] schema={s.toJson.compress} err={repr e}"
          meta2020Fail := meta2020Fail + 1
  let r7 := meta2020Fail == 0
  if r7 then
    IO.println s!"  [PASS] End-to-end Draft 2020-12 meta-property: {meta2020Total}/{meta2020Total} synthesized instances valid across 80 random recursive schemas"
  else
    IO.println s!"  [FAIL] End-to-end Draft 2020-12 meta-property: {meta2020Fail}/{meta2020Total} failures"

  let mut metaV1Fail := 0
  let mut metaV1Total := 0
  for i in [:80] do
    match runGenDet genSatisfiableV1Schema (30000 + i * 103) (10 + i % 25) with
    | .error _ => metaV1Fail := metaV1Fail + 1
    | .ok s =>
      let cv := V1.compile s
      let val := V1.validator s
      for j in [:3] do
        metaV1Total := metaV1Total + 1
        match runGenDet (fromV1Schema s) (40000 + i * 317 + j * 19) 20 with
        | .ok v =>
          if !isOkTrue (cv.isValid v) || !isOkTrue (val.isValid v) then
            metaV1Fail := metaV1Fail + 1
        | .error e =>
          if metaV1Fail < 3 then
            IO.println s!"    [DEBUG V1] schema={s.toJson.compress} err={repr e}"
          metaV1Fail := metaV1Fail + 1
  let r8 := metaV1Fail == 0
  if r8 then
    IO.println s!"  [PASS] End-to-end JSON Schema v1 meta-property: {metaV1Total}/{metaV1Total} synthesized instances valid across 80 random recursive schemas"
  else
    IO.println s!"  [FAIL] End-to-end JSON Schema v1 meta-property: {metaV1Fail}/{metaV1Total} failures"
  return r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8

/-! ### Suite 5: Structural Shrinker Strict Progress, Multi-Step Minimization & Closedness -/

mutual
/-- Statically verify that EVERY `$ref` anywhere in a core `Schema` (including inside `properties`,
`items`, and `$defs`) resolves cleanly in `val.registry` (and that root itself is not an unguarded
`{"$ref": "#"}`). -/
private def allRefsResolve (val : Validator) (atRoot : Bool) : Schema → Bool
  | .bool _ => true
  | .obj o => allObjRefsResolve val atRoot o

private def allObjRefsResolve (val : Validator) (atRoot : Bool) : SchemaObj → Bool
  | { ref, dynamicRef, defs, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    let okRef := match ref with
      | none => true
      | some r =>
        !(atRoot && r == "#") &&
        (val.registry.resolveRef val.rootCtx.dynamicScope val.rootCtx.spec.dialect r).isSome
    let okDyn := match dynamicRef with
      | none => true
      | some dr =>
        (val.registry.resolveDynamicRef val.rootCtx.dynamicScope val.rootCtx.spec.dialect dr).isSome
    okRef && okDyn &&
    allAssocRefsResolve val defs &&
    allOptListRefsResolve val allOf &&
    allOptListRefsResolve val anyOf &&
    allOptListRefsResolve val oneOf &&
    allOptRefsResolve val «not» &&
    allOptRefsResolve val «if» &&
    allOptRefsResolve val «then» &&
    allOptRefsResolve val «else» &&
    allOptAssocRefsResolve val dependentSchemas &&
    allOptListRefsResolve val prefixItems &&
    allOptRefsResolve val items &&
    allOptRefsResolve val contains &&
    allOptAssocRefsResolve val properties &&
    allOptAssocRefsResolve val patternProperties &&
    allOptRefsResolve val additionalProperties &&
    allOptRefsResolve val propertyNames &&
    allOptRefsResolve val unevaluatedItems &&
    allOptRefsResolve val unevaluatedProperties

private def allOptRefsResolve (val : Validator) : Option Schema → Bool
  | none => true
  | some s => allRefsResolve val false s

private def allListRefsResolve (val : Validator) : List Schema → Bool
  | [] => true
  | s :: rest => allRefsResolve val false s && allListRefsResolve val rest

private def allOptListRefsResolve (val : Validator) : Option (List Schema) → Bool
  | none => true
  | some ss => allListRefsResolve val ss

private def allAssocRefsResolve (val : Validator) : List (String × Schema) → Bool
  | [] => true
  | (_, s) :: rest => allRefsResolve val false s && allAssocRefsResolve val rest

private def allOptAssocRefsResolve (val : Validator) : Option (List (String × Schema)) → Bool
  | none => true
  | some ps => allAssocRefsResolve val ps
end

private def checkShrinkerSuite : IO Bool := do
  IO.println "--- Suite 5: Structural Shrinker Progress, Minimization & Closedness ---"
  let meta2020 := Draft202012.compile (.obj { ref := some ⟨Dialect.draft202012Uri⟩ })
  let metaV1 := V1.compile (.obj { ref := some ⟨Dialect.v1Uri⟩ })
  let r1 ← runCheck "Shrinkable Decimal has no self-loops"
    (∀ (d : Decimal), !(Shrinkable.shrink d).any (· == d) = true)
  let r2 ← runCheck "Shrinkable PosDecimal has no self-loops"
    (∀ (p : PosDecimal), !(Shrinkable.shrink p).any (· == p) = true)
  let r3 ← runCheck "Shrinkable Value has no structural self-loops (Value.structEq)"
    (∀ (v : Value), !(Shrinkable.shrink v).any (Value.structEq · v) = true)
  let r4 ← runCheck "Shrinkable Draft202012.Schema: ALL shrinks have no self-loops, pass metaschema & resolve all $refs"
    (∀ (s : Draft202012.Schema),
      let ss := Shrinkable.shrink s
      (!(ss.any (· == s)) &&
       ss.all fun s' =>
         let val := Draft202012.validator s'
         isOkTrue (meta2020.isValid s'.toValue) && allRefsResolve val true s'.toCore) = true)
    (cfg := { numInst := 60, maxSize := 25, randomSeed := some 20261215, quiet := true })
  let r5 ← runCheck "Shrinkable V1.Schema: ALL shrinks have no self-loops, pass metaschema & resolve all $refs"
    (∀ (s : V1.Schema),
      let ss := Shrinkable.shrink s
      (!(ss.any (· == s)) &&
       ss.all fun s' =>
         let val := V1.validator s'
         isOkTrue (metaV1.isValid s'.toValue) && allRefsResolve val true s'.toCore) = true)
    (cfg := { numInst := 60, maxSize := 25, randomSeed := some 20261215, quiet := true })
  -- Multi-step counterexample minimization via Plausible `Testable.checkIO` on a deliberately false property
  -- over `V1.ValidatesClosed mult7V1Schema`: `v < 70` fails on multiples `≥ 70` and shrinks toward `70`!
  let r6 ← runCheckExpectFail "Multi-step counterexample minimization on mult7V1Schema"
    (∀ (v : Value), V1.ValidatesClosed mult7V1Schema v →
      (match v with | .num d => d.bltFast (Decimal.ofInt 70) | _ => false) = true)
  return r1 && r2 && r3 && r4 && r5 && r6

def main : IO UInt32 := do
  IO.println "=== Plausible & hypothesis-jsonschema Property-Based Suite ==="
  let ok1 ← checkCoreDataSuite
  let ok2 ← checkSchemaDirectedSuite
  let ok3 ← checkProofCarryingSuite
  let ok4 ← checkValidSchemasAndMetaSuite
  let ok5 ← checkShrinkerSuite
  if ok1 && ok2 && ok3 && ok4 && ok5 then
    IO.println "ALL PLAUSIBLE & HYPOTHESIS-JSONSCHEMA SUITES PASSED!"
    return 0
  else
    IO.println "SOME PLAUSIBLE / HYPOTHESIS-JSONSCHEMA CHECKS FAILED!"
    return 1
