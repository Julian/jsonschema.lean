module

public import JsonschemaInterop.Plausible.Data

/-!
# Recursive Valid JSON Schema Generators & Closedness-Preserving Shrinkers (`Draft202012`, `V1`, Core `Schema`)

Provides full recursive `Plausible.ArbitraryFueled` (automatically deriving `Plausible.Arbitrary`)
and closedness/guardedness-preserving `Plausible.Shrinkable` instances for strictly typed
`Draft202012.Schema`, `V1.Schema`, and core `Schema`, plus guaranteed-satisfiable recursive
generators (`genSatisfiableDraft202012Schema`, `genSatisfiableV1Schema`) for end-to-end
`hypothesis-jsonschema`-style meta-testing.

Every generated `Draft202012.Schema` and `V1.Schema` is valid by construction (well-typed
`PosDecimal` including integer and fractional `multipleOf`, non-empty `NonEmptyList`, deduplicated
`TypeConstraint` / `UniqueStrings`, pre-compiled `RegexPattern`, valid dialect `$id` / `$anchor`),
free of dangling `$ref`s, and passes both strict serialization round-tripping and official
metaschema validation.

Structural shrinkers preserve ref-closedness and guardedness (never dropping `$defs` while a
subschema contains `$ref`, and never lifting a `$ref`-bearing child directly to root).
-/

@[expose] public section

namespace JsonschemaInterop.PlausibleBridge

open Jsonschema
open Plausible

/-! ### 1. Helpers for Building Valid Schema Leaf Constraints -/

/-- Generate an optional value using `g` with probability `1 / denom`. -/
def genOpt {α : Type} (denom : Nat) (g : Gen α) (_ : 0 < denom := by omega) :
    Gen (Option α) := do
  let ⟨r, _⟩ ← Gen.choose Nat 0 (denom - 1) (by omega)
  if r == 0 then some <$> g else return none

/-- Generate a well-ordered pair of numeric bounds `(lo, hi)` with `lo ≤ hi`. -/
def genOrderedDecimals : Gen (Decimal × Decimal) := do
  let ⟨a, _⟩ ← Gen.choose Int (-50) 50 (by omega)
  let ⟨delta, _⟩ ← Gen.choose Nat 0 60 (by omega)
  let ⟨sc, _⟩ ← Gen.choose Nat 0 2 (by omega)
  let b : Int := a + (delta : Int)
  return (⟨a, sc⟩, ⟨b, sc⟩)

/-- Generate a well-ordered pair of `Nat` length/count bounds `(lo, hi)` with `lo ≤ hi`. -/
def genOrderedNats (maxLo maxSpan : Nat) : Gen (Nat × Nat) := do
  let ⟨lo, _⟩ ← Gen.choose Nat 0 maxLo (by omega)
  let ⟨span, _⟩ ← Gen.choose Nat 0 maxSpan (by omega)
  return (lo, lo + span)

/-- Build a `NonEmptyList` of length `1..maxExtra+1` using `g`. -/
def genNonEmptyList {α : Type} (g : Gen α) (maxExtra : Nat) : Gen (NonEmptyList α) := do
  let head ← g
  let ⟨extra, _⟩ ← Gen.choose Nat 0 maxExtra (by omega)
  let tail ← genListOfLen g extra
  return ⟨head, tail⟩

/-- Generate a list of distinct property names (`UniqueStrings`). -/
def genSmallUniqueKeys (maxLen : Nat) : Gen UniqueStrings := do
  let ⟨len, _⟩ ← Gen.choose Nat 0 maxLen (by omega)
  let ks := dedupList (← genListOfLen genPropertyKey len)
  if h : allDistinct ks = true then return ⟨ks, h⟩ else return UniqueStrings.empty

/-- Generate a small positive `PosDecimal` (integer `1..6` or fractional `0.5`, `0.25`, `0.1`)
suitable for `multipleOf` in both integer and number schemas. -/
def genSchemaMultipleOf (isInt : Bool) : Gen PosDecimal := do
  if isInt then
    let ⟨m, _⟩ ← Gen.choose Nat 1 6 (by omega)
    return PosDecimal.ofNat m (by omega)
  else
    let cands : List PosDecimal :=
      [PosDecimal.ofNat 1, PosDecimal.ofNat 2, PosDecimal.ofNat 5,
       ⟨⟨5, 1⟩, by decide⟩, ⟨⟨25, 2⟩, by decide⟩, ⟨⟨1, 1⟩, by decide⟩]
    Gen.elements cands (by decide)

/-! ### 2. Local `$ref` Detection Helpers (for Closedness-Preserving Shrinking) -/

mutual
/-- Detect whether a core `Schema` contains any `$ref` or `$dynamicRef` anywhere in its AST,
including inside `$defs` (stronger than `Schema.isSelfContained`, which ignores `$defs`). -/
def schemaHasAnyRef : Schema → Bool
  | .bool _ => false
  | .obj o => schemaObjHasAnyRef o

/-- Check a `SchemaObj` (including `defs`) for any `$ref` or `$dynamicRef`. -/
def schemaObjHasAnyRef : SchemaObj → Bool
  | { ref, dynamicRef, defs, allOf, anyOf, oneOf, «not», «if», «then», «else», dependentSchemas,
      prefixItems, items, contains, properties, patternProperties, additionalProperties,
      propertyNames, unevaluatedItems, unevaluatedProperties, .. } =>
    ref.isSome || dynamicRef.isSome ||
    schemaAssocHasAnyRef defs ||
    schemaOptListHasAnyRef allOf ||
    schemaOptListHasAnyRef anyOf ||
    schemaOptListHasAnyRef oneOf ||
    schemaOptHasAnyRef «not» ||
    schemaOptHasAnyRef «if» ||
    schemaOptHasAnyRef «then» ||
    schemaOptHasAnyRef «else» ||
    schemaOptAssocHasAnyRef dependentSchemas ||
    schemaOptListHasAnyRef prefixItems ||
    schemaOptHasAnyRef items ||
    schemaOptHasAnyRef contains ||
    schemaOptAssocHasAnyRef properties ||
    schemaOptAssocHasAnyRef patternProperties ||
    schemaOptHasAnyRef additionalProperties ||
    schemaOptHasAnyRef propertyNames ||
    schemaOptHasAnyRef unevaluatedItems ||
    schemaOptHasAnyRef unevaluatedProperties

/-- Check an optional `Schema` for any `$ref` or `$dynamicRef`. -/
def schemaOptHasAnyRef : Option Schema → Bool
  | none => false
  | some s => schemaHasAnyRef s

/-- Check a list of `Schema`s for any `$ref` or `$dynamicRef`. -/
def schemaListHasAnyRef : List Schema → Bool
  | [] => false
  | s :: rest => schemaHasAnyRef s || schemaListHasAnyRef rest

/-- Check an optional list of `Schema`s for any `$ref` or `$dynamicRef`. -/
def schemaOptListHasAnyRef : Option (List Schema) → Bool
  | none => false
  | some ss => schemaListHasAnyRef ss

/-- Check a keyed map of `Schema`s for any `$ref` or `$dynamicRef`. -/
def schemaAssocHasAnyRef : List (String × Schema) → Bool
  | [] => false
  | (_, s) :: rest => schemaHasAnyRef s || schemaAssocHasAnyRef rest

/-- Check an optional keyed map of `Schema`s for any `$ref` or `$dynamicRef`. -/
def schemaOptAssocHasAnyRef : Option (List (String × Schema)) → Bool
  | none => false
  | some ps => schemaAssocHasAnyRef ps
end

/-- Detect whether a `Draft202012.Schema` contains any `$ref` or `$dynamicRef` anywhere (incl. `$defs`). -/
def draft202012HasRef (s : Draft202012.Schema) : Bool :=
  schemaHasAnyRef s.toCore

/-- Detect whether a `V1.Schema` contains any `$ref` or `$dynamicRef` anywhere (incl. `$defs`). -/
def v1HasRef (s : V1.Schema) : Bool :=
  schemaHasAnyRef s.toCore

/-- Detect whether a core `Schema` contains any `$ref` or `$dynamicRef` anywhere (incl. `$defs`). -/
def coreSchemaHasRef (s : Schema) : Bool :=
  schemaHasAnyRef s

/-! ### 3. Recursive Valid Draft 2020-12 Schema Generator & Shrinker -/

/-- Generate a leaf `Draft202012.Schema` (boolean, numeric with integer/fractional `multipleOf`,
string with compiled regex, enum/const, type+metadata, array, object, or annotated `{}`).
When `satisfiableOnly = true`, mathematically guarantees at least one valid witness exists. -/
def genDraft202012Leaf (satisfiableOnly : Bool) : Gen Draft202012.Schema := do
  let ⟨tag, _⟩ ← Gen.choose Nat 0 7 (by omega)
  match tag with
  | 0 =>
    if satisfiableOnly then return .bool true
    else return .bool (← Gen.chooseAny Bool)
  | 1 =>
    -- Numeric leaf schema (ordered bounds + integer or fractional `multipleOf`)
    let isInt ← Gen.chooseAny Bool
    let mult ← genOpt 2 (genSchemaMultipleOf isInt)
    let useExMin ← Gen.chooseAny Bool
    let useExMax ← Gen.chooseAny Bool
    let (lo, hi) ←
      if satisfiableOnly then do
        let (stepNum, stepSc) : Int × Nat :=
          match mult with | some p => (p.val.mantissa, p.val.scale) | none => (1, 0)
        let ⟨k, _⟩ ← Gen.choose Int (-8) 8 (by omega)
        let w : Int := k * stepNum
        let ⟨d1, _⟩ ← Gen.choose Nat 0 20 (by omega)
        let ⟨d2, _⟩ ← Gen.choose Nat 0 20 (by omega)
        let pad : Int := Decimal.pow10 stepSc
        let loI : Int := w - (d1 : Int) * pad - (if useExMin then pad else 0)
        let hiI : Int := w + (d2 : Int) * pad + (if useExMax then pad else 0)
        pure (Decimal.mk loI stepSc, Decimal.mk hiI stepSc)
      else
        genOrderedDecimals
    return .obj {
      «type» := some (.single (if isInt then .integer else .number))
      minimum := if !useExMin then some lo else none
      exclusiveMinimum := if useExMin then some lo else none
      maximum := if !useExMax then some hi else none
      exclusiveMaximum := if useExMax then some hi else none
      multipleOf := mult
    }
  | 2 =>
    -- String leaf schema (ordered length bounds + optional compiled regex pattern)
    let (lo, hi) ← genOrderedNats 3 8
    let pat? ← genOpt 3 do
      if satisfiableOnly then
        let cands : List String := ["^[a-z0-9_]*$", "^[a-z]+$", "\\d+", "[a-c]{1,3}", "a|b", "^foo"]
        let s ← Gen.elements cands (by decide)
        match RegexPattern.parse s with | .ok rp => pure rp | .error _ => pure (RegexPattern.ofValid "")
      else
        genRegexPattern
    return .obj {
      «type» := some (.single .string)
      minLength := if pat?.isSome && satisfiableOnly then none else some lo
      maxLength := if pat?.isSome && satisfiableOnly then some (max hi 12) else some hi
      pattern := pat?
    }
  | 3 =>
    -- `const` or non-empty `enum`
    if ← Gen.chooseAny Bool then
      return .obj { «const» := some (← genPrimitiveValue) }
    else
      let ⟨k, _⟩ ← Gen.choose Nat 1 4 (by omega)
      let es ← genListOfLen genPrimitiveValue k
      return .obj { «enum» := some es }
  | 4 =>
    -- Type constraint (single or multi-type) + optional metadata annotations
    let tc ← genTypeConstraint
    let title? ← genOpt 3 (genStringOfLen identChars 1 6 (by omega))
    let dep? ← genOpt 4 (Gen.chooseAny Bool)
    return .obj {
      «type» := some tc
      title := title?
      deprecated := dep?
    }
  | 5 =>
    -- Array leaf schema
    let (lo, hi) ← genOrderedNats 2 4
    let uniq ← Gen.chooseAny Bool
    return .obj {
      «type» := some (.single .array)
      minItems := some lo
      maxItems := some (max lo hi)
      uniqueItems := some uniq
    }
  | 6 =>
    -- Object leaf schema (ordered property count bounds + `required` + `dependentRequired`)
    let req ← genSmallUniqueKeys 3
    let (lo0, hi0) ← genOrderedNats 2 5
    let lo := max lo0 req.items.length
    let hi := max lo hi0
    let depReq? ← genOpt 3 do
      let k1 ← genPropertyKey
      let u ← genSmallUniqueKeys 2
      return [(k1, u)]
    return .obj {
      «type» := some (.single .object)
      minProperties := some lo
      maxProperties := some (if depReq?.isSome then hi + 3 else hi)
      required := if req.items.isEmpty then none else some req
      dependentRequired := depReq?
    }
  | _ =>
    -- Empty schema `{}` with optional format/comment annotation
    let fmt? ← genOpt 3 (Gen.elements ["email", "uri", "date", "uuid"] (by decide))
    let cmt? ← genOpt 4 (genStringOfLen identChars 1 8 (by omega))
    return .obj { format := fmt?, comment := cmt? }

/-- Fueled recursive generator for valid `Draft202012.Schema` values covering all major keywords
(including `contains`/`minContains`/`maxContains`, `propertyNames`, `dependentSchemas`,
`patternProperties`, `unevaluatedProperties`, `unevaluatedItems`, `$id`/`$anchor`, `$defs`/`$ref`,
and guarded recursive `#`). When `isRoot = false`, avoids emitting root-relative `#/$defs/...` or
`#` references inside nested subschemas so every generated schema is closed and free of dangling
`$ref`s. -/
def genDraft202012SchemaFueled (satisfiableOnly : Bool := false) (isRoot : Bool := true) :
    Nat → Gen Draft202012.Schema
  | 0 => genDraft202012Leaf satisfiableOnly
  | fuel + 1 => do
    let maxTag := if isRoot then 10 else 8
    let ⟨tag, _⟩ ← Gen.choose Nat 0 maxTag (by omega)
    let sub := Gen.resize (· / 2) (genDraft202012SchemaFueled satisfiableOnly false fuel)
    match tag with
    | 0 | 1 | 2 => genDraft202012Leaf satisfiableOnly
    | 3 =>
      -- Recursive object schema (`properties`, `required`, `additionalProperties`, `patternProperties`,
      -- `propertyNames`, `dependentSchemas`)
      let ⟨k, _⟩ ← Gen.choose Nat 1 3 (by omega)
      let rawProps ← genListOfLen (do
        let key ← genPropertyKey
        let s ← sub
        return (key, s)) k
      let props := dedupAssoc rawProps
      let reqKeys := props.take 1 |>.map Prod.fst
      let req? : Option UniqueStrings :=
        if h : allDistinct reqKeys = true then
          if reqKeys.isEmpty then none else some ⟨reqKeys, h⟩
        else none
      let addl? ← genOpt 2 do
        if ← Gen.chooseAny Bool then return Draft202012.Schema.bool false
        else sub
      let patProps? ← genOpt 4 do
        let rp := RegexPattern.ofValid "^__pat_"
        let ps ← sub
        return [(rp, ps)]
      let propNames? ← genOpt 5 do
        return Draft202012.Schema.obj { minLength := some 1, maxLength := some 16 }
      let depSchemas? ← genOpt 5 do
        let ds ← sub
        return [("__dep_trigger", Draft202012.Schema.obj { properties := some [("__dep_val", ds)] })]
      return .obj {
        «type» := some (.single .object)
        properties := some props
        required := req?
        additionalProperties := addl?
        patternProperties := patProps?
        propertyNames := propNames?
        dependentSchemas := depSchemas?
      }
    | 4 =>
      -- Recursive array schema (`prefixItems`, `items`, `contains`/`minContains`/`maxContains`,
      -- `unevaluatedItems`, `uniqueItems`)
      let usePrefix ← Gen.chooseAny Bool
      let pref? ← if usePrefix then some <$> genNonEmptyList sub 2 else pure none
      let useContains ← Gen.chooseAny Bool
      if useContains && pref?.isNone then
        let cs ← sub
        let ⟨mn, _⟩ ← Gen.choose Nat 1 2 (by omega)
        let ⟨extra, _⟩ ← Gen.choose Nat 0 2 (by omega)
        return .obj {
          «type» := some (.single .array)
          contains := some cs
          minContains := some mn
          maxContains := some (mn + extra)
          minItems := some mn
          maxItems := some (mn + extra + 2)
        }
      else
        let items? ← genOpt 2 sub
        let unevalItems? ←
          if items?.isNone && pref?.isSome then genOpt 3 sub else pure none
        let (lo, hi) ← genOrderedNats 2 4
        let hiAdj := match pref? with | some nel => max hi nel.length | none => hi
        let uniq? ← if satisfiableOnly then pure (some false) else genOpt 2 (Gen.chooseAny Bool)
        return .obj {
          «type» := some (.single .array)
          prefixItems := pref?
          items := items?
          unevaluatedItems := unevalItems?
          minItems := some (min lo hiAdj)
          maxItems := some hiAdj
          uniqueItems := uniq?
        }
    | 5 =>
      -- `anyOf` combinator
      let nel ← genNonEmptyList sub 2
      return .obj { anyOf := some nel }
    | 6 =>
      -- `allOf` combinator (in `satisfiableOnly` mode, combines compatible disjoint object fragments)
      if satisfiableOnly then
        let s1 ← sub
        let s2 ← sub
        return .obj {
          «type» := some (.single .object)
          allOf := some ⟨.obj { properties := some [("a", s1)], required := some ⟨["a"], by decide⟩ },
                         [.obj { properties := some [("b", s2)] }]⟩
        }
      else
        let nel ← genNonEmptyList sub 2
        return .obj { allOf := some nel }
    | 7 =>
      -- `oneOf` or `not` combinator (parameterized on random subschemas even in `satisfiableOnly` mode!)
      if satisfiableOnly then
        if ← Gen.chooseAny Bool then
          let sA ← sub
          let sB ← sub
          return .obj {
            oneOf := some ⟨.obj { «type» := some (.single .object), properties := some [("tagA", sA)], required := some ⟨["tagA"], by decide⟩, additionalProperties := some (.bool false) },
                           [.obj { «type» := some (.single .object), properties := some [("tagB", sB)], required := some ⟨["tagB"], by decide⟩, additionalProperties := some (.bool false) }]⟩
          }
        else
          let sInner ← sub
          return .obj {
            allOf := some ⟨sInner, [.obj { «not» := some (.obj { «const» := some (.str "__never_sentinel__") }) }]⟩
          }
      else if ← Gen.chooseAny Bool then
        let nel ← genNonEmptyList sub 2
        return .obj { oneOf := some nel }
      else
        return .obj { «not» := some (← sub) }
    | 8 =>
      -- `if` / `then` / `else` conditional (parameterized on random subschema in `satisfiableOnly` mode!)
      if satisfiableOnly then
        let sVal ← sub
        return .obj {
          «type» := some (.single .object)
          properties := some [("kind", .obj { «enum» := some [.str "yes", .str "no"] }), ("val", sVal)]
          required := some ⟨["kind", "val"], by decide⟩
          «if» := some (.obj { properties := some [("kind", .obj { «const» := some (.str "yes") })] })
          «then» := some (.obj { properties := some [("extra", .obj { «type» := some (.single .integer) })] })
          «else» := some (.obj { properties := some [("note", .obj { «type» := some (.single .string) })] })
        }
      else
        let c : Draft202012.Schema := .obj { «type» := some (.single .number) }
        let t ← sub
        let e ← sub
        return .obj { «if» := some c, «then» := some t, «else» := some e }
    | 9 =>
      -- Tier 2: root `$defs` + `#/$defs/<name>` `$ref` + optional valid `$id` / `$anchor`
      let d1 ← sub
      let d2 ← sub
      let id? ← genOpt 4 (Arbitrary.arbitrary (α := Draft202012Id))
      let anchor? ← genOpt 4 (Arbitrary.arbitrary (α := Draft202012Anchor))
      return .obj {
        id := id?
        anchor := anchor?
        defs := some [("first", d1), ("second", d2)]
        «type» := some (.single .object)
        properties := some [
          ("a", Draft202012.Schema.obj { ref := some ⟨"#/$defs/first"⟩ }),
          ("b", Draft202012.Schema.obj { ref := some ⟨"#/$defs/second"⟩ })
        ]
        required := some ⟨["a"], by decide⟩
      }
    | _ =>
      -- Tier 3: root `unevaluatedProperties` + `$defs` OR guarded recursive `#` linked list!
      if ← Gen.chooseAny Bool then
        let sA ← sub
        let sB ← sub
        return .obj {
          defs := some [("base", Draft202012.Schema.obj { properties := some [("a", sA)] })]
          «type» := some (.single .object)
          allOf := some ⟨Draft202012.Schema.obj { ref := some ⟨"#/$defs/base"⟩ },
                         [Draft202012.Schema.obj { properties := some [("b", sB)] }]⟩
          unevaluatedProperties := some (.bool false)
        }
      else
        let sHead ← sub
        return .obj {
          «type» := some (.single .object)
          properties := some [
            ("head", sHead),
            ("tail", Draft202012.Schema.obj { ref := some ⟨"#"⟩ })
          ]
          required := some ⟨["head"], by decide⟩
          additionalProperties := some (.bool false)
        }

/-- Generate a guaranteed-satisfiable recursive `Draft202012.Schema` across Tiers 1–3. -/
def genSatisfiableDraft202012Schema : Gen Draft202012.Schema :=
  Gen.sized fun sz => genDraft202012SchemaFueled true true (min (sz / 10 + 1) 2)

/-- `ArbitraryFueled Draft202012.Schema` (automatically deriving `Arbitrary Draft202012.Schema`).
Caps recursion depth at `min fuel 2` to keep property-testing fast on large Plausible sizes. -/
instance instArbitraryFueledDraft202012Schema : ArbitraryFueled Draft202012.Schema where
  arbitraryFueled fuel := genDraft202012SchemaFueled false true (min fuel 2)

/-- Closedness- and guardedness-preserving structural shrinker for `Draft202012.Schema`:
simplifies toward `true`/`false`, pulls out ref-free child subschemas, drops optional keywords one
at a time (never dropping `$defs` while a subschema contains `$ref`), and recursively shrinks
child schemas. -/
def shrinkDraft202012SchemaAux : Nat → Draft202012.Schema → List Draft202012.Schema
  | _, .bool true => []
  | _, .bool false => [.bool true]
  | 0, .obj _ => [.bool true, .bool false]
  | fuel + 1, .obj o =>
    let rawChildren : List Draft202012.Schema :=
      (o.allOf.map (·.toList) |>.getD []) ++
      (o.anyOf.map (·.toList) |>.getD []) ++
      (o.oneOf.map (·.toList) |>.getD []) ++
      (o.prefixItems.map (·.toList) |>.getD []) ++
      o.«not».toList ++ o.«if».toList ++ o.«then».toList ++ o.«else».toList ++
      o.items.toList ++ o.contains.toList ++ o.additionalProperties.toList ++
      o.propertyNames.toList ++ o.unevaluatedProperties.toList ++ o.unevaluatedItems.toList ++
      (o.properties.getD [] |>.map Prod.snd) ++
      (o.patternProperties.getD [] |>.map Prod.snd) ++
      (o.dependentSchemas.getD [] |>.map Prod.snd) ++
      (o.defs.getD [] |>.map Prod.snd)
    -- Only lift child subschemas that contain NO `$ref` / `$dynamicRef` (preserves closedness & guardedness!)
    let safeChildren := rawChildren.filter fun c => !(draft202012HasRef c)
    let hasAnyRef := draft202012HasRef (.obj o)
    let hasRefsOutsideDefs := draft202012HasRef (.obj { o with defs := none })
    let drops : List Draft202012.Schema :=
      (if o.id.isSome && !hasAnyRef then [.obj { o with id := none }] else []) ++
      (if o.anchor.isSome && !hasAnyRef then [.obj { o with anchor := none }] else []) ++
      (if o.«type».isSome then [.obj { o with «type» := none }] else []) ++
      (if o.minimum.isSome then [.obj { o with minimum := none }] else []) ++
      (if o.maximum.isSome then [.obj { o with maximum := none }] else []) ++
      (if o.exclusiveMinimum.isSome then [.obj { o with exclusiveMinimum := none }] else []) ++
      (if o.exclusiveMaximum.isSome then [.obj { o with exclusiveMaximum := none }] else []) ++
      (if o.multipleOf.isSome then [.obj { o with multipleOf := none }] else []) ++
      (if o.minLength.isSome then [.obj { o with minLength := none }] else []) ++
      (if o.maxLength.isSome then [.obj { o with maxLength := none }] else []) ++
      (if o.pattern.isSome then [.obj { o with pattern := none }] else []) ++
      (if o.minItems.isSome then [.obj { o with minItems := none }] else []) ++
      (if o.maxItems.isSome then [.obj { o with maxItems := none }] else []) ++
      (if o.uniqueItems.isSome then [.obj { o with uniqueItems := none }] else []) ++
      (if o.prefixItems.isSome then [.obj { o with prefixItems := none }] else []) ++
      (if o.items.isSome then [.obj { o with items := none }] else []) ++
      (if o.contains.isSome then [.obj { o with contains := none }] else []) ++
      (if o.minContains.isSome then [.obj { o with minContains := none }] else []) ++
      (if o.maxContains.isSome then [.obj { o with maxContains := none }] else []) ++
      (if o.minProperties.isSome then [.obj { o with minProperties := none }] else []) ++
      (if o.maxProperties.isSome then [.obj { o with maxProperties := none }] else []) ++
      (if o.required.isSome then [.obj { o with required := none }] else []) ++
      (if o.properties.isSome then [.obj { o with properties := none }] else []) ++
      (if o.patternProperties.isSome then [.obj { o with patternProperties := none }] else []) ++
      (if o.additionalProperties.isSome then [.obj { o with additionalProperties := none }] else []) ++
      (if o.propertyNames.isSome then [.obj { o with propertyNames := none }] else []) ++
      (if o.dependentSchemas.isSome then [.obj { o with dependentSchemas := none }] else []) ++
      (if o.unevaluatedProperties.isSome then [.obj { o with unevaluatedProperties := none }] else []) ++
      (if o.unevaluatedItems.isSome then [.obj { o with unevaluatedItems := none }] else []) ++
      (if o.allOf.isSome then [.obj { o with allOf := none }] else []) ++
      (if o.anyOf.isSome then [.obj { o with anyOf := none }] else []) ++
      (if o.oneOf.isSome then [.obj { o with oneOf := none }] else []) ++
      (if o.«not».isSome then [.obj { o with «not» := none }] else []) ++
      (if o.«if».isSome then [.obj { o with «if» := none }] else []) ++
      (if o.«then».isSome then [.obj { o with «then» := none }] else []) ++
      (if o.«else».isSome then [.obj { o with «else» := none }] else []) ++
      (if o.defs.isSome && !hasRefsOutsideDefs then [.obj { o with defs := none }] else []) ++
      (if o.ref.isSome then [.obj { o with ref := none }] else []) ++
      (if o.«const».isSome then [.obj { o with «const» := none }] else []) ++
      (if o.«enum».isSome then [.obj { o with «enum» := none }] else []) ++
      (if o.dependentRequired.isSome then [.obj { o with dependentRequired := none }] else []) ++
      (if o.title.isSome then [.obj { o with title := none }] else []) ++
      (if o.deprecated.isSome then [.obj { o with deprecated := none }] else []) ++
      (if o.format.isSome then [.obj { o with format := none }] else []) ++
      (if o.comment.isSome then [.obj { o with comment := none }] else [])
    let shrunkNot := match o.«not» with
      | some s => (shrinkDraft202012SchemaAux fuel s).map fun s' => Draft202012.Schema.obj { o with «not» := some s' }
      | none => []
    let shrunkItems := match o.items with
      | some s => (shrinkDraft202012SchemaAux fuel s).map fun s' => Draft202012.Schema.obj { o with items := some s' }
      | none => []
    let shrunkAddl := match o.additionalProperties with
      | some s => (shrinkDraft202012SchemaAux fuel s).map fun s' => Draft202012.Schema.obj { o with additionalProperties := some s' }
      | none => []
    [.bool true, .bool false] ++ safeChildren ++ drops ++ shrunkNot ++ shrunkItems ++ shrunkAddl

instance instShrinkableDraft202012Schema : Shrinkable Draft202012.Schema where
  shrink s := shrinkDraft202012SchemaAux 2 s

/-! ### 4. Recursive Valid JSON Schema v1 Generator & Shrinker -/

/-- Generate a leaf `V1.Schema`. When `satisfiableOnly = true`, mathematically guarantees at least
one valid witness exists. -/
def genV1Leaf (satisfiableOnly : Bool) : Gen V1.Schema := do
  let ⟨tag, _⟩ ← Gen.choose Nat 0 7 (by omega)
  match tag with
  | 0 =>
    if satisfiableOnly then return .bool true
    else return .bool (← Gen.chooseAny Bool)
  | 1 =>
    let isInt ← Gen.chooseAny Bool
    let mult ← genOpt 2 (genSchemaMultipleOf isInt)
    let useExMin ← Gen.chooseAny Bool
    let useExMax ← Gen.chooseAny Bool
    let (lo, hi) ←
      if satisfiableOnly then do
        let (stepNum, stepSc) : Int × Nat :=
          match mult with | some p => (p.val.mantissa, p.val.scale) | none => (1, 0)
        let ⟨k, _⟩ ← Gen.choose Int (-8) 8 (by omega)
        let w : Int := k * stepNum
        let ⟨d1, _⟩ ← Gen.choose Nat 0 20 (by omega)
        let ⟨d2, _⟩ ← Gen.choose Nat 0 20 (by omega)
        let pad : Int := Decimal.pow10 stepSc
        let loI : Int := w - (d1 : Int) * pad - (if useExMin then pad else 0)
        let hiI : Int := w + (d2 : Int) * pad + (if useExMax then pad else 0)
        pure (Decimal.mk loI stepSc, Decimal.mk hiI stepSc)
      else
        genOrderedDecimals
    return .obj {
      «type» := some (.single (if isInt then .integer else .number))
      minimum := if !useExMin then some lo else none
      exclusiveMinimum := if useExMin then some lo else none
      maximum := if !useExMax then some hi else none
      exclusiveMaximum := if useExMax then some hi else none
      multipleOf := mult
    }
  | 2 =>
    let (lo, hi) ← genOrderedNats 3 8
    let pat? ← genOpt 3 do
      if satisfiableOnly then
        let cands : List String := ["^[a-z0-9_]*$", "^[a-z]+$", "\\d+", "[a-c]{1,3}", "a|b", "^foo"]
        let s ← Gen.elements cands (by decide)
        match RegexPattern.parse s with | .ok rp => pure rp | .error _ => pure (RegexPattern.ofValid "")
      else
        genRegexPattern
    return .obj {
      «type» := some (.single .string)
      minLength := if pat?.isSome && satisfiableOnly then none else some lo
      maxLength := if pat?.isSome && satisfiableOnly then some (max hi 12) else some hi
      pattern := pat?
    }
  | 3 =>
    if ← Gen.chooseAny Bool then
      return .obj { «const» := some (← genPrimitiveValue) }
    else
      let ⟨k, _⟩ ← Gen.choose Nat 1 4 (by omega)
      let es ← genListOfLen genPrimitiveValue k
      return .obj { «enum» := some es }
  | 4 =>
    let tc ← genTypeConstraint
    let title? ← genOpt 3 (genStringOfLen identChars 1 6 (by omega))
    return .obj { «type» := some tc, title := title? }
  | 5 =>
    let (lo, hi) ← genOrderedNats 2 4
    let uniq ← Gen.chooseAny Bool
    return .obj {
      «type» := some (.single .array)
      minItems := some lo
      maxItems := some (max lo hi)
      uniqueItems := some uniq
    }
  | 6 =>
    let req ← genSmallUniqueKeys 3
    let (lo0, hi0) ← genOrderedNats 2 5
    let lo := max lo0 req.items.length
    let hi := max lo hi0
    let depReq? ← genOpt 3 do
      let k1 ← genPropertyKey
      let u ← genSmallUniqueKeys 2
      return [(k1, u)]
    return .obj {
      «type» := some (.single .object)
      minProperties := some lo
      maxProperties := some (if depReq?.isSome then hi + 3 else hi)
      required := if req.items.isEmpty then none else some req
      dependentRequired := depReq?
    }
  | _ =>
    let fmt? ← genOpt 3 (Gen.elements ["email", "uri", "date", "uuid"] (by decide))
    return .obj { format := fmt? }

/-- Fueled recursive generator for valid JSON Schema `V1.Schema` values across Tiers 1–3.
When `isRoot = false`, avoids emitting root-relative `#/$defs/...` or `#` references inside nested
subschemas so every generated schema is closed and free of dangling `$ref`s. -/
def genV1SchemaFueled (satisfiableOnly : Bool := false) (isRoot : Bool := true) :
    Nat → Gen V1.Schema
  | 0 => genV1Leaf satisfiableOnly
  | fuel + 1 => do
    let maxTag := if isRoot then 10 else 8
    let ⟨tag, _⟩ ← Gen.choose Nat 0 maxTag (by omega)
    let sub := Gen.resize (· / 2) (genV1SchemaFueled satisfiableOnly false fuel)
    match tag with
    | 0 | 1 | 2 => genV1Leaf satisfiableOnly
    | 3 =>
      let ⟨k, _⟩ ← Gen.choose Nat 1 3 (by omega)
      let rawProps ← genListOfLen (do
        let key ← genPropertyKey
        let s ← sub
        return (key, s)) k
      let props := dedupAssoc rawProps
      let reqKeys := props.take 1 |>.map Prod.fst
      let req? : Option UniqueStrings :=
        if h : allDistinct reqKeys = true then
          if reqKeys.isEmpty then none else some ⟨reqKeys, h⟩
        else none
      let addl? ← genOpt 2 do
        if ← Gen.chooseAny Bool then return V1.Schema.bool false
        else sub
      let patProps? ← genOpt 4 do
        let rp := RegexPattern.ofValid "^__pat_"
        let ps ← sub
        return [(rp, ps)]
      let propNames? ← genOpt 5 do
        return V1.Schema.obj { minLength := some 1, maxLength := some 16 }
      let depSchemas? ← genOpt 5 do
        let ds ← sub
        return [("__dep_trigger", V1.Schema.obj { properties := some [("__dep_val", ds)] })]
      return .obj {
        «type» := some (.single .object)
        properties := some props
        required := req?
        additionalProperties := addl?
        patternProperties := patProps?
        propertyNames := propNames?
        dependentSchemas := depSchemas?
      }
    | 4 =>
      let usePrefix ← Gen.chooseAny Bool
      let pref? ← if usePrefix then some <$> genNonEmptyList sub 2 else pure none
      let useContains ← Gen.chooseAny Bool
      if useContains && pref?.isNone then
        let cs ← sub
        let ⟨mn, _⟩ ← Gen.choose Nat 1 2 (by omega)
        let ⟨extra, _⟩ ← Gen.choose Nat 0 2 (by omega)
        return .obj {
          «type» := some (.single .array)
          contains := some cs
          minContains := some mn
          maxContains := some (mn + extra)
          minItems := some mn
          maxItems := some (mn + extra + 2)
        }
      else
        let items? ← genOpt 2 sub
        let (lo, hi) ← genOrderedNats 2 4
        let hiAdj := match pref? with | some nel => max hi nel.length | none => hi
        let uniq? ← if satisfiableOnly then pure (some false) else genOpt 2 (Gen.chooseAny Bool)
        return .obj {
          «type» := some (.single .array)
          prefixItems := pref?
          items := items?
          minItems := some (min lo hiAdj)
          maxItems := some hiAdj
          uniqueItems := uniq?
        }
    | 5 =>
      let nel ← genNonEmptyList sub 2
      return .obj { anyOf := some nel }
    | 6 =>
      if satisfiableOnly then
        let s1 ← sub
        let s2 ← sub
        return .obj {
          «type» := some (.single .object)
          allOf := some ⟨.obj { properties := some [("a", s1)], required := some ⟨["a"], by decide⟩ },
                         [.obj { properties := some [("b", s2)] }]⟩
        }
      else
        let nel ← genNonEmptyList sub 2
        return .obj { allOf := some nel }
    | 7 =>
      if satisfiableOnly then
        if ← Gen.chooseAny Bool then
          let sA ← sub
          let sB ← sub
          return .obj {
            oneOf := some ⟨.obj { «type» := some (.single .object), properties := some [("tagA", sA)], required := some ⟨["tagA"], by decide⟩, additionalProperties := some (.bool false) },
                           [.obj { «type» := some (.single .object), properties := some [("tagB", sB)], required := some ⟨["tagB"], by decide⟩, additionalProperties := some (.bool false) }]⟩
          }
        else
          let sInner ← sub
          return .obj {
            allOf := some ⟨sInner, [.obj { «not» := some (.obj { «const» := some (.str "__never_sentinel__") }) }]⟩
          }
      else if ← Gen.chooseAny Bool then
        let nel ← genNonEmptyList sub 2
        return .obj { oneOf := some nel }
      else
        return .obj { «not» := some (← sub) }
    | 8 =>
      if satisfiableOnly then
        let sVal ← sub
        return .obj {
          «type» := some (.single .object)
          properties := some [("kind", .obj { «enum» := some [.str "yes", .str "no"] }), ("val", sVal)]
          required := some ⟨["kind", "val"], by decide⟩
          «if» := some (.obj { properties := some [("kind", .obj { «const» := some (.str "yes") })] })
          «then» := some (.obj { properties := some [("extra", .obj { «type» := some (.single .integer) })] })
          «else» := some (.obj { properties := some [("note", .obj { «type» := some (.single .string) })] })
        }
      else
        let c : V1.Schema := .obj { «type» := some (.single .number) }
        let t ← sub
        let e ← sub
        return .obj { «if» := some c, «then» := some t, «else» := some e }
    | 9 =>
      let d1 ← sub
      let d2 ← sub
      let id? ← genOpt 4 (Arbitrary.arbitrary (α := V1Id))
      let anchor? ← genOpt 4 (Arbitrary.arbitrary (α := V1Anchor))
      return .obj {
        id := id?
        anchor := anchor?
        defs := some [("first", d1), ("second", d2)]
        «type» := some (.single .object)
        properties := some [
          ("a", V1.Schema.obj { ref := some ⟨"#/$defs/first"⟩ }),
          ("b", V1.Schema.obj { ref := some ⟨"#/$defs/second"⟩ })
        ]
        required := some ⟨["a"], by decide⟩
      }
    | _ =>
      let ⟨branch, _⟩ ← Gen.choose Nat 0 2 (by omega)
      if branch == 0 then
        let sHead ← sub
        return .obj {
          «type» := some (.single .array)
          prefixItems := some ⟨sHead, []⟩
          unevaluatedItems := some (V1.Schema.obj { «type» := some (.single .string) })
        }
      else if branch == 1 then
        let sA ← sub
        let sB ← sub
        return .obj {
          defs := some [("base", V1.Schema.obj { properties := some [("a", sA)] })]
          «type» := some (.single .object)
          allOf := some ⟨V1.Schema.obj { ref := some ⟨"#/$defs/base"⟩ },
                         [V1.Schema.obj { properties := some [("b", sB)] }]⟩
          unevaluatedProperties := some (.bool false)
        }
      else
        let sHead ← sub
        return .obj {
          «type» := some (.single .object)
          properties := some [
            ("head", sHead),
            ("tail", V1.Schema.obj { ref := some ⟨"#"⟩ })
          ]
          required := some ⟨["head"], by decide⟩
          additionalProperties := some (.bool false)
        }

/-- Generate a guaranteed-satisfiable recursive `V1.Schema` across Tiers 1–3. -/
def genSatisfiableV1Schema : Gen V1.Schema :=
  Gen.sized fun sz => genV1SchemaFueled true true (min (sz / 10 + 1) 2)

/-- `ArbitraryFueled V1.Schema` (automatically deriving `Arbitrary V1.Schema`).
Caps recursion depth at `min fuel 2` to keep property-testing fast on large Plausible sizes. -/
instance instArbitraryFueledV1Schema : ArbitraryFueled V1.Schema where
  arbitraryFueled fuel := genV1SchemaFueled false true (min fuel 2)

/-- Closedness- and guardedness-preserving structural shrinker for `V1.Schema`. -/
def shrinkV1SchemaAux : Nat → V1.Schema → List V1.Schema
  | _, .bool true => []
  | _, .bool false => [.bool true]
  | 0, .obj _ => [.bool true, .bool false]
  | fuel + 1, .obj o =>
    let rawChildren : List V1.Schema :=
      (o.allOf.map (·.toList) |>.getD []) ++
      (o.anyOf.map (·.toList) |>.getD []) ++
      (o.oneOf.map (·.toList) |>.getD []) ++
      (o.prefixItems.map (·.toList) |>.getD []) ++
      o.«not».toList ++ o.«if».toList ++ o.«then».toList ++ o.«else».toList ++
      o.items.toList ++ o.contains.toList ++ o.additionalProperties.toList ++
      o.propertyNames.toList ++ o.unevaluatedProperties.toList ++ o.unevaluatedItems.toList ++
      (o.properties.getD [] |>.map Prod.snd) ++
      (o.patternProperties.getD [] |>.map Prod.snd) ++
      (o.dependentSchemas.getD [] |>.map Prod.snd) ++
      (o.defs.getD [] |>.map Prod.snd)
    let safeChildren := rawChildren.filter fun c => !(v1HasRef c)
    let hasAnyRef := v1HasRef (.obj o)
    let hasRefsOutsideDefs := v1HasRef (.obj { o with defs := none })
    let drops : List V1.Schema :=
      (if o.id.isSome && !hasAnyRef then [.obj { o with id := none }] else []) ++
      (if o.anchor.isSome && !hasAnyRef then [.obj { o with anchor := none }] else []) ++
      (if o.«type».isSome then [.obj { o with «type» := none }] else []) ++
      (if o.minimum.isSome then [.obj { o with minimum := none }] else []) ++
      (if o.maximum.isSome then [.obj { o with maximum := none }] else []) ++
      (if o.exclusiveMinimum.isSome then [.obj { o with exclusiveMinimum := none }] else []) ++
      (if o.exclusiveMaximum.isSome then [.obj { o with exclusiveMaximum := none }] else []) ++
      (if o.multipleOf.isSome then [.obj { o with multipleOf := none }] else []) ++
      (if o.minLength.isSome then [.obj { o with minLength := none }] else []) ++
      (if o.maxLength.isSome then [.obj { o with maxLength := none }] else []) ++
      (if o.pattern.isSome then [.obj { o with pattern := none }] else []) ++
      (if o.minItems.isSome then [.obj { o with minItems := none }] else []) ++
      (if o.maxItems.isSome then [.obj { o with maxItems := none }] else []) ++
      (if o.uniqueItems.isSome then [.obj { o with uniqueItems := none }] else []) ++
      (if o.prefixItems.isSome then [.obj { o with prefixItems := none }] else []) ++
      (if o.items.isSome then [.obj { o with items := none }] else []) ++
      (if o.contains.isSome then [.obj { o with contains := none }] else []) ++
      (if o.minContains.isSome then [.obj { o with minContains := none }] else []) ++
      (if o.maxContains.isSome then [.obj { o with maxContains := none }] else []) ++
      (if o.minProperties.isSome then [.obj { o with minProperties := none }] else []) ++
      (if o.maxProperties.isSome then [.obj { o with maxProperties := none }] else []) ++
      (if o.required.isSome then [.obj { o with required := none }] else []) ++
      (if o.properties.isSome then [.obj { o with properties := none }] else []) ++
      (if o.patternProperties.isSome then [.obj { o with patternProperties := none }] else []) ++
      (if o.additionalProperties.isSome then [.obj { o with additionalProperties := none }] else []) ++
      (if o.propertyNames.isSome then [.obj { o with propertyNames := none }] else []) ++
      (if o.dependentSchemas.isSome then [.obj { o with dependentSchemas := none }] else []) ++
      (if o.unevaluatedProperties.isSome then [.obj { o with unevaluatedProperties := none }] else []) ++
      (if o.unevaluatedItems.isSome then [.obj { o with unevaluatedItems := none }] else []) ++
      (if o.allOf.isSome then [.obj { o with allOf := none }] else []) ++
      (if o.anyOf.isSome then [.obj { o with anyOf := none }] else []) ++
      (if o.oneOf.isSome then [.obj { o with oneOf := none }] else []) ++
      (if o.«not».isSome then [.obj { o with «not» := none }] else []) ++
      (if o.«if».isSome then [.obj { o with «if» := none }] else []) ++
      (if o.«then».isSome then [.obj { o with «then» := none }] else []) ++
      (if o.«else».isSome then [.obj { o with «else» := none }] else []) ++
      (if o.defs.isSome && !hasRefsOutsideDefs then [.obj { o with defs := none }] else []) ++
      (if o.ref.isSome then [.obj { o with ref := none }] else []) ++
      (if o.«const».isSome then [.obj { o with «const» := none }] else []) ++
      (if o.«enum».isSome then [.obj { o with «enum» := none }] else []) ++
      (if o.dependentRequired.isSome then [.obj { o with dependentRequired := none }] else []) ++
      (if o.title.isSome then [.obj { o with title := none }] else []) ++
      (if o.format.isSome then [.obj { o with format := none }] else [])
    let shrunkNot := match o.«not» with
      | some s => (shrinkV1SchemaAux fuel s).map fun s' => V1.Schema.obj { o with «not» := some s' }
      | none => []
    let shrunkItems := match o.items with
      | some s => (shrinkV1SchemaAux fuel s).map fun s' => V1.Schema.obj { o with items := some s' }
      | none => []
    let shrunkAddl := match o.additionalProperties with
      | some s => (shrinkV1SchemaAux fuel s).map fun s' => V1.Schema.obj { o with additionalProperties := some s' }
      | none => []
    [.bool true, .bool false] ++ safeChildren ++ drops ++ shrunkNot ++ shrunkItems ++ shrunkAddl

instance instShrinkableV1Schema : Shrinkable V1.Schema where
  shrink s := shrinkV1SchemaAux 2 s

/-! ### 5. Core `Schema` `ArbitraryFueled` and Closedness-Preserving `Shrinkable` Instances -/

instance instArbitraryFueledSchema : ArbitraryFueled Schema where
  arbitraryFueled fuel := Draft202012.Schema.toCore <$> genDraft202012SchemaFueled false true (min fuel 2)

/-- Closedness-preserving structural shrinker for core `Schema`. -/
def shrinkCoreSchema : Schema → List Schema
  | .bool true => []
  | .bool false => [.bool true]
  | .obj o =>
    let rawChildren : List Schema :=
      (o.allOf.getD []) ++ (o.anyOf.getD []) ++ (o.oneOf.getD []) ++
      (o.prefixItems.getD []) ++ o.«not».toList ++ o.items.toList ++
      o.contains.toList ++ o.additionalProperties.toList ++
      (o.properties.getD [] |>.map Prod.snd)
    let safeChildren := rawChildren.filter fun c => !(coreSchemaHasRef c)
    let hasRefsOutsideDefs := coreSchemaHasRef (.obj { o with defs := [] })
    let drops : List Schema :=
      (if o.«type».isSome then [.obj { o with «type» := none }] else []) ++
      (if o.minimum.isSome then [.obj { o with minimum := none }] else []) ++
      (if o.maximum.isSome then [.obj { o with maximum := none }] else []) ++
      (if o.pattern.isSome then [.obj { o with pattern := none }] else []) ++
      (if o.required.isSome then [.obj { o with required := none }] else []) ++
      (if o.properties.isSome then [.obj { o with properties := none }] else []) ++
      (if o.items.isSome then [.obj { o with items := none }] else []) ++
      (if o.allOf.isSome then [.obj { o with allOf := none }] else []) ++
      (if o.anyOf.isSome then [.obj { o with anyOf := none }] else []) ++
      (if o.oneOf.isSome then [.obj { o with oneOf := none }] else []) ++
      (if o.«not».isSome then [.obj { o with «not» := none }] else []) ++
      (if !o.defs.isEmpty && !hasRefsOutsideDefs then [.obj { o with defs := [] }] else [])
    [.bool true, .bool false] ++ safeChildren ++ drops

instance instShrinkableSchema : Shrinkable Schema where
  shrink := shrinkCoreSchema

end JsonschemaInterop.PlausibleBridge
