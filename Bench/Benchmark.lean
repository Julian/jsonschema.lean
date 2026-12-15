import Jsonschema

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-!
# Formally Verified JSON Schema Optimizer Benchmarks

Compares:
- **Reference evaluator** (`Validator.isValid`): full specification semantics with annotation
  collection, unsimplified AST, linear lookups, and per-call regex compilation.
- **Verified compiled evaluator** (`CompiledValidator.isValidFast` / `isValidJsonFast`): backed by
  formal machine-checked equivalence theorems (`evalCompiled_iff_validates`,
  `evalCompiledJson_iff_validates`, `evalCompiled_inlineLocalDefs_iff_validates`,
  `evalProgram_iff_validates`, `fromValidator_isValid_sound`) — combining:
  - Tier 1 (Direct `CompiledSchema`): compiler-simplified AST, compact leaves, bitmask `type`,
    `O(1)` `enum`, `O(1)` UTF-8 length bounds, pre-compiled Thompson-NFA regexes, single-pass
    object field scans, `O(n)` `uniqueItems`, and zero-copy `Lean.Json` evaluation.
  - Tier 2 (`$ref`-Inlined `CompiledSchema`): verified local `#/$defs` inlining + Tier 1.
  - Tier 3 (Node-Table IR `CompiledProgram`): guarded recursive `$ref`s, large DAG `$defs`, and
    local `unevaluatedProperties` / `unevaluatedItems` with zero-allocation `LocalTrack`.

Every benchmark runs 5 independent trials, reports the **median** elapsed time, **ns/op**,
speedup factor, and active verified tier, and asserts 100% agreement between the reference
evaluator and the verified compiled evaluator on every single test instance.
-/

namespace Bench

structure BenchResult where
  name : String
  tier : String
  iterations : Nat
  refNanos : Nat
  compNanos : Nat
  deriving Repr

def formatMs (nanos : Nat) : String :=
  let tenths := nanos / 100000
  let whole := tenths / 10
  let frac := tenths % 10
  s!"{whole}.{frac} ms"

def formatNsPerOp (nanos iters : Nat) : String :=
  if iters == 0 then "0 ns/op"
  else
    let ns := nanos / iters
    s!"{ns} ns/op"

def formatSpeedup (refNanos compNanos : Nat) : String :=
  if compNanos == 0 then "∞x"
  else
    let hundredths := (refNanos * 100) / compNanos
    let whole := hundredths / 100
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}x"

def medianOf (xs : List Nat) : Nat :=
  let sorted := xs.mergeSort (· ≤ ·)
  match sorted with
  | [] => 0
  | _ => sorted[sorted.length / 2]!

def tierName (cv : CompiledValidator) : String :=
  let root := cv.fallback.rootResource.schema
  if cv.isUsingCompiledPath then
    if !root.mayNeedAnnotations && noSubVocabSwitch root then "direct"
    else "inlined"
  else if cv.isUsingTablePath then "table-ir"
  else "fallback"

def runBenchWith (name : String) (val : Validator) (cv : CompiledValidator)
    (expectedTier? : Option String) (instances : Array Value)
    (iters : Nat) (trials : Nat := 5) : IO BenchResult := do
  if !cv.isUsingFastPath then
    throw <| IO.userError s!"[{name}] expected a verified compiled fast path to be active!"
  let tier := tierName cv
  if let some exp := expectedTier? then
    if tier != exp then
      throw <| IO.userError s!"[{name}] expected tier '{exp}', got '{tier}'"

  -- Verify 100% agreement before benchmarking
  for i in [:instances.size] do
    let inst := instances[i]!
    let refOk ← match val.isValid inst with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"[{name}] reference eval error: {e}"
    let compOk := cv.isValidFast inst
    if refOk != compOk then
      throw <| IO.userError s!"[{name}] MISMATCH on instance {i}: ref={refOk}, compiled={compOk}"

  -- Warmup (accumulated into `warmCount` so the optimizer cannot DCE the warmup calls)
  let mut warmCount : Nat := 0
  for inst in instances do
    if (val.isValid inst).toOption.getD false then warmCount := warmCount + 1
    if cv.isValidFast inst then warmCount := warmCount + 1
  if warmCount % 2 != 0 then
    throw <| IO.userError s!"[{name}] warmup parity mismatch!"

  let mut refSamples : List Nat := []
  let mut compSamples : List Nat := []
  for _ in [:trials] do
    let t0 ← IO.monoNanosNow
    let mut refTrue : Nat := 0
    for _ in [:iters] do
      for inst in instances do
        if (val.isValid inst).toOption.getD false then
          refTrue := refTrue + 1
    let t1 ← IO.monoNanosNow

    let t2 ← IO.monoNanosNow
    let mut compTrue : Nat := 0
    for _ in [:iters] do
      for inst in instances do
        if cv.isValidFast inst then
          compTrue := compTrue + 1
    let t3 ← IO.monoNanosNow

    if refTrue != compTrue then
      throw <| IO.userError s!"[{name}] aggregate count mismatch: ref={refTrue}, comp={compTrue}"
    refSamples := (t1 - t0) :: refSamples
    compSamples := (t3 - t2) :: compSamples

  return {
    name := name
    tier := tier
    iterations := iters * instances.size
    refNanos := medianOf refSamples
    compNanos := medianOf compSamples
  }

def runBench (name : String) (schemaStr : String) (instances : Array Value)
    (iters : Nat) (expectedTier? : Option String := none) : IO BenchResult := do
  let schema ← match Draft202012.parse schemaStr with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"[{name}] schema deserialization error: {e}"
  runBenchWith name (Draft202012.validator schema) (Draft202012.compile schema)
    expectedTier? instances iters

def runBenchV1 (name : String) (schemaStr : String) (instances : Array Value)
    (iters : Nat) (expectedTier? : Option String := none) : IO BenchResult := do
  let schema ← match V1.parse schemaStr with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"[{name}] V1 schema deserialization error: {e}"
  runBenchWith name (V1.validator schema) (V1.compile schema)
    expectedTier? instances iters

/-- Direct `Lean.Json` benchmark comparing:
1. Reference `val.isValid (Value.ofJson j)`
2. Compiled with conversion `cv.isValidFast (Value.ofJson j)`
3. Zero-copy direct `cv.isValidJsonFast j` (isolating the incremental `evalCompiledJson` speedup!). -/
def runJsonBench (name : String) (schemaStr : String) (jsons : Array Lean.Json)
    (iters : Nat) (trials : Nat := 5) : IO (BenchResult × BenchResult) := do
  let schema ← match Draft202012.parse schemaStr with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"[{name}] schema deserialization error: {e}"
  let val := Draft202012.validator schema
  let cv := Draft202012.compile schema
  if !cv.isUsingCompiledPath then
    throw <| IO.userError s!"[{name}] expected direct/inlined compiled path for zero-copy JSON!"

  let mut warmCount : Nat := 0
  for i in [:jsons.size] do
    let j := jsons[i]!
    let refOk := (val.isValid (Value.ofJson j)).toOption.getD false
    let convOk := cv.isValidFast (Value.ofJson j)
    let compOk := cv.isValidJsonFast j
    if refOk != compOk || convOk != compOk then
      throw <| IO.userError s!"[{name}] JSON MISMATCH on instance {i}: ref={refOk}, conv={convOk}, direct={compOk}"
    if refOk then warmCount := warmCount + 1
    if compOk then warmCount := warmCount + 1
  if warmCount % 2 != 0 then
    throw <| IO.userError s!"[{name}] JSON warmup parity mismatch!"

  let mut refSamples : List Nat := []
  let mut convSamples : List Nat := []
  let mut compSamples : List Nat := []
  for _ in [:trials] do
    let t0 ← IO.monoNanosNow
    let mut refTrue : Nat := 0
    for _ in [:iters] do
      for j in jsons do
        if (val.isValid (Value.ofJson j)).toOption.getD false then
          refTrue := refTrue + 1
    let t1 ← IO.monoNanosNow

    let t1b ← IO.monoNanosNow
    let mut convTrue : Nat := 0
    for _ in [:iters] do
      for j in jsons do
        if cv.isValidFast (Value.ofJson j) then
          convTrue := convTrue + 1
    let t1c ← IO.monoNanosNow

    let t2 ← IO.monoNanosNow
    let mut compTrue : Nat := 0
    for _ in [:iters] do
      for j in jsons do
        if cv.isValidJsonFast j then
          compTrue := compTrue + 1
    let t3 ← IO.monoNanosNow

    if refTrue != compTrue || convTrue != compTrue then
      throw <| IO.userError s!"[{name}] JSON aggregate mismatch: ref={refTrue}, conv={convTrue}, comp={compTrue}"
    refSamples := (t1 - t0) :: refSamples
    convSamples := (t1c - t1b) :: convSamples
    compSamples := (t3 - t2) :: compSamples

  let rVsRef : BenchResult := {
    name := name ++ " (vs ref + ofJson)"
    tier := "json-direct"
    iterations := iters * jsons.size
    refNanos := medianOf refSamples
    compNanos := medianOf compSamples
  }
  let rVsConv : BenchResult := {
    name := name ++ " (vs compiled + ofJson)"
    tier := "json-direct"
    iterations := iters * jsons.size
    refNanos := medianOf convSamples
    compNanos := medianOf compSamples
  }
  return (rVsRef, rVsConv)

/-! ### Benchmark 1: Regex-Heavy API Payload (`pattern` + `patternProperties` + `additionalProperties`) -/

def regexSchema : String :=
  "{
    \"type\": \"object\",
    \"properties\": {
      \"email\": { \"type\": \"string\", \"pattern\": \"^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\\\\.[a-zA-Z]{2,}$\" },
      \"created_at\": { \"type\": \"string\", \"pattern\": \"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$\" },
      \"uuid\": { \"type\": \"string\", \"pattern\": \"^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$\" }
    },
    \"patternProperties\": {
      \"^meta_[a-z0-9_]+$\": { \"type\": \"string\", \"pattern\": \"^[a-zA-Z0-9 _-]{1,64}$\" }
    },
    \"required\": [\"email\", \"created_at\", \"uuid\"],
    \"additionalProperties\": false
  }"

def regexInstances : Array Value :=
  #[
    .obj [
      ("email", .str "julian.berman+jsonschema@example.org"),
      ("created_at", .str "2026-12-13T22:04:25Z"),
      ("uuid", .str "550e8400-e29b-41d4-a716-446655440000"),
      ("meta_region", .str "us-east-1"),
      ("meta_env", .str "production"),
      ("meta_owner", .str "verification-team")
    ],
    .obj [
      ("email", .str "not-an-email"),
      ("created_at", .str "2026-12-13T22:04:25Z"),
      ("uuid", .str "550e8400-e29b-41d4-a716-446655440000"),
      ("meta_region", .str "eu-west-1")
    ],
    .obj [
      ("email", .str "alice@verified.dev"),
      ("created_at", .str "2026-01-01T00:00:00Z"),
      ("uuid", .str "12345678-1234-1234-1234-123456789abc"),
      ("meta_tag_1", .str "draft-2020-12"),
      ("meta_tag_2", .str "v1-candidate"),
      ("unexpected", .str "oops")
    ]
  ]

/-! ### Benchmark 2: Wide Objects (50 Properties + `required` + `additionalProperties: false`) -/

def buildWideSchema (n : Nat) : String :=
  let props := (List.range n).map fun i =>
    s!"\"field_{i}\": \{ \"type\": \"integer\", \"minimum\": 0, \"maximum\": 10000 }"
  let reqs := (List.range (n / 2)).map fun i => s!"\"field_{i}\""
  "{" ++
    "\"type\": \"object\"," ++
    "\"properties\": {" ++ String.intercalate "," props ++ "}," ++
    "\"required\": [" ++ String.intercalate "," reqs ++ "]," ++
    "\"additionalProperties\": false" ++
  "}"

def buildWideInstances (n : Nat) : Array Value :=
  let validFields := (List.range n).map fun i => (s!"field_{i}", Value.num (Decimal.ofInt (Int.ofNat i)))
  let reversedFields := validFields.reverse
  let invalidLast := (List.range n).map fun i =>
    (s!"field_{i}", Value.num (Decimal.ofInt (if i == n - 1 then 999999 else Int.ofNat i)))
  let extraKey := ("bogus_extra", Value.num (Decimal.ofInt 1)) :: validFields
  #[.obj validFields, .obj reversedFields, .obj invalidLast, .obj extraKey]

/-! ### Benchmark 3: Redundant / Dead-Keyword / Boolean-Wrapped & Unsatisfiable Schemas -/

def redundantSchema : String :=
  "{
    \"allOf\": [
      true,
      {
        \"not\": false,
        \"type\": \"integer\",
        \"minimum\": 0,
        \"exclusiveMinimum\": 10,
        \"maximum\": 1000,
        \"exclusiveMaximum\": 500,
        \"minLength\": 3,
        \"maxLength\": 100,
        \"pattern\": \"^[0-9]{1,4}$\",
        \"minItems\": 1,
        \"maxItems\": 10,
        \"uniqueItems\": true,
        \"minProperties\": 2,
        \"required\": [\"unused_a\", \"unused_b\"],
        \"properties\": {
          \"unused_a\": { \"type\": \"string\", \"pattern\": \"^[a-z]+$\" },
          \"unused_b\": { \"type\": \"array\", \"items\": { \"type\": \"number\" } }
        },
        \"allOf\": [
          true,
          { \"not\": false },
          { \"anyOf\": [true, { \"type\": \"string\" }] }
        ]
      }
    ]
  }"

def redundantInstances : Array Value :=
  #[
    .num (Decimal.ofInt 42),
    .num (Decimal.ofInt 10),
    .num (Decimal.ofInt 500),
    .num (Decimal.ofInt 250),
    .str "not-an-integer",
    .obj [("unused_a", .str "hello")]
  ]

/-! ### Benchmark 4: Large Arrays (200 Elements) with `contains` + `items` + Short-Circuit `oneOf` -/

def largeArraySchema : String :=
  "{
    \"type\": \"array\",
    \"items\": {
      \"oneOf\": [
        { \"type\": \"integer\", \"minimum\": 0 },
        { \"type\": \"string\", \"minLength\": 1 },
        { \"type\": \"integer\", \"maximum\": 1000 }
      ]
    },
    \"contains\": { \"type\": \"string\" }
  }"

def largeArrayInstances : Array Value :=
  let arr1 : List Value := .str "hit-early" :: (List.range 199).map (fun i => Value.num (Decimal.ofInt (Int.ofNat (i + 2000))))
  let arr2 : List Value := (List.range 200).map (fun i => Value.num (Decimal.ofInt (Int.ofNat (i + 1))))
  let arr3 : List Value := .str "first" :: .str "second" :: (List.range 198).map (fun i => Value.num (Decimal.ofInt (Int.ofNat (i + 5000))))
  #[.arr arr1, .arr arr2, .arr arr3]

/-! ### Benchmark 5: Modular `$defs` + `$ref` E-Commerce Order Payload (Verified `$ref` Inlining!) -/

def modularDefsSchema : String :=
  "{
    \"$defs\": {
      \"sku\": { \"type\": \"string\", \"pattern\": \"^[A-Z]{3}-[0-9]{4}$\" },
      \"money\": {
        \"type\": \"object\",
        \"properties\": {
          \"amount\": { \"type\": \"number\", \"minimum\": 0 },
          \"currency\": { \"type\": \"string\", \"enum\": [\"USD\", \"EUR\", \"GBP\"] }
        },
        \"required\": [\"amount\", \"currency\"],
        \"additionalProperties\": false
      },
      \"address\": {
        \"type\": \"object\",
        \"properties\": {
          \"street\": { \"type\": \"string\", \"minLength\": 1 },
          \"city\": { \"type\": \"string\", \"minLength\": 1 },
          \"postal\": { \"type\": \"string\", \"pattern\": \"^[0-9]{5}(-[0-9]{4})?$\" },
          \"country\": { \"type\": \"string\", \"minLength\": 2, \"maxLength\": 2 }
        },
        \"required\": [\"street\", \"city\", \"postal\", \"country\"],
        \"additionalProperties\": false
      },
      \"lineItem\": {
        \"type\": \"object\",
        \"properties\": {
          \"sku\": { \"$ref\": \"#/$defs/sku\" },
          \"quantity\": { \"type\": \"integer\", \"minimum\": 1 },
          \"unitPrice\": { \"$ref\": \"#/$defs/money\" }
        },
        \"required\": [\"sku\", \"quantity\", \"unitPrice\"],
        \"additionalProperties\": false
      }
    },
    \"type\": \"object\",
    \"properties\": {
      \"orderId\": { \"type\": \"string\", \"pattern\": \"^ORD-[0-9]{6}$\" },
      \"shipping\": { \"$ref\": \"#/$defs/address\" },
      \"billing\": { \"$ref\": \"#/$defs/address\" },
      \"total\": { \"$ref\": \"#/$defs/money\" },
      \"items\": { \"type\": \"array\", \"minItems\": 1, \"items\": { \"$ref\": \"#/$defs/lineItem\" } }
    },
    \"required\": [\"orderId\", \"shipping\", \"billing\", \"total\", \"items\"],
    \"additionalProperties\": false
  }"

def modularDefsInstances : Array Value :=
  let addr : Value := .obj [
    ("street", .str "123 Lambda Way"),
    ("city", .str "Cambridge"),
    ("postal", .str "02139-1234"),
    ("country", .str "US")
  ]
  let mkItem (i : Nat) : Value := .obj [
    ("sku", .str s!"ABC-{1000 + i}"),
    ("quantity", .num (Decimal.ofInt (Int.ofNat (i % 5 + 1)))),
    ("unitPrice", .obj [("amount", .num (Decimal.mk 1999 2)), ("currency", .str "USD")])
  ]
  let validOrder : Value := .obj [
    ("orderId", .str "ORD-123456"),
    ("shipping", addr),
    ("billing", addr),
    ("total", .obj [("amount", .num (Decimal.mk 9995 2)), ("currency", .str "USD")]),
    ("items", .arr ((List.range 12).map mkItem))
  ]
  let badSkuOrder : Value := .obj [
    ("orderId", .str "ORD-123456"),
    ("shipping", addr),
    ("billing", addr),
    ("total", .obj [("amount", .num (Decimal.mk 1999 2)), ("currency", .str "USD")]),
    ("items", .arr [
      mkItem 0, mkItem 1,
      .obj [
        ("sku", .str "bad-sku"),
        ("quantity", .num (Decimal.ofInt 1)),
        ("unitPrice", .obj [("amount", .num (Decimal.mk 1999 2)), ("currency", .str "USD")])
      ]
    ])
  ]
  let badPostalOrder : Value := .obj [
    ("orderId", .str "ORD-999999"),
    ("shipping", .obj [("street", .str "1 Main"), ("city", .str "NYC"), ("postal", .str "INVALID"), ("country", .str "US")]),
    ("billing", addr),
    ("total", .obj [("amount", .num (Decimal.mk 500 2)), ("currency", .str "EUR")]),
    ("items", .arr [mkItem 0])
  ]
  #[validOrder, badSkuOrder, badPostalOrder]

/-! ### Benchmark 6: Large `uniqueItems` (400 Nested Objects — Verified $O(n)$ `allUniqueFast`) -/

def uniqueItemsSchema : String :=
  "{ \"type\": \"array\", \"uniqueItems\": true }"

def uniqueItemsInstances : Array Value :=
  let mkObj (i : Nat) : Value := .obj [
    ("id", .num (Decimal.ofNat i)),
    ("meta", .obj [("tag", .str s!"item-{i}"), ("active", .bool (i % 2 == 0))])
  ]
  let allDistinct := (List.range 400).map mkObj
  let dupAtEnd := allDistinct ++ [.obj [("meta", .obj [("active", .bool true), ("tag", .str "item-0")]), ("id", .num (Decimal.mk 0 2))]]
  #[.arr allDistinct, .arr dupAtEnd]

/-! ### Benchmark 7: Large `enum` (1,000 Entries — Verified $O(1)$ Tag-Partitioned HashSet) -/

def buildLargeEnumSchema (n : Nat) : String :=
  let entries := (List.range n).map fun i => s!"\"code_{i}\""
  "{ \"enum\": [" ++ String.intercalate "," entries ++ "] }"

def buildLargeEnumInstances (n : Nat) : Array Value :=
  #[
    .str s!"code_{n - 1}",
    .str s!"code_{n / 2}",
    .str "code_missing_9999",
    .num (Decimal.ofNat 42)
  ]

/-! ### Benchmark 8: Recursive `$ref` Binary Tree (Verified Node-Table IR `CompiledProgram`) -/

def recursiveTreeSchema : String :=
  "{
    \"$defs\": {
      \"node\": {
        \"type\": \"object\",
        \"properties\": {
          \"val\": { \"type\": \"integer\", \"minimum\": 0 },
          \"left\": { \"$ref\": \"#/$defs/node\" },
          \"right\": { \"$ref\": \"#/$defs/node\" }
        },
        \"required\": [\"val\"],
        \"additionalProperties\": false
      }
    },
    \"$ref\": \"#/$defs/node\"
  }"

def mkTree : Nat → Nat → Value
  | 0, k => .obj [("val", .num (Decimal.ofNat k))]
  | d + 1, k => .obj [
      ("val", .num (Decimal.ofNat k)),
      ("left", mkTree d (2 * k + 1)),
      ("right", mkTree d (2 * k + 2))
    ]

def mkBadTree : Nat → Nat → Value
  | 0, _ => .obj [("val", .str "bad-leaf")]
  | d + 1, k => .obj [
      ("val", .num (Decimal.ofNat k)),
      ("left", mkTree d (2 * k + 1)),
      ("right", mkBadTree d (2 * k + 2))
    ]

def recursiveTreeInstances : Array Value :=
  #[mkTree 6 0, mkBadTree 6 0]

/-! ### Benchmark 9: `unevaluatedProperties` + `allOf` + `$defs` (Verified Node-Table IR `LocalTrack`) -/

def unevalPropsSchema : String :=
  "{
    \"$defs\": {
      \"base\": {
        \"type\": \"object\",
        \"properties\": {
          \"id\": { \"type\": \"integer\", \"minimum\": 1 },
          \"kind\": { \"type\": \"string\", \"enum\": [\"event\", \"metric\", \"trace\"] }
        },
        \"required\": [\"id\", \"kind\"]
      }
    },
    \"allOf\": [
      { \"$ref\": \"#/$defs/base\" },
      {
        \"properties\": {
          \"ts\": { \"type\": \"integer\", \"minimum\": 0 },
          \"service\": { \"type\": \"string\", \"minLength\": 1 }
        },
        \"patternProperties\": {
          \"^attr_[a-z]+$\": { \"type\": \"string\" }
        },
        \"required\": [\"ts\", \"service\"]
      }
    ],
    \"unevaluatedProperties\": false
  }"

def unevalPropsInstances : Array Value :=
  #[
    .obj [
      ("id", .num (Decimal.ofNat 1001)),
      ("kind", .str "trace"),
      ("ts", .num (Decimal.ofNat 1734200000)),
      ("service", .str "checkout-api"),
      ("attr_region", .str "us-east"),
      ("attr_env", .str "prod")
    ],
    .obj [
      ("id", .num (Decimal.ofNat 1002)),
      ("kind", .str "metric"),
      ("ts", .num (Decimal.ofNat 1734200001)),
      ("service", .str "auth-api"),
      ("rogue_key", .str "should-fail-uneval")
    ]
  ]

/-! ### Benchmark 10: Adversarial ReDoS (`^(a+)+b$`) + Extreme-Exponent `Decimal` DoS (`1e-1000000`) -/

def dosSafetySchema : String :=
  "{
    \"type\": \"object\",
    \"properties\": {
      \"text\": { \"type\": \"string\", \"pattern\": \"^(a+)+b$\" },
      \"tiny\": { \"type\": \"number\", \"minimum\": 0, \"exclusiveMaximum\": 1 }
    },
    \"required\": [\"text\", \"tiny\"]
  }"

def dosSafetyInstances : Array Value :=
  let a28 := String.ofList (List.replicate 28 'a')
  let tinyNum := Decimal.mk 1 1000000 -- 1e-1000000: O(1) comparison without 10^1000000 allocation!
  #[
    .obj [("text", .str (a28 ++ "b")), ("tiny", .num tinyNum)],
    .obj [("text", .str (a28 ++ "c")), ("tiny", .num tinyNum)],
    .obj [("text", .str (a28 ++ "b")), ("tiny", .num (Decimal.mk (-1) 1000000))]
  ]

/-! ### Benchmark 13: Self-Recursive `"$ref": "#"` Linked List (Tier-3 Node-Table IR) -/

def selfRecListSchema : String :=
  "{
    \"type\": \"object\",
    \"properties\": {
      \"value\": { \"type\": \"integer\", \"minimum\": 0 },
      \"next\": { \"$ref\": \"#\" }
    },
    \"required\": [\"value\"],
    \"additionalProperties\": false
  }"

def mkLinkedList : Nat → Value
  | 0 => .obj [("value", .num 0)]
  | n + 1 => .obj [("value", .num (Decimal.ofNat (n + 1))), ("next", mkLinkedList n)]

def mkBadLinkedList : Nat → Value
  | 0 => .obj [("value", .str "bad")]
  | n + 1 => .obj [("value", .num (Decimal.ofNat (n + 1))), ("next", mkBadLinkedList n)]

def selfRecListInstances : Array Value :=
  #[mkLinkedList 80, mkBadLinkedList 80]

/-! ### Benchmark 14: O(1) `minLength: 1` on 64KB Strings + `multipleOf: 3e-100000000` -/

def strAndMultSchema : String :=
  "{
    \"type\": \"object\",
    \"properties\": {
      \"body\": { \"type\": \"string\", \"minLength\": 1 },
      \"step\": { \"type\": \"number\", \"multipleOf\": 3e-100000000 }
    },
    \"required\": [\"body\", \"step\"]
  }"

def strAndMultInstances : Array Value :=
  let bigStr := String.ofList (List.replicate 65536 'x')
  #[
    .obj [("body", .str bigStr), ("step", .num 9)],
    .obj [("body", .str bigStr), ("step", .num 1)],
    .obj [("body", .str ""), ("step", .num 9)]
  ]

end Bench

def main : IO UInt32 := do
  IO.println "=== Jsonschema Formally Verified Optimizer Benchmarks ==="
  IO.println "  (Median of 5 trials | Reference Validator vs Verified CompiledValidator)"
  IO.println ""
  let wide50Schema := Bench.buildWideSchema 50
  let wide50Vals := Bench.buildWideInstances 50
  let wide50Jsons := wide50Vals.map Value.toJson
  let (jsonVsRef, jsonVsConv) ← Bench.runJsonBench
    "8. Direct Lean.Json zero-copy validation (wide 50-key objects)"
    wide50Schema wide50Jsons 150
  let results : List Bench.BenchResult := [
    ← Bench.runBench "1. Regex-heavy payload (pattern + patternProperties)"
        Bench.regexSchema Bench.regexInstances 150 (some "direct"),
    ← Bench.runBench "2. Wide objects (50 properties + additionalProperties: false)"
        wide50Schema wide50Vals 150 (some "direct"),
    ← Bench.runBench "3. Redundant bounds, dead keywords & boolean wrappers"
        Bench.redundantSchema Bench.redundantInstances 800 (some "direct"),
    ← Bench.runBench "4. Large arrays (200 items, contains + oneOf short-circuit)"
        Bench.largeArraySchema Bench.largeArrayInstances 80 (some "direct"),
    ← Bench.runBench "5. Modular $defs/$ref order payload (verified $ref inlining)"
        Bench.modularDefsSchema Bench.modularDefsInstances 120 (some "inlined"),
    ← Bench.runBench "6. Large uniqueItems (400 nested objects, O(n) allUniqueFast)"
        Bench.uniqueItemsSchema Bench.uniqueItemsInstances 4 (some "direct"),
    ← Bench.runBench "7. Large enum (1,000 entries, O(1) tag-partitioned HashSet)"
        (Bench.buildLargeEnumSchema 1000) (Bench.buildLargeEnumInstances 1000) 200 (some "direct"),
    jsonVsRef,
    jsonVsConv,
    ← Bench.runBench "9. Recursive $ref binary tree (127 nodes, verified node-table IR)"
        Bench.recursiveTreeSchema Bench.recursiveTreeInstances 40 (some "table-ir"),
    ← Bench.runBench "10. unevaluatedProperties + allOf + $defs (verified node-table IR)"
        Bench.unevalPropsSchema Bench.unevalPropsInstances 250 (some "table-ir"),
    ← Bench.runBench "11. Adversarial ReDoS (^(a+)+b$) + Decimal 1e-1000000 DoS"
        Bench.dosSafetySchema Bench.dosSafetyInstances 100 (some "direct"),
    ← Bench.runBenchV1 "12. V1 dialect order payload (verified $ref inlining)"
        Bench.modularDefsSchema Bench.modularDefsInstances 120 (some "inlined"),
    ← Bench.runBench "13. Self-recursive '$ref': '#' linked list (80 nodes, node-table IR)"
        Bench.selfRecListSchema Bench.selfRecListInstances 60 (some "table-ir"),
    ← Bench.runBench "14. O(1) minLength:1 on 64KB string + multipleOf:3e-100000000"
        Bench.strAndMultSchema Bench.strAndMultInstances 200 (some "direct")
  ]
  for r in results do
    IO.println s!"  {r.name} [{r.tier}]"
    IO.println s!"    evals: {r.iterations} | ref: {Bench.formatMs r.refNanos} ({Bench.formatNsPerOp r.refNanos r.iterations}) | compiled: {Bench.formatMs r.compNanos} ({Bench.formatNsPerOp r.compNanos r.iterations}) | speedup: {Bench.formatSpeedup r.refNanos r.compNanos}"
  IO.println ""
  IO.println s!"All {results.length} benchmark suites verified 100% identical between reference and compiled validators."
  return 0
