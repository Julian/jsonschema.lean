import Jsonschema

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-!
# JSON Schema Test Suite Runner

Runs:
1. Draft 2020-12 required validation tests (`tests/draft2020-12/*.json`)
2. Draft 2020-12 optional validation tests (`bignum`, `float-overflow`, `anchor`, `dynamicRef`,
   `id`, `no-schema`, `non-bmp-regex`, `refOfUnknownKeyword`, `unknownKeyword`, `ecmascript-regex`)
3. v1 required validation tests (`tests/v1/*.json`)
4. v1 optional validation tests (`bignum`, `float-overflow`, `format-annotation`, `anchor`,
   `dynamicRef`, `id`, `non-bmp-regex`, `refOfUnknownKeyword`, `unknownKeyword`, `ecmascript-regex`)
5. Annotations test suite (`annotations/tests/*.json`) for BOTH Draft 2020-12 and v1!
6. JSON Referencing Test Suite (`Tests/referencing-suite/tests/json-schema-draft-2020-12`,
   including required, `optional/should`, and `optional/may`)!
-/

namespace SuiteRunner

structure Stats where
  passed : Nat := 0
  failed : Nat := 0
  directFastChecked : Nat := 0
  inlinedFastChecked : Nat := 0
  tableFastChecked : Nat := 0
  fallbackChecked : Nat := 0
  diffFailed : Nat := 0
  typedSchemas : Nat := 0
  typedFailed : Nat := 0
  failures : Array String := #[]
  deriving Inhabited

def Stats.recordPass (st : Stats) : Stats :=
  { st with passed := st.passed + 1 }

def Stats.recordDirectFastPass (st : Stats) : Stats :=
  { st with directFastChecked := st.directFastChecked + 1 }

def Stats.recordInlinedFastPass (st : Stats) : Stats :=
  { st with inlinedFastChecked := st.inlinedFastChecked + 1 }

def Stats.recordTableFastPass (st : Stats) : Stats :=
  { st with tableFastChecked := st.tableFastChecked + 1 }

def Stats.recordFallbackPass (st : Stats) : Stats :=
  { st with fallbackChecked := st.fallbackChecked + 1 }

def Stats.recordTypedPass (st : Stats) : Stats :=
  { st with typedSchemas := st.typedSchemas + 1 }

def Stats.recordTypedFail (st : Stats) (msg : String) : Stats :=
  { st with typedFailed := st.typedFailed + 1, failed := st.failed + 1, failures := st.failures.push msg }

def Stats.recordDiffFail (st : Stats) (msg : String) : Stats :=
  { st with diffFailed := st.diffFailed + 1, failed := st.failed + 1, failures := st.failures.push msg }

def Stats.recordFail (st : Stats) (msg : String) : Stats :=
  { st with failed := st.failed + 1, failures := st.failures.push msg }

def Stats.merge (a b : Stats) : Stats :=
  { passed := a.passed + b.passed
    failed := a.failed + b.failed
    directFastChecked := a.directFastChecked + b.directFastChecked
    inlinedFastChecked := a.inlinedFastChecked + b.inlinedFastChecked
    tableFastChecked := a.tableFastChecked + b.tableFastChecked
    fallbackChecked := a.fallbackChecked + b.fallbackChecked
    diffFailed := a.diffFailed + b.diffFailed
    typedSchemas := a.typedSchemas + b.typedSchemas
    typedFailed := a.typedFailed + b.typedFailed
    failures := a.failures ++ b.failures }

/-- Load all remote schemas under `remotesDir` mapped to `http://localhost:1234/<rel>`. -/
def loadRemotes (remotesDir : System.FilePath) : IO (Registry × List String) := do
  let files ← remotesDir.walkDir
  let mut items : List (String × Specification × Value) := []
  let mut parseErrors : List String := []
  let prefixStr := remotesDir.toString ++ "/"
  for f in files do
    let isDir ← f.isDir
    if !isDir && f.extension == some "json" then
      let full := f.toString
      let rel :=
        if full.startsWith prefixStr then (full.drop prefixStr.length).toString
        else full
      let uri := "http://localhost:1234/" ++ rel
      let content ← IO.FS.readFile f
      match Value.parse content with
      | .ok val =>
        let spec :=
          if rel.startsWith "v1/" then Specification.v1
          else Specification.draft202012
        items := (uri, spec, val) :: items
      | .error err =>
        parseErrors := s!"failed to parse remote {f}: {err}" :: parseErrors
  return (Registry.standardMetaschemas.withResources items, parseErrors)

/-- Run a single JSON Schema Test Suite validation file. -/
def runValidationFile (reg : Registry) (spec : Specification) (label : String)
    (path : System.FilePath) : IO Stats := do
  let content ← IO.FS.readFile path
  match Value.parse content with
  | .error err =>
    return Stats.recordFail {} s!"[{label}] parse error in {path}: {err}"
  | .ok (.arr groups) =>
    let mut st : Stats := {}
    for g in groups do
      match g with
      | .obj gfs =>
        let gDesc := match Value.lookupField gfs "description" with
          | some (.str s) => s | _ => "<no description>"
        match Value.lookupField gfs "schema", Value.lookupField gfs "tests" with
        | some schemaVal, some (.arr tests) =>
          -- Strictly deserialize into the dialect-specific schema type (`Draft202012.Schema` or `V1.Schema`)
          match DialectSchema.fromValue spec.dialect schemaVal with
          | .error err =>
            st := st.recordTypedFail s!"[{label}] {path.fileName.getD ""}: '{gDesc}' typed schema deserialization error: {err}"
          | .ok ds =>
            -- Verify non-lossy deserialization (`ds.toValue.eqvB schemaVal`) & round-trip!
            match DialectSchema.fromValue spec.dialect ds.toValue with
            | .error err =>
              st := st.recordTypedFail s!"[{label}] {path.fileName.getD ""}: '{gDesc}' round-trip fromValue(toValue) failed: {err}"
            | .ok ds2 =>
              if ds.toValue.eqvB schemaVal && ds2.toValue.eqvB ds.toValue then
                st := st.recordTypedPass
              else
                st := st.recordTypedFail s!"[{label}] {path.fileName.getD ""}: '{gDesc}' round-trip toValue mismatch with original schema!"
            let validator := Validator.fromDialectSchema ds spec reg
            let compiled := CompiledValidator.fromValidator validator
            let vocabs := validator.rootCtx.spec.vocabularies
            let rootSchema := validator.rootResource.schema
            let isDirectFast := !rootSchema.mayNeedAnnotations && noSubVocabSwitch rootSchema
            let simplifiedCore? :=
              if isDirectFast && vocabs.validation && vocabs.applicator then
                some (simplify rootSchema)
              else none
            -- Exercise dialect simplifiers unconditionally on EVERY schema (direct, inlined, AND fallback,
            -- including $ref, unevaluated*, and custom metaschema vocabularies!)
            let simpDs : DialectSchema :=
              match ds with
              | .draft202012 d => .draft202012 (Draft202012.simplify d)
              | .v1 d => .v1 (V1.simplify d)
            let simpValidator := Validator.fromDialectSchema simpDs spec reg
            for t in tests do
              match t with
              | .obj tfs =>
                let tDesc := match Value.lookupField tfs "description" with
                  | some (.str s) => s | _ => "<no test desc>"
                match Value.lookupField tfs "data", Value.lookupField tfs "valid" with
                | some dataVal, some (.bool expected) =>
                  match validator.isValid dataVal with
                  | .error err =>
                    st := st.recordFail s!"[{label}] {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ERROR: {err}"
                  | .ok actual =>
                    if actual == expected then
                      st := st.recordPass
                    else
                      st := st.recordFail s!"[{label}] {path.fileName.getD ""} :: {gDesc} :: {tDesc} => expected {expected}, got {actual}"
                    -- Differential check: `Draft202012.simplify` / `V1.simplify` must preserve validity on EVERY test!
                    match simpValidator.isValid dataVal with
                    | .ok simpValRes =>
                      if simpValRes != actual then
                        st := st.recordDiffFail s!"[{label}] DIALECT SIMPLIFY MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}, dialectSimp={simpValRes}"
                    | .error err =>
                      st := st.recordDiffFail s!"[{label}] DIALECT SIMPLIFY ERROR {path.fileName.getD ""} :: {gDesc} :: {tDesc}: {err}"
                    -- Differential testing of `CompiledValidator.isValid` & `isValidJson` across ALL tests (fast, inlined, AND fallback!)
                    let dataJson := dataVal.toJson
                    let jsonCheckOk :=
                      checkJsonWF dataJson &&
                      match compiled.isValidJson dataJson with
                      | .ok jRes => jRes == actual
                      | .error _ => false
                    -- Also verify direct `Lean.Json.parse` output (bypassing `Value.toJson`)!
                    let rawJsonOk :=
                      match Lean.Json.parse dataVal.compress with
                      | .ok rawJ =>
                        checkJsonWF rawJ &&
                        match compiled.isValidJson rawJ with
                        | .ok jRes => jRes == actual
                        | .error _ => false
                      | .error _ => false
                    if !jsonCheckOk || !rawJsonOk then
                      st := st.recordDiffFail s!"[{label}] JSON DIFF MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}"
                    if compiled.isUsingFastPath then
                      match compiled.isValid dataVal with
                      | .error err =>
                        st := st.recordDiffFail s!"[{label}] COMPILED FAST ERROR {path.fileName.getD ""} :: {gDesc} :: {tDesc}: {err}"
                      | .ok compRes =>
                        if isDirectFast then
                          let fastRes := evalFastNoAnnot vocabs rootSchema dataVal
                          let simpRes := match simplifiedCore? with
                            | some ss => evalFastNoAnnot vocabs ss dataVal
                            | none => actual
                          let dSimpRes :=
                            if vocabs.validation && vocabs.applicator then
                              evalFastNoAnnot vocabs simpDs.toCore dataVal
                            else actual
                          if fastRes == actual && compRes == actual && simpRes == actual && dSimpRes == actual then
                            st := st.recordDirectFastPass
                          else
                            st := st.recordDiffFail s!"[{label}] DIFF MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}, fast={fastRes}, simp={simpRes}, dSimp={dSimpRes}, compiled={compRes}"
                        else if compiled.isUsingTablePath then
                          -- Verified node-table IR path (recursive `$ref`, large DAG `$defs`, or local `unevaluated*`)!
                          if compRes == actual then
                            st := st.recordTableFastPass
                          else
                            st := st.recordDiffFail s!"[{label}] TABLE-IR DIFF MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}, compiled={compRes}"
                        else
                          -- `$defs`/`$ref`-inlined compiled fast path!
                          if compRes == actual then
                            st := st.recordInlinedFastPass
                          else
                            st := st.recordDiffFail s!"[{label}] INLINED DIFF MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}, compiled={compRes}"
                    else
                      -- Fallback path differential check (`compiled.isValid` must also agree with `validator.isValid`!)
                      match compiled.isValid dataVal with
                      | .ok compRes =>
                        if compRes == actual then
                          st := st.recordFallbackPass
                        else
                          st := st.recordDiffFail s!"[{label}] FALLBACK DIFF MISMATCH {path.fileName.getD ""} :: {gDesc} :: {tDesc} => ref={actual}, compiled={compRes}"
                      | .error err =>
                        st := st.recordDiffFail s!"[{label}] FALLBACK ERROR {path.fileName.getD ""} :: {gDesc} :: {tDesc}: {err}"
                | _, _ =>
                  st := st.recordFail s!"[{label}] malformed test in {path}: {gDesc}"
              | _ =>
                st := st.recordFail s!"[{label}] non-object test in {path}: {gDesc}"
        | _, _ =>
          st := st.recordFail s!"[{label}] malformed group in {path}: {gDesc}"
      | _ =>
        st := st.recordFail s!"[{label}] non-object group in {path}"
    return st
  | .ok _ =>
    return Stats.recordFail {} s!"[{label}] expected JSON array in {path}"

/-- Run all required `.json` files directly inside `dir` (non-recursive). -/
def runRequiredDir (reg : Registry) (spec : Specification) (label : String)
    (dir : System.FilePath) : IO Stats := do
  let entries ← dir.readDir
  let mut sorted := entries.toList.filter (fun e => e.path.extension == some "json")
  sorted := sorted.mergeSort (fun a b => a.fileName < b.fileName)
  let mut total : Stats := {}
  for e in sorted do
    let isDir ← e.path.isDir
    if !isDir then
      let s ← runValidationFile reg spec label e.path
      total := total.merge s
  return total

/-- Run a selected list of optional test files in `optDir`. -/
def runOptionalFiles (reg : Registry) (spec : Specification) (label : String)
    (optDir : System.FilePath) (fileNames : List String) : IO Stats := do
  let mut total : Stats := {}
  for fname in fileNames do
    let p := optDir / fname
    if ← p.pathExists then
      let s ← runValidationFile reg spec label p
      total := total.merge s
    else
      total := total.recordFail s!"[{label}] missing optional test file: {p}"
  return total

/-! ### Annotations Test Suite Runner -/

/-- Parse and evaluate a `compatibility` constraint string (see `annotations/README.md`). -/
def isCompatible (compat? : Option String) (dialectVer : Nat) : Bool :=
  match compat? with
  | none => true
  | some s =>
    let parts := s.splitOn ","
    parts.all fun raw =>
      let p := raw.trimAscii.toString
      if p.startsWith "<=" then
        match (p.drop 2).toString.toNat? with
        | some n => dialectVer ≤ n
        | none => false
      else if p.startsWith "<" then
        match (p.drop 1).toString.toNat? with
        | some n => dialectVer < n
        | none => false
      else if p.startsWith ">=" then
        match (p.drop 2).toString.toNat? with
        | some n => dialectVer ≥ n
        | none => false
      else if p.startsWith "=" then
        match (p.drop 1).toString.toNat? with
        | some n => dialectVer == n
        | none => false
      else
        match p.toNat? with
        | some n => dialectVer ≥ n
        | none => false

/-- Normalize an expected schema location key from the annotation test suite
(which may be a document-relative pointer like `#/$defs/numberList/$defs/itemType`)
into its canonical schema location URI per Core §12.2. -/
def canonicalizeExpectedKey (val : Validator) (spec : Specification) (k : String) : String :=
  if k.startsWith "#" then
    match val.registry.resolveRef val.rootCtx.dynamicScope spec.dialect k with
    | some t => t.schemaLocation
    | none => k
  else k

/-- Check whether an actual list of `(schemaLoc, value)` annotations matches the expected object map
(including verifying EVERY actual entry's value, so duplicate keys with bogus values cannot pass). -/
def annotationsMatch (val : Validator) (spec : Specification)
    (actual : List (String × Value)) (expected : List (String × Value)) : Bool :=
  let expCanon := expected.map fun (ek, ev) => (canonicalizeExpectedKey val spec ek, ev)
  let allExpectedPresent := expCanon.all fun (ek, ev) =>
    actual.any fun (ak, av) => ak == ek && av.eqvB ev
  let allActualExpected := actual.all fun (ak, av) =>
    expCanon.any fun (ek, ev) => ek == ak && av.eqvB ev
  allExpectedPresent && allActualExpected

def runAnnotationsFile (baseReg : Registry) (spec : Specification) (dialectVer : Nat)
    (label : String) (path : System.FilePath) : IO Stats := do
  let content ← IO.FS.readFile path
  match Value.parse content with
  | .error err =>
    return Stats.recordFail {} s!"[{label}] parse error in {path}: {err}"
  | .ok (.obj rootFs) =>
    match Value.lookupField rootFs "suite" with
    | some (.arr suite) =>
      let mut st : Stats := {}
      for tc in suite do
        match tc with
        | .obj tcFs =>
          let compat? := match Value.lookupField tcFs "compatibility" with
            | some (.str s) => some s | _ => none
          if !isCompatible compat? dialectVer then
            continue
          let desc := match Value.lookupField tcFs "description" with
            | some (.str s) => s | _ => "<no desc>"
          -- Load externalSchemas if present
          let reg :=
            match Value.lookupField tcFs "externalSchemas" with
            | some (.obj extFs) =>
              extFs.foldl (fun r (u, v) => r.withResource u spec v) baseReg
            | _ => baseReg
          match Value.lookupField tcFs "schema", Value.lookupField tcFs "tests" with
          | some schemaVal, some (.arr tests) =>
            match DialectSchema.fromValue spec.dialect schemaVal with
            | .error err =>
              st := st.recordTypedFail s!"[{label}] {path.fileName.getD ""} :: {desc} => typed schema error: {err}"
            | .ok ds =>
              if ds.toValue.eqvB schemaVal then
                st := st.recordTypedPass
              else
                st := st.recordTypedFail s!"[{label}] {path.fileName.getD ""} :: {desc} => annotation schema toValue mismatch!"
              let validator := Validator.fromDialectSchema ds spec reg
              for t in tests do
                match t with
                | .obj tFs =>
                  match Value.lookupField tFs "instance", Value.lookupField tFs "assertions" with
                  | some instVal, some (.arr assertions) =>
                    match validator.evaluate instVal with
                    | .error err =>
                      st := st.recordFail s!"[{label}] {path.fileName.getD ""} :: {desc} => eval error: {err}"
                    | .ok out =>
                      for a in assertions do
                        match a with
                        | .obj aFs =>
                          match Value.lookupField aFs "location", Value.lookupField aFs "keyword",
                                Value.lookupField aFs "expected" with
                          | some (.str locStr), some (.str kw), some (.obj expFs) =>
                            match JsonPointer.parse locStr with
                            | .error err =>
                              st := st.recordFail s!"[{label}] bad pointer '{locStr}': {err}"
                            | .ok ptr =>
                              let act := Annotation.filterAt out.annotations ptr kw
                              if annotationsMatch validator spec act expFs then
                                st := st.recordPass
                              else
                                let actStr := toString (Value.obj act)
                                let expStr := toString (Value.obj expFs)
                                st := st.recordFail s!"[{label}] {path.fileName.getD ""} :: {desc} @ loc='{locStr}' kw='{kw}' => expected {expStr}, got {actStr}"
                          | _, _, _ =>
                            st := st.recordFail s!"[{label}] malformed assertion in {path}: {desc}"
                        | _ =>
                          st := st.recordFail s!"[{label}] non-object assertion in {path}: {desc}"
                  | _, _ =>
                    st := st.recordFail s!"[{label}] malformed annotation test in {path}: {desc}"
                | _ =>
                  st := st.recordFail s!"[{label}] non-object annotation test in {path}: {desc}"
          | _, _ =>
            st := st.recordFail s!"[{label}] malformed test case in {path}: {desc}"
        | _ =>
          st := st.recordFail s!"[{label}] non-object test case in {path}"
      return st
    | _ => return Stats.recordFail {} s!"[{label}] missing 'suite' array in {path}"
  | .ok _ => return Stats.recordFail {} s!"[{label}] expected root object in {path}"

def runAnnotationsDir (baseReg : Registry) (spec : Specification) (dialectVer : Nat)
    (label : String) (dir : System.FilePath) : IO Stats := do
  let entries ← dir.readDir
  let mut sorted := entries.toList.filter (fun e => e.path.extension == some "json")
  sorted := sorted.mergeSort (fun a b => a.fileName < b.fileName)
  let mut total : Stats := {}
  for e in sorted do
    let isDir ← e.path.isDir
    if !isDir then
      let s ← runAnnotationsFile baseReg spec dialectVer label e.path
      total := total.merge s
  return total

/-! ### JSON Referencing Test Suite Runner (`python-jsonschema/referencing-suite`) -/

/-- Recursively run a single referencing-suite test object (and any chained `then` tests),
verifying `Registry.lookup` on all targets AND cross-checking `Registry.resolveRef` on all
error cases and schema-valued (boolean/object) targets. -/
partial def runReferencingTest (reg : Registry) (spec : Specification) (label : String)
    (fileName : String) (idxDesc : String) (scope : DynamicScope) (testVal : Value) : Stats :=
  match testVal with
  | .obj tFs =>
    match Value.lookupField tFs "ref" with
    | some (.str refStr) =>
      let res? := reg.lookup scope refStr
      let refRes? := reg.resolveRef scope spec.dialect refStr
      let expectErr :=
        match Value.lookupField tFs "error" with
        | some (.bool true) => true
        | _ => false
      if expectErr then
        match res?, refRes? with
        | none, none => Stats.recordPass {}
        | some res, _ =>
          Stats.recordFail {}
            s!"[{label}] {fileName} :: {idxDesc} (ref='{refStr}') => expected error, lookup got {toString res.raw}"
        | none, some refRes =>
          Stats.recordFail {}
            s!"[{label}] {fileName} :: {idxDesc} (ref='{refStr}') => expected error, resolveRef got {toString refRes.raw}"
      else
        match Value.lookupField tFs "target" with
        | some expectedTarget =>
          match res? with
          | none =>
            Stats.recordFail {}
              s!"[{label}] {fileName} :: {idxDesc} (ref='{refStr}') => expected {toString expectedTarget}, got error/none"
          | some res =>
            let isSchemaVal := match expectedTarget with | .bool _ | .obj _ => true | _ => false
            let refAgreeOk :=
              if isSchemaVal then
                match refRes? with
                | some r => r.raw.eqvB expectedTarget && r.baseUri == res.baseUri
                | none => false
              else
                refRes?.isNone
            let st0 :=
              if res.raw.eqvB expectedTarget && refAgreeOk then
                Stats.recordPass {}
              else if !res.raw.eqvB expectedTarget then
                Stats.recordFail {}
                  s!"[{label}] {fileName} :: {idxDesc} (ref='{refStr}') => expected {toString expectedTarget}, got {toString res.raw}"
              else
                Stats.recordFail {}
                  s!"[{label}] {fileName} :: {idxDesc} (ref='{refStr}') => resolveRef disagreed with lookup!"
            match Value.lookupField tFs "then" with
            | some thenVal =>
              st0.merge (runReferencingTest reg spec label fileName s!"{idxDesc} -> then" res.dynamicScope thenVal)
            | none => st0
        | none =>
          Stats.recordFail {} s!"[{label}] {fileName} :: {idxDesc} => missing 'target' and 'error'"
    | _ =>
      Stats.recordFail {} s!"[{label}] {fileName} :: {idxDesc} => missing string 'ref'"
  | _ =>
    Stats.recordFail {} s!"[{label}] {fileName} :: {idxDesc} => non-object test entry"

/-- Run a single `referencing-suite` JSON test file. -/
def runReferencingFile (spec : Specification) (label : String)
    (path : System.FilePath) : IO Stats := do
  let fileName := path.fileName.getD path.toString
  let content ← IO.FS.readFile path
  match Value.parse content with
  | .error err =>
    return Stats.recordFail {} s!"[{label}] parse error in {path}: {err}"
  | .ok (.obj rootFs) =>
    match Value.lookupField rootFs "registry", Value.lookupField rootFs "tests" with
    | some (.obj regFs), some (.arr tests) =>
      let items := regFs.map fun (u, v) => (u, spec, v)
      let reg := Registry.empty.withResources items
      let mut st : Stats := {}
      let mut idx : Nat := 0
      for t in tests do
        let scope : DynamicScope :=
          match t with
          | .obj tFs =>
            match Value.lookupField tFs "base_uri" with
            | some (.str baseUri) => DynamicScope.singleton (Url.RFC3986.normalizeBase baseUri) spec
            | _ => ⟨[]⟩
          | _ => ⟨[]⟩
        st := st.merge (runReferencingTest reg spec label fileName s!"test[{idx}]" scope t)
        idx := idx + 1
      return st
    | _, _ =>
      return Stats.recordFail {} s!"[{label}] missing 'registry' object or 'tests' array in {path}"
  | .ok _ =>
    return Stats.recordFail {} s!"[{label}] expected root object in {path}"

/-- Run all `.json` files directly inside `dir` as `referencing-suite` tests. -/
def runReferencingDir (spec : Specification) (label : String)
    (dir : System.FilePath) : IO Stats := do
  if !(← dir.pathExists) then
    return Stats.recordFail {} s!"[{label}] missing referencing-suite directory: {dir}"
  let entries ← dir.readDir
  let mut sorted := entries.toList.filter (fun e => e.path.extension == some "json")
  sorted := sorted.mergeSort (fun a b => a.fileName < b.fileName)
  let mut total : Stats := {}
  for e in sorted do
    let isDir ← e.path.isDir
    if !isDir then
      let s ← runReferencingFile spec label e.path
      total := total.merge s
  return total

end SuiteRunner

def main (args : List String) : IO UInt32 := do
  let suiteRoot : System.FilePath :=
    match args with
    | p :: _ => p
    | [] => "Tests/JSON-Schema-Test-Suite"
  let refSuiteRoot : System.FilePath :=
    match args with
    | _ :: r :: _ => r
    | _ => "Tests/referencing-suite"
  let (reg, remoteErrors) ← SuiteRunner.loadRemotes (suiteRoot / "remotes")
  let mut totalFailed := 0
  for err in remoteErrors do
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: {err}"

  let opt2020 := [
    "bignum.json", "float-overflow.json",
    "anchor.json", "dynamicRef.json", "id.json", "no-schema.json",
    "non-bmp-regex.json", "refOfUnknownKeyword.json", "unknownKeyword.json",
    "ecmascript-regex.json"
  ]
  let optV1 := [
    "bignum.json", "float-overflow.json", "format-annotation.json",
    "anchor.json", "dynamicRef.json", "id.json",
    "non-bmp-regex.json", "refOfUnknownKeyword.json", "unknownKeyword.json",
    "ecmascript-regex.json"
  ]

  let s2020Req ← SuiteRunner.runRequiredDir reg Specification.draft202012 "draft2020-12"
    (suiteRoot / "tests" / "draft2020-12")
  let s2020Opt ← SuiteRunner.runOptionalFiles reg Specification.draft202012 "draft2020-12/optional"
    (suiteRoot / "tests" / "draft2020-12" / "optional") opt2020
  let sV1Req ← SuiteRunner.runRequiredDir reg Specification.v1 "v1"
    (suiteRoot / "tests" / "v1")
  let sV1Opt ← SuiteRunner.runOptionalFiles reg Specification.v1 "v1/optional"
    (suiteRoot / "tests" / "v1" / "optional") optV1
  let sAnnot2020 ← SuiteRunner.runAnnotationsDir reg Specification.draft202012 2020
    "annotations/draft2020-12" (suiteRoot / "annotations" / "tests")
  let sAnnotV1 ← SuiteRunner.runAnnotationsDir reg Specification.v1 9999
    "annotations/v1" (suiteRoot / "annotations" / "tests")
  let ref2020Root := refSuiteRoot / "tests" / "json-schema-draft-2020-12"
  let sRef2020Req ← SuiteRunner.runReferencingDir Specification.draft202012
    "referencing/draft2020-12" ref2020Root
  let sRef2020Should ← SuiteRunner.runReferencingDir Specification.draft202012
    "referencing/draft2020-12/optional/should" (ref2020Root / "optional" / "should")
  let sRef2020May ← SuiteRunner.runReferencingDir Specification.draft202012
    "referencing/draft2020-12/optional/may" (ref2020Root / "optional" / "may")

  let suites := [
    ("Draft 2020-12 (required)  ", s2020Req),
    ("Draft 2020-12 (optional)  ", s2020Opt),
    ("v1 (required)             ", sV1Req),
    ("v1 (optional)             ", sV1Opt),
    ("Annotations (2020-12)     ", sAnnot2020),
    ("Annotations (v1)          ", sAnnotV1),
    ("Referencing (2020-12)     ", sRef2020Req),
    ("Referencing (2020 should) ", sRef2020Should),
    ("Referencing (2020 may)    ", sRef2020May)
  ]

  let mut totalPassed := 0
  let mut totalDirectFast := 0
  let mut totalInlinedFast := 0
  let mut totalTableFast := 0
  let mut totalFallback := 0
  let mut totalDiffFailed := 0
  let mut totalTyped := 0
  let mut totalTypedFailed := 0
  let mut totalNegativePassed := 0
  -- Verify all bundled official Draft 2020-12 and v1 metaschemas strictly deserialize and round-trip
  for (uri, rawStr) in Metaschemas.allRaw do
    let d := if uri.startsWith "https://json-schema.org/v1" then Dialect.v1 else Dialect.draft202012
    match Value.parse rawStr with
    | .error err =>
      totalTypedFailed := totalTypedFailed + 1
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: bundled metaschema '{uri}' failed JSON parse: {err}"
    | .ok rawVal =>
      match DialectSchema.fromValue d rawVal with
      | .ok ds =>
        if ds.toValue.eqvB rawVal then
          totalTyped := totalTyped + 1
        else
          totalTypedFailed := totalTypedFailed + 1
          totalFailed := totalFailed + 1
          IO.println s!"    FAIL: bundled metaschema '{uri}' round-trip toValue mismatch!"
      | .error err =>
        totalTypedFailed := totalTypedFailed + 1
        totalFailed := totalFailed + 1
        IO.println s!"    FAIL: bundled metaschema '{uri}' failed strict deserialization: {err}"

  -- Verify strict deserialization rejects malformed schemas across Draft 2020-12 and v1
  -- (parse raw JSON first so JSON syntax typos cannot silently false-pass as schema rejections!)
  let negativeSchemas : List (String × Dialect × String) := [
    ("multipleOf = 0", .draft202012, "{\"multipleOf\": 0}"),
    ("multipleOf < 0", .v1, "{\"multipleOf\": -2.5}"),
    ("empty allOf", .draft202012, "{\"allOf\": []}"),
    ("empty anyOf", .v1, "{\"anyOf\": []}"),
    ("empty type array", .draft202012, "{\"type\": []}"),
    ("duplicate type array", .draft202012, "{\"type\": [\"string\", \"string\"]}"),
    ("duplicate required", .v1, "{\"required\": [\"a\", \"a\"]}"),
    ("invalid regex pattern", .draft202012, "{\"pattern\": \"[unclosed\"}"),
    ("invalid 2020-12 $anchor", .draft202012, "{\"$anchor\": \"123bad\"}"),
    ("2020-12 $id non-empty fragment", .draft202012, "{\"$id\": \"https://example.com/a#frag\"}"),
    ("v1 $id trailing #", .v1, "{\"$id\": \"https://example.com/a#\"}"),
    ("v1 $schema with #", .v1, "{\"$schema\": \"https://json-schema.org/v1#\"}"),
    ("v1 $dynamicRef with URI base", .v1, "{\"$dynamicRef\": \"https://example.com/a#meta\"}"),
    ("wrong type for minimum", .draft202012, "{\"minimum\": \"ten\"}"),
    ("negative minLength", .draft202012, "{\"minLength\": -1}"),
    ("negative minItems", .v1, "{\"minItems\": -3}"),
    ("negative minProperties", .draft202012, "{\"minProperties\": -2}"),
    ("fractional minLength", .draft202012, "{\"minLength\": 1.5}")
  ]
  for (desc, d, rawStr) in negativeSchemas do
    match Value.parse rawStr with
    | .error err =>
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: negative schema test '{desc}' has invalid JSON fixture: {err}"
    | .ok rawVal =>
      match DialectSchema.fromValue d rawVal with
      | .error _ => totalNegativePassed := totalNegativePassed + 1
      | .ok _ =>
        totalTypedFailed := totalTypedFailed + 1
        totalFailed := totalFailed + 1
        IO.println s!"    FAIL: malformed schema '{desc}' unexpectedly accepted!"

  -- Runtime negative & regression tests (unguarded cycles, unresolved refs, bad pointers, v1 $vocabulary, dialect simplify safety)
  let containsSubstr (haystack needle : String) : Bool :=
    (haystack.splitOn needle).length ≥ 2
  let expectEvalError (label : String) (spec : Specification) (schemaStr : String) (inst : Value)
      (expectedSubstr : String) : IO Bool := do
    match CompiledValidator.fromString schemaStr spec reg with
    | .error err =>
      IO.println s!"    FAIL: negative runtime test '{label}' failed to parse/compile fixture: {err}"
      return false
    | .ok cv =>
      match cv.isValid inst with
      | .error err =>
        if containsSubstr err expectedSubstr then
          return true
        else
          IO.println s!"    FAIL: negative runtime test '{label}' returned unexpected error '{err}' (expected substring '{expectedSubstr}')"
          return false
      | .ok b =>
        IO.println s!"    FAIL: negative runtime test '{label}' unexpectedly returned .ok {b}!"
        return false
  let negRuntimeCases : List (String × Specification × String × Value × String) := [
    ("unguarded self $ref cycle", Specification.draft202012, "{\"$ref\": \"#\"}", .null, "limit"),
    ("unguarded mutual $defs cycle", Specification.draft202012,
      "{\"$defs\": {\"a\": {\"$ref\": \"#/$defs/b\"}, \"b\": {\"$ref\": \"#/$defs/a\"}}, \"$ref\": \"#/$defs/a\"}", .null, "limit"),
    ("unresolved $ref", Specification.draft202012, "{\"$ref\": \"#/$defs/missing\"}", .null, "unresolved"),
    ("unresolved $dynamicRef", Specification.v1, "{\"$dynamicRef\": \"#missingAnchor\"}", .null, "unresolved"),
    ("unresolved remote $ref", Specification.draft202012, "{\"$ref\": \"https://example.invalid/nope.json\"}", .null, "unresolved")
  ]
  for (desc, sp, sStr, inst, substr) in negRuntimeCases do
    if ← expectEvalError desc sp sStr inst substr then
      totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1

  -- Malformed JSON Pointers must error
  for badPtr in ["no-leading-slash", "/~2", "/~"] do
    match JsonPointer.parse badPtr with
    | .error _ => totalNegativePassed := totalNegativePassed + 1
    | .ok _ =>
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: JsonPointer.parse unexpectedly accepted '{badPtr}'!"

  -- Invalid root value must NOT return a stale cached resource from `Registry.prepareRoot`
  let cachedReg := reg.withResource "https://example.com/cached" Specification.draft202012 (.bool true)
  match cachedReg.prepareRoot "https://example.com/cached" Specification.draft202012 (.num (Decimal.ofNat 42)) with
  | none => totalNegativePassed := totalNegativePassed + 1
  | some _ =>
    totalFailed := totalFailed + 1
    IO.println "    FAIL: Registry.prepareRoot returned stale cached resource for invalid numeric schema!"

  -- Dialect simplifiers (BOTH Draft 2020-12 and V1) must NOT break `unevaluatedProperties` + double negation!
  let unevalNotNot := "{\"not\": {\"not\": {\"properties\": {\"a\": true}}}, \"unevaluatedProperties\": false}"
  match Draft202012.parse unevalNotNot with
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: parse 2020-12 unevaluatedProperties regression schema failed: {err}"
  | .ok ds =>
    let origRes := (Draft202012.compile ds).isValid (.obj [("a", .num (Decimal.ofNat 1))])
    let simpRes := (Draft202012.compile (Draft202012.simplify ds)).isValid (.obj [("a", .num (Decimal.ofNat 1))])
    match origRes, simpRes with
    | .ok false, .ok false =>
      totalNegativePassed := totalNegativePassed + 1
    | _, _ =>
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: Draft202012.simplify altered unevaluatedProperties+not(not)! orig={origRes}, simp={simpRes}"
  match V1.parse unevalNotNot with
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: parse v1 unevaluatedProperties regression schema failed: {err}"
  | .ok ds =>
    let origRes := (V1.compile ds).isValid (.obj [("a", .num (Decimal.ofNat 1))])
    let simpRes := (V1.compile (V1.simplify ds)).isValid (.obj [("a", .num (Decimal.ofNat 1))])
    match origRes, simpRes with
    | .ok false, .ok false =>
      totalNegativePassed := totalNegativePassed + 1
    | _, _ =>
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: V1.simplify altered unevaluatedProperties+not(not)! orig={origRes}, simp={simpRes}"

  -- V1 must treat `$vocabulary` as an unknown annotation (NOT disable validation vocabulary!)
  match Value.parse "{\"$id\": \"https://example.com/v1-meta-test\", \"$vocabulary\": {\"https://json-schema.org/draft/2020-12/vocab/core\": true}}" with
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: parse v1 $vocabulary metaschema failed: {err}"
  | .ok metaVal =>
    let v1Reg := reg.withResource "https://example.com/v1-meta-test" Specification.v1 metaVal
    match CompiledValidator.fromString "{\"$schema\": \"https://example.com/v1-meta-test\", \"type\": \"integer\"}" Specification.v1 v1Reg with
    | .error err =>
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: compile v1 schema using v1 metaschema with $vocabulary failed: {err}"
    | .ok cv =>
      match cv.isValid (.str "not-an-int"), cv.isValid (.num (Decimal.ofNat 42)) with
      | .ok false, .ok true =>
        totalNegativePassed := totalNegativePassed + 1
      | r1, r2 =>
        totalFailed := totalFailed + 1
        IO.println s!"    FAIL: v1 metaschema erroneously interpreted $vocabulary! str={r1}, int={r2}"

  -- P1 Review Regressions (Critical #1-#7):
  -- 1. Single-node self-recursive `"$ref": "#"` compiles to Tier-3 `isUsingTablePath = true`
  let selfRecSchema := "{\"type\": \"object\", \"properties\": {\"v\": {\"type\": \"integer\"}, \"next\": {\"$ref\": \"#\"}}, \"required\": [\"v\"]}"
  match CompiledValidator.fromString selfRecSchema Specification.draft202012 reg with
  | .ok cv =>
    let good := Value.obj [("v", .num 1), ("next", .obj [("v", .num 2)])]
    let bad := Value.obj [("v", .num 1), ("next", .obj [("v", .str "no")])]
    if cv.isUsingTablePath && cv.isValidFast good && !cv.isValidFast bad then
      totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: self-recursive $ref '#' failed table-ir check (table={cv.isUsingTablePath})"
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: compile self-recursive schema failed: {err}"

  -- 2. Exponential `$defs` DAG aborts inlining cleanly and compiles to Tier-3 `isUsingTablePath = true`
  let dagDefs := (List.range 16).map fun i =>
    if i == 15 then s!"\"d{i}\": \{ \"type\": \"integer\" }"
    else s!"\"d{i}\": \{ \"allOf\": [\{ \"$ref\": \"#/$defs/d{i + 1}\" }, \{ \"$ref\": \"#/$defs/d{i + 1}\" }] }"
  let dagSchema := "{\"$defs\": {" ++ String.intercalate "," dagDefs ++ "}, \"$ref\": \"#/$defs/d0\"}"
  match CompiledValidator.fromString dagSchema Specification.draft202012 reg with
  | .ok cv =>
    if cv.isUsingTablePath && cv.isValidFast (.num 42) && !cv.isValidFast (.str "no") then
      totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: exponential $defs DAG failed table-ir routing (table={cv.isUsingTablePath})"
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: compile exponential $defs DAG failed: {err}"

  -- 3. Huge flat JSON array (50,000 items) converts via `Value.ofJson` without stack overflow
  let hugeArr := Lean.Json.arr ((Array.range 50000).map fun i => Lean.Json.num (Lean.JsonNumber.fromNat i))
  match Value.ofJson hugeArr with
  | .arr xs =>
    if xs.length == 50000 then totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1
      IO.println s!"    FAIL: Value.ofJson 50k array wrong length {xs.length}"
  | _ =>
    totalFailed := totalFailed + 1
    IO.println "    FAIL: Value.ofJson 50k array returned non-array"

  -- 4. Deep wide nested `Value.eqvB` (depth 4 × 10 keys) runs fast without O(8^d) size blowup
  let rec mkWideNested : Nat → Value
    | 0 => .num 1
    | d + 1 => .obj ((List.range 10).map fun i => (s!"k{i}", mkWideNested d))
  let w1 := mkWideNested 4
  let w2 := mkWideNested 4
  if w1.eqvB w2 then totalNegativePassed := totalNegativePassed + 1
  else
    totalFailed := totalFailed + 1
    IO.println "    FAIL: wide nested Value.eqvB returned false on identical objects"

  -- 5. Extreme-exponent `multipleOf: 3e-100000000` and `minLength: 0e-1000000000` DoS safety
  match CompiledValidator.fromString "{\"multipleOf\": 3e-100000000}" Specification.draft202012 reg with
  | .ok cv =>
    if cv.isValidFast (.num 3) && !cv.isValidFast (.num 1) && cv.isValidFast (.num (Decimal.ofInt (-6))) then
      totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1
      IO.println "    FAIL: extreme-exponent multipleOf gave wrong result"
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: compile extreme-exponent multipleOf failed: {err}"

  match CompiledValidator.fromString "{\"type\": \"string\", \"minLength\": 0e-1000000000}" Specification.draft202012 reg with
  | .ok cv =>
    if cv.isValidFast (.str "") && cv.isValidFast (.str "ok") then
      totalNegativePassed := totalNegativePassed + 1
    else
      totalFailed := totalFailed + 1
      IO.println "    FAIL: extreme-exponent 0e-1000000000 minLength gave wrong result"
  | .error err =>
    totalFailed := totalFailed + 1
    IO.println s!"    FAIL: compile 0e-1000000000 minLength failed: {err}"

  -- 6. Regex zero-state huge quantifier, lone surrogate, and lookahead ReDoS regressions
  let a30c := String.ofList (List.replicate 30 'a') ++ "c"
  if Regex.test "(){100000000}" "abc" &&
     Regex.test "(?:){100000000,}" "abc" &&
     !Regex.test "\\uD800" "\x00" &&
     !Regex.test "[\\uD800-\\uDFFF]" "\x00" &&
     Regex.test "[^\\uD800-\\uDFFF]" "z" &&
     !Regex.test "(?=a)(a+)+b" a30c then
    totalNegativePassed := totalNegativePassed + 1
  else
    totalFailed := totalFailed + 1
    IO.println "    FAIL: regex adversarial regression failed"

  -- 7. Kernel-transparent `Registry.standardMetaschemas` vs verbatim `Metaschemas.allRaw` consistency
  let mut metaschemasOk := true
  for (uri, rawStr) in Metaschemas.allRaw do
    let spec :=
      if uri.startsWith "https://json-schema.org/v1" then Specification.v1
      else Specification.draft202012
    match Value.parse rawStr with
    | .error err =>
      metaschemasOk := false
      IO.println s!"    FAIL: Metaschemas.allRaw parse error for {uri}: {err}"
    | .ok parsedVal =>
      match Resource.crawl uri spec parsedVal, Registry.standardMetaschemas.resources.get? uri with
      | some (parsed, embedded), some pre =>
        let anchorsMatch :=
          pre.anchors.size == parsed.anchors.size &&
          parsed.anchors.toList.all fun (k, pt) =>
            match pre.anchors.get? k with
            | some t => t.pointer == pt.pointer && t.raw.eqvB pt.raw
            | none => false
        let dynAnchorsMatch :=
          pre.dynamicAnchors.size == parsed.dynamicAnchors.size &&
          parsed.dynamicAnchors.toList.all fun (k, pt) =>
            match pre.dynamicAnchors.get? k with
            | some t => t.pointer == pt.pointer && t.raw.eqvB pt.raw
            | none => false
        if !(embedded.isEmpty && pre.contents.eqvB parsed.contents &&
             pre.baseUri == parsed.baseUri && pre.spec == parsed.spec &&
             anchorsMatch && dynAnchorsMatch) then
          metaschemasOk := false
          IO.println s!"    FAIL: standardMetaschemas mismatch vs Metaschemas.allRaw for {uri}"
      | _, _ =>
        metaschemasOk := false
        IO.println s!"    FAIL: missing crawled/pre-built metaschema resource for {uri}"
  if metaschemasOk then
    totalNegativePassed := totalNegativePassed + 1
  else
    totalFailed := totalFailed + 1

  IO.println "=== JSON Schema Test Suite Results ==="
  for (name, st) in suites do
    totalPassed := totalPassed + st.passed
    totalFailed := totalFailed + st.failed
    totalDirectFast := totalDirectFast + st.directFastChecked
    totalInlinedFast := totalInlinedFast + st.inlinedFastChecked
    totalTableFast := totalTableFast + st.tableFastChecked
    totalFallback := totalFallback + st.fallbackChecked
    totalDiffFailed := totalDiffFailed + st.diffFailed
    totalTyped := totalTyped + st.typedSchemas
    totalTypedFailed := totalTypedFailed + st.typedFailed
    IO.println s!"  {name}: {st.passed} passed, {st.failed} failed"
    for f in st.failures do
      IO.println s!"    FAIL: {f}"

  if totalInlinedFast == 0 then
    totalFailed := totalFailed + 1
    IO.println "    FAIL: expected at least 1 inlined-$ref fast-path differential check, got 0!"
  if totalTableFast == 0 then
    totalFailed := totalFailed + 1
    IO.println "    FAIL: expected at least 1 node-table IR fast-path differential check, got 0!"

  IO.println s!"TOTAL: {totalPassed} passed, {totalFailed} failed"
  IO.println s!"STRICT DIALECT SCHEMA DESERIALIZATION & ROUND-TRIP: {totalTyped} passed, {totalTypedFailed} failed"
  IO.println s!"NEGATIVE & REGRESSION TESTS: {totalNegativePassed} passed"
  IO.println s!"VERIFIED OPTIMIZER DIFFERENTIAL CHECKS: {totalDirectFast} direct-fast + {totalInlinedFast} inlined-fast + {totalTableFast} table-fast + {totalFallback} fallback ({totalDirectFast + totalInlinedFast + totalTableFast + totalFallback} total), {totalDiffFailed} mismatches"
  if totalFailed == 0 && totalDiffFailed == 0 && totalTypedFailed == 0 then return 0 else return 1
