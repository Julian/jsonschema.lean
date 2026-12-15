module

public import Jsonschema.Optimize.CompiledIR
public import Jsonschema.Optimize.NodeTable

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval

/-!
# Production Compiled Validator API (Automatic Multi-Tier Verified Dispatch)

`CompiledValidator` automatically selects the fastest formally verified execution tier for any
JSON Schema `Validator`:

1. **Direct Compiled Fast IR (`CompiledSchema`)** — for annotation-free schemas
   (`mayNeedAnnotations = false ∧ noSubVocabSwitch = true`): zero annotations, compiler-simplified
   AST, compact leaf variants, bitmask `type`, `O(1)` `enum`, `O(1)` UTF-8 length bounds,
   pre-compiled Thompson-NFA regexes, single-pass object field scans, and direct zero-copy
   `Lean.Json` evaluation (`evalCompiledJson`).
2. **Verified `$ref`-Inlined Fast IR (`CompiledSchema`)** — for acyclic local `#/$defs/<name>`
   schemas whose simplified inlined AST stays within `maxInlinedSize` (`≤ 2048`): same zero-copy
   `CompiledSchema` engine after verified inlining (`inlineLocalDefs`).
3. **Verified Node-Table IR (`CompiledProgram`)** — for **guarded recursive `$ref` schemas**
   (`#` and `#/$defs/<name>` cycles through child applicators), **large DAG `$defs` schemas**,
   and schemas using **local `unevaluatedProperties` / `unevaluatedItems`** (with or without local
   `$ref`s): flat `Array TableNode` with zero-allocation bitmask/range `LocalTrack` annotation
   tracking and compile-time cycle-freedom rank certificates (`computeRanks` / `checkProgramRanks`),
   formally proved 100% equivalent to `Spec.Validates` (`evalProgram_iff_validates`).
4. **Reference Specification Evaluator Fallback (`Validator`)** — transparently used for external
   remote URIs, `$dynamicRef`, non-root `$id`/`$schema` switches, unknown keywords with
   annotations, or unguarded cycles (which cleanly report a depth limit error).

Across ALL four tiers, `CompiledValidator.fromValidator_isValid_sound` and
`CompiledValidator.fromValidator_isValidJson_sound` unconditionally guarantee 100% agreement with
the full declarative specification `Spec.Validates`.
-/

structure CompiledValidator where
  fallback : Validator
  fastCompiled : Option CompiledSchema
  fastTable : Option CompiledProgram := none

namespace CompiledValidator

/-- Maximum simplified inlined AST size budget before choosing the node-table IR. -/
def maxInlinedSize : Nat := 2048

def fromValidator (val : Validator) : CompiledValidator :=
  let s := val.rootResource.schema
  let vocabs := val.rootCtx.spec.vocabularies
  if !s.mayNeedAnnotations && noSubVocabSwitch s then
    { fallback := val, fastCompiled := some (compilePure vocabs s), fastTable := none }
  else if vocabs.core then
    let curBase := val.rootCtx.dynamicScope.currentBaseUri
    match val.registry.resources.get? curBase with
    | some res =>
      if res.baseUri == curBase && decide (res.spec = val.rootCtx.spec) &&
          Schema.structEq res.schema s then
        let inlined? :=
          if vocabs.applicator then
            match inlineLocalDefs s with
            | some inlined =>
              let inlined' := maybeSimplifyForCompile vocabs inlined
              if inlined'.size ≤ maxInlinedSize then
                some (compileNode vocabs inlined')
              else none
            | none => none
          else none
        match inlined? with
        | some cs => { fallback := val, fastCompiled := some cs, fastTable := none }
        | none =>
          { fallback := val, fastCompiled := none, fastTable := compileProgram vocabs s }
      else if s.isSelfContained && noSubDialectSwitch s then
        { fallback := val, fastCompiled := none, fastTable := compileProgram vocabs s }
      else
        { fallback := val, fastCompiled := none, fastTable := none }
    | none =>
      if s.isSelfContained && noSubDialectSwitch s then
        { fallback := val, fastCompiled := none, fastTable := compileProgram vocabs s }
      else
        { fallback := val, fastCompiled := none, fastTable := none }
  else
    { fallback := val, fastCompiled := none, fastTable := none }

def fromValue (schemaVal : Value) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Except String CompiledValidator :=
  (Validator.fromValue schemaVal spec registry rootUri).map fromValidator

def fromJson (schemaJson : Lean.Json) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Except String CompiledValidator :=
  fromValue (Value.ofJson schemaJson) spec registry rootUri

def fromString (schemaStr : String) (spec : Specification := Specification.draft202012)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : Except String CompiledValidator := do
  let v ← Value.parse schemaStr
  fromValue v spec registry rootUri

/-- Total constructor: compile a strictly typed `DialectSchema` into a `CompiledValidator`. -/
def fromDialectSchema (ds : DialectSchema)
    (spec : Specification := ds.specification)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : CompiledValidator :=
  fromValidator (Validator.fromDialectSchema ds spec registry rootUri)

/-- Total constructor: compile a typed `Draft202012.Schema` into a `CompiledValidator`. -/
def fromDraft202012 (schema : Draft202012.Schema)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : CompiledValidator :=
  fromValidator (Validator.fromDraft202012 schema registry rootUri)

/-- Total constructor: compile a typed `V1.Schema` into a `CompiledValidator`. -/
def fromV1 (schema : V1.Schema)
    (registry : Registry := Registry.standardMetaschemas)
    (rootUri : String := "") : CompiledValidator :=
  fromValidator (Validator.fromV1 schema registry rootUri)

/-- Fast boolean validation using the verified compiled IR (direct, inlined, or node-table) when available. -/
def isValid (cv : @& CompiledValidator) (inst : @& Value) : Except String Bool :=
  match cv.fastCompiled with
  | some cs => .ok (evalCompiled cs inst)
  | none =>
    match cv.fastTable with
    | some prog => .ok (evalProgram prog inst)
    | none => cv.fallback.isValid inst

/-- Direct fast boolean check (returns `false` on invalid instance, runtime resolution error,
or step-limit exhaustion on Tier-4 fallback). -/
def isValidFast (cv : @& CompiledValidator) (inst : @& Value) : Bool :=
  match cv.fastCompiled with
  | some cs => evalCompiled cs inst
  | none =>
    match cv.fastTable with
    | some prog => evalProgram prog inst
    | none => (cv.fallback.isValid inst).toOption.getD false

/-- Direct `Lean.Json` validation: zero-copy `evalCompiledJson` on Tiers 1–2 (`CompiledSchema`),
and `evalProgram` / fallback on Tiers 3–4.
**Precondition**: `j` must be a well-formed `Lean.Json` (`JsonWF j` — automatically satisfied by
`Lean.Json.parse`, `Lean.Json.mkObj`, `Value.toJson`, `Lean.ToJson`, and `json%`). -/
def isValidJson (cv : @& CompiledValidator) (j : @& Lean.Json) : Except String Bool :=
  match cv.fastCompiled with
  | some cs => .ok (evalCompiledJson cs j)
  | none =>
    match cv.fastTable with
    | some prog => .ok (evalProgram prog (Value.ofJson j))
    | none => cv.fallback.isValid (Value.ofJson j)

/-- Direct fast boolean check on a well-formed `Lean.Json` (`JsonWF j`), without `Value.ofJson`
conversion on Tiers 1–2 (`CompiledSchema`). -/
def isValidJsonFast (cv : @& CompiledValidator) (j : @& Lean.Json) : Bool :=
  match cv.fastCompiled with
  | some cs => evalCompiledJson cs j
  | none =>
    match cv.fastTable with
    | some prog => evalProgram prog (Value.ofJson j)
    | none => (cv.fallback.isValid (Value.ofJson j)).toOption.getD false

/-- True whenever ANY verified compiled fast tier (direct, `$ref`-inlined, or node-table IR) is active. -/
def isUsingFastPath (cv : CompiledValidator) : Bool :=
  cv.fastCompiled.isSome || cv.fastTable.isSome

/-- True when the direct or `$ref`-inlined `CompiledSchema` IR is active. -/
def isUsingCompiledPath (cv : CompiledValidator) : Bool :=
  cv.fastCompiled.isSome

/-- True when the verified `CompiledProgram` node-table IR is active (recursive `$ref`, large DAG, or local `unevaluated*`). -/
def isUsingTablePath (cv : CompiledValidator) : Bool :=
  cv.fastTable.isSome

/-- Detailed evaluation returning full structured errors & collected annotations. -/
def evaluate (cv : CompiledValidator) (inst : Value) (maxDepthPerNode : Nat := 128) :
    Except String EvalOutcome :=
  cv.fallback.evaluate inst maxDepthPerNode

/-- Soundness & completeness of `CompiledValidator.fromValidator` on the direct fast path. -/
theorem fromValidator_fast_iff_validates (val : Validator) (v : Value)
    (hno : val.rootResource.schema.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch val.rootResource.schema = true) :
    (fromValidator val).isValid v = .ok true ↔ Validates val.registry val.rootCtx val.rootResource.schema v := by
  simp only [fromValidator, isValid, hno, hns, Bool.not_false, Bool.and_self, ↓reduceIte, Except.ok.injEq]
  exact evalCompiled_iff_validates val.registry val.rootCtx val.rootResource.schema v hno hns

/-- Soundness & completeness of `CompiledValidator.fromValidator` on the `$ref`-inlined fast path. -/
theorem fromValidator_inlined_iff_validates (val : Validator) (v : Value)
    {res : Resource} {inlined : Schema}
    (hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri = some res)
    (hbase : res.baseUri = val.rootCtx.dynamicScope.currentBaseUri)
    (hschema : res.schema = val.rootResource.schema)
    (hspec : res.spec = val.rootCtx.spec)
    (hcore : val.rootCtx.spec.vocabularies.core = true)
    (happ : val.rootCtx.spec.vocabularies.applicator = true)
    (hinl : inlineLocalDefs val.rootResource.schema = some inlined)
    (hsize : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize) :
    (fromValidator val).isValid v = .ok true ↔
      Validates val.registry val.rootCtx val.rootResource.schema v := by
  unfold fromValidator isValid
  dsimp only
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp only [hdirect, ↓reduceIte, Except.ok.injEq]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdirect
    exact evalCompiled_iff_validates val.registry val.rootCtx val.rootResource.schema v hdirect.1 hdirect.2
  · have hseq : Schema.structEq res.schema val.rootResource.schema = true :=
      (Schema.structEq_iff _ _).mpr hschema
    simp only [hdirect, Bool.false_eq_true, ↓reduceIte, hcore, happ, hget, hbase,
      hspec, beq_self_eq_true, decide_true, Bool.and_self, hseq, hinl, hsize, Except.ok.injEq]
    exact evalCompiled_inlineLocalDefs_iff_validates hget hbase hschema hspec rfl hcore happ hinl v

/-- Soundness & completeness of `CompiledValidator.fromValidator` whenever the node-table IR
`compileProgram` succeeds (covers recursive `$ref`s, large DAG `$defs`, and local `unevaluated*`). -/
theorem fromValidator_table_iff_validates (val : Validator) (v : Value)
    {res : Resource} {prog : CompiledProgram}
    (hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri = some res)
    (hbase : res.baseUri = val.rootCtx.dynamicScope.currentBaseUri)
    (hschema : res.schema = val.rootResource.schema)
    (hspec : res.spec = val.rootCtx.spec)
    (hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema = some prog) :
    (fromValidator val).isValid v = .ok true ↔
      Validates val.registry val.rootCtx val.rootResource.schema v := by
  have hcore : val.rootCtx.spec.vocabularies.core = true := by
    unfold compileProgram at hprog
    cases hc : val.rootCtx.spec.vocabularies.core with
    | true => rfl
    | false => simp [hc] at hprog
  unfold fromValidator isValid
  dsimp only
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp only [hdirect, ↓reduceIte, Except.ok.injEq]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdirect
    exact evalCompiled_iff_validates val.registry val.rootCtx val.rootResource.schema v hdirect.1 hdirect.2
  · have hseq : Schema.structEq res.schema val.rootResource.schema = true :=
      (Schema.structEq_iff _ _).mpr hschema
    simp only [hdirect, Bool.false_eq_true, ↓reduceIte, hcore, hget, hbase,
      hspec, beq_self_eq_true, decide_true, Bool.and_self, hseq]
    cases happ : val.rootCtx.spec.vocabularies.applicator with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hprog, Except.ok.injEq]
      exact evalProgram_iff_validates hget hbase hschema hspec rfl hprog v
    | true =>
      simp only [↓reduceIte]
      cases hinl : inlineLocalDefs val.rootResource.schema with
      | none =>
        simp only [hprog, Except.ok.injEq]
        exact evalProgram_iff_validates hget hbase hschema hspec rfl hprog v
      | some inlined =>
        dsimp only
        by_cases hsz : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize
        · simp only [hsz, ↓reduceIte, Except.ok.injEq]
          exact evalCompiled_inlineLocalDefs_iff_validates hget hbase hschema hspec rfl hcore happ hinl v
        · simp only [hsz, ↓reduceIte, hprog, Except.ok.injEq]
          exact evalProgram_iff_validates hget hbase hschema hspec rfl hprog v

private theorem fallback_isValid_sound (val : Validator) (v : Value) (b : Bool)
    (h : val.isValid v = .ok b) :
    b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema v := by
  unfold Validator.isValid Validator.evaluate at h
  cases hdyn : evalDynamic val.registry val.rootCtx val.rootResource.schema v 128 with
  | err _ => simp [hdyn, Except.map] at h
  | outOfFuel => simp [hdyn, Except.map] at h
  | ok out =>
    simp only [hdyn, Except.map, Except.ok.injEq] at h
    subst h
    exact evalDynamic_valid_iff val.registry val.rootCtx val.rootResource.schema v 128 out hdyn

/--
**Unified Unconditional `CompiledValidator` Soundness Theorem**:
Across ALL four execution tiers — (1) direct compiled fast path, (2) `$ref`-inlined compiled
fast path, (3) node-table IR (recursive `$ref`, large DAG `$defs`, local `unevaluated*`), and
(4) dynamic reference-evaluator fallback — whenever `(fromValidator val).isValid v` returns
`.ok b`, `b = true` holds if and only if the full declarative specification `Spec.Validates`
holds! Requires **zero** side conditions on `val` or `v`.
-/
theorem fromValidator_isValid_sound (val : Validator) (v : Value) (b : Bool)
    (h : (fromValidator val).isValid v = .ok b) :
    b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema v := by
  unfold fromValidator isValid at h
  dsimp only at h
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp only [hdirect, ↓reduceIte, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdirect
    exact evalCompiled_iff_validates val.registry val.rootCtx val.rootResource.schema v hdirect.1 hdirect.2
  · simp only [hdirect, Bool.false_eq_true, ↓reduceIte] at h
    cases hcore : val.rootCtx.spec.vocabularies.core with
    | false =>
      simp only [hcore, Bool.false_eq_true, ↓reduceIte] at h
      exact fallback_isValid_sound val v b h
    | true =>
      simp only [hcore, ↓reduceIte] at h
      cases hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri with
      | none =>
        simp only [hget] at h
        by_cases hsc : (val.rootResource.schema.isSelfContained && noSubDialectSwitch val.rootResource.schema) = true
        · simp only [hsc, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hsc
          cases hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema with
          | none => rw [hprog] at h; exact fallback_isValid_sound val v b h
          | some prog =>
            rw [hprog] at h; injection h with hb; subst hb
            exact evalProgram_iff_validates_of_selfContained hsc.1 hsc.2 hprog v
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
          exact fallback_isValid_sound val v b h
      | some res =>
        simp only [hget] at h
        by_cases hcond : (res.baseUri == val.rootCtx.dynamicScope.currentBaseUri &&
            decide (res.spec = val.rootCtx.spec) &&
            Schema.structEq res.schema val.rootResource.schema) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hbase, hspec⟩, hseq⟩
          have hschema : res.schema = val.rootResource.schema := (Schema.structEq_iff _ _).mp hseq
          have hTableFallback :
              (match compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema with
               | some prog => Except.ok (evalProgram prog v)
               | none => val.isValid v) = .ok b →
              (b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema v) := by
            intro ht
            cases hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema with
            | none =>
              rw [hprog] at ht
              exact fallback_isValid_sound val v b ht
            | some prog =>
              rw [hprog] at ht
              injection ht with hb
              subst hb
              exact evalProgram_iff_validates hget hbase hschema hspec rfl hprog v
          cases happ : val.rootCtx.spec.vocabularies.applicator with
          | false =>
            simp only [happ, Bool.false_eq_true, ↓reduceIte] at h
            exact hTableFallback h
          | true =>
            simp only [happ, ↓reduceIte] at h
            cases hinl : inlineLocalDefs val.rootResource.schema with
            | none =>
              simp only [hinl] at h
              exact hTableFallback h
            | some inlined =>
              simp only [hinl] at h
              by_cases hsz : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize
              · simp only [hsz, ↓reduceIte, Except.ok.injEq] at h
                subst h
                exact evalCompiled_inlineLocalDefs_iff_validates hget hbase hschema hspec rfl hcore happ hinl v
              · simp only [hsz, ↓reduceIte] at h
                exact hTableFallback h
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsc : (val.rootResource.schema.isSelfContained && noSubDialectSwitch val.rootResource.schema) = true
          · simp only [hsc, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hsc
            cases hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema with
            | none => rw [hprog] at h; exact fallback_isValid_sound val v b h
            | some prog =>
              rw [hprog] at h; injection h with hb; subst hb
              exact evalProgram_iff_validates_of_selfContained hsc.1 hsc.2 hprog v
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
            exact fallback_isValid_sound val v b h

/-- Direct zero-copy `Lean.Json` soundness theorem: for any well-formed `Lean.Json` (`JsonWF j`),
`(fromValidator val).isValidJson j = .ok b` agrees 100% with `Spec.Validates` on `Value.ofJson j`
across ALL four execution tiers! -/
theorem fromValidator_isValidJson_sound (val : Validator) (j : Lean.Json) (hwf : JsonWF j)
    (b : Bool) (h : (fromValidator val).isValidJson j = .ok b) :
    b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) := by
  have heq : (fromValidator val).isValidJson j = (fromValidator val).isValid (Value.ofJson j) := by
    unfold isValidJson isValid
    cases (fromValidator val).fastCompiled with
    | none =>
      cases (fromValidator val).fastTable with
      | none => rfl
      | some _ => rfl
    | some cs => simp [evalCompiledJson_eq cs j hwf]
  rw [heq] at h
  exact fromValidator_isValid_sound val (Value.ofJson j) b h

/-- Any pure annotation-free, vocab-switch-free schema always compiles onto a verified fast path (Tier 1). -/
theorem fromValidator_isUsingFastPath_of_pure (val : Validator)
    (hno : val.rootResource.schema.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch val.rootResource.schema = true) :
    (fromValidator val).isUsingFastPath = true := by
  simp [fromValidator, isUsingFastPath, hno, hns]

/-- Any registered local `#/$defs` schema whose verified inliner succeeds within `maxInlinedSize`
compiles onto a verified fast path (Tier 1 or Tier 2)! -/
theorem fromValidator_isUsingFastPath_of_inlined (val : Validator)
    {res : Resource} {inlined : Schema}
    (hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri = some res)
    (hbase : res.baseUri = val.rootCtx.dynamicScope.currentBaseUri)
    (hschema : res.schema = val.rootResource.schema)
    (hspec : res.spec = val.rootCtx.spec)
    (hcore : val.rootCtx.spec.vocabularies.core = true)
    (happ : val.rootCtx.spec.vocabularies.applicator = true)
    (hinl : inlineLocalDefs val.rootResource.schema = some inlined)
    (hsize : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize) :
    (fromValidator val).isUsingFastPath = true := by
  unfold fromValidator isUsingFastPath
  dsimp only
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp [hdirect]
  · have hseq : Schema.structEq res.schema val.rootResource.schema = true :=
      (Schema.structEq_iff _ _).mpr hschema
    simp only [hdirect, Bool.false_eq_true, ↓reduceIte, hcore, happ, hget, hbase, hspec,
      beq_self_eq_true, decide_true, Bool.and_self, hseq, hinl, hsize, Option.isSome_some,
      Bool.true_or]

/-- Any registered recursive `$ref`, DAG `$defs`, or local `unevaluated*` schema for which
`compileProgram` succeeds compiles onto a verified fast path (Tier 1, Tier 2, or Tier 3)! -/
theorem fromValidator_isUsingFastPath_of_table (val : Validator)
    {res : Resource} {prog : CompiledProgram}
    (hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri = some res)
    (hbase : res.baseUri = val.rootCtx.dynamicScope.currentBaseUri)
    (hschema : res.schema = val.rootResource.schema)
    (hspec : res.spec = val.rootCtx.spec)
    (hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema = some prog) :
    (fromValidator val).isUsingFastPath = true := by
  have hcore : val.rootCtx.spec.vocabularies.core = true := by
    unfold compileProgram at hprog
    cases hc : val.rootCtx.spec.vocabularies.core with
    | true => rfl
    | false => simp [hc] at hprog
  unfold fromValidator isUsingFastPath
  dsimp only
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp [hdirect]
  · have hseq : Schema.structEq res.schema val.rootResource.schema = true :=
      (Schema.structEq_iff _ _).mpr hschema
    simp only [hdirect, Bool.false_eq_true, ↓reduceIte, hcore, hget, hbase, hspec,
      beq_self_eq_true, decide_true, Bool.and_self, hseq]
    cases val.rootCtx.spec.vocabularies.applicator with
    | false => simp [hprog]
    | true =>
      cases inlineLocalDefs val.rootResource.schema with
      | none => simp [hprog]
      | some inlined =>
        dsimp only
        by_cases hsz : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize
        · simp [hsz]
        · simp [hsz, hprog]

/-- Any self-contained schema (including `unevaluatedProperties`/`unevaluatedItems`) for which
`compileProgram` succeeds activates a verified fast path even under `Registry.empty`! -/
theorem fromValidator_isUsingFastPath_of_selfContained_table (val : Validator)
    {prog : CompiledProgram}
    (hsc : val.rootResource.schema.isSelfContained = true)
    (hns : noSubDialectSwitch val.rootResource.schema = true)
    (hprog : compileProgram val.rootCtx.spec.vocabularies val.rootResource.schema = some prog) :
    (fromValidator val).isUsingFastPath = true := by
  have hcore : val.rootCtx.spec.vocabularies.core = true := by
    unfold compileProgram at hprog
    cases hc : val.rootCtx.spec.vocabularies.core with
    | true => rfl
    | false => simp [hc] at hprog
  unfold fromValidator isUsingFastPath
  dsimp only
  by_cases hdirect : (!val.rootResource.schema.mayNeedAnnotations && noSubVocabSwitch val.rootResource.schema) = true
  · simp [hdirect]
  · simp only [hdirect, Bool.false_eq_true, ↓reduceIte, hcore]
    cases hget : val.registry.resources.get? val.rootCtx.dynamicScope.currentBaseUri with
    | none => simp [hsc, hns, hprog]
    | some res =>
      dsimp only
      by_cases hcond : (res.baseUri == val.rootCtx.dynamicScope.currentBaseUri &&
          decide (res.spec = val.rootCtx.spec) &&
          Schema.structEq res.schema val.rootResource.schema) = true
      · simp only [hcond, ↓reduceIte]
        cases val.rootCtx.spec.vocabularies.applicator with
        | false => simp [hprog]
        | true =>
          cases inlineLocalDefs val.rootResource.schema with
          | none => simp [hprog]
          | some inlined =>
            dsimp only
            by_cases hsz : (maybeSimplifyForCompile val.rootCtx.spec.vocabularies inlined).size ≤ maxInlinedSize
            · simp [hsz]
            · simp [hsz, hprog]
      · simp [hcond, hsc, hns, hprog]

/-- **Totality & Equivalence on All Verified Fast Paths**: whenever `fromValidator val` activates
any verified compiled tier (Tier 1 direct, Tier 2 `$ref`-inlined, or Tier 3 node-table IR),
`isValid` never returns `.error`, agrees with `isValidFast`, and matches `Spec.Validates`
unconditionally on every `Value`. -/
theorem fromValidator_isValid_total (val : Validator) (v : Value)
    (hfast : (fromValidator val).isUsingFastPath = true) :
    ∃ b, (fromValidator val).isValid v = .ok b ∧
         b = (fromValidator val).isValidFast v ∧
         (b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema v) := by
  unfold isUsingFastPath at hfast
  cases hfc : (fromValidator val).fastCompiled with
  | some cs =>
    have his : (fromValidator val).isValid v = .ok (evalCompiled cs v) := by
      simp [isValid, hfc]
    have hfastEq : (fromValidator val).isValidFast v = evalCompiled cs v := by
      simp [isValidFast, hfc]
    exact ⟨evalCompiled cs v, his, hfastEq.symm, fromValidator_isValid_sound val v _ his⟩
  | none =>
    cases hft : (fromValidator val).fastTable with
    | none => simp [hfc, hft] at hfast
    | some prog =>
      have his : (fromValidator val).isValid v = .ok (evalProgram prog v) := by
        simp [isValid, hfc, hft]
      have hfastEq : (fromValidator val).isValidFast v = evalProgram prog v := by
        simp [isValidFast, hfc, hft]
      exact ⟨evalProgram prog v, his, hfastEq.symm, fromValidator_isValid_sound val v _ his⟩

/-- Direct soundness & completeness for the unboxed `isValidFast : Bool` entry point on all
verified compiled tiers (Tier 1 direct, Tier 2 `$ref`-inlined, Tier 3 node-table IR). -/
theorem fromValidator_isValidFast_iff_validates (val : Validator) (v : Value)
    (hfast : (fromValidator val).isUsingFastPath = true) :
    (fromValidator val).isValidFast v = true ↔
      Validates val.registry val.rootCtx val.rootResource.schema v := by
  rcases fromValidator_isValid_total val v hfast with ⟨b, _, rfl, hiff⟩
  exact hiff

/-- **Totality & Equivalence for Direct `Lean.Json` Validation on All Verified Fast Paths**. -/
theorem fromValidator_isValidJson_total (val : Validator) (j : Lean.Json)
    (hfast : (fromValidator val).isUsingFastPath = true) (hwf : JsonWF j) :
    ∃ b, (fromValidator val).isValidJson j = .ok b ∧
         b = (fromValidator val).isValidJsonFast j ∧
         (b = true ↔ Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j)) := by
  unfold isUsingFastPath at hfast
  cases hfc : (fromValidator val).fastCompiled with
  | some cs =>
    have his : (fromValidator val).isValidJson j = .ok (evalCompiledJson cs j) := by
      simp [isValidJson, hfc]
    have hfastEq : (fromValidator val).isValidJsonFast j = evalCompiledJson cs j := by
      simp [isValidJsonFast, hfc]
    exact ⟨evalCompiledJson cs j, his, hfastEq.symm, fromValidator_isValidJson_sound val j hwf _ his⟩
  | none =>
    cases hft : (fromValidator val).fastTable with
    | none => simp [hfc, hft] at hfast
    | some prog =>
      have his : (fromValidator val).isValidJson j = .ok (evalProgram prog (Value.ofJson j)) := by
        simp [isValidJson, hfc, hft]
      have hfastEq : (fromValidator val).isValidJsonFast j = evalProgram prog (Value.ofJson j) := by
        simp [isValidJsonFast, hfc, hft]
      exact ⟨evalProgram prog (Value.ofJson j), his, hfastEq.symm,
        fromValidator_isValidJson_sound val j hwf _ his⟩

/-- Direct soundness & completeness for the unboxed zero-copy `isValidJsonFast : Bool` entry point
on all verified compiled tiers. -/
theorem fromValidator_isValidJsonFast_iff_validates (val : Validator) (j : Lean.Json)
    (hfast : (fromValidator val).isUsingFastPath = true) (hwf : JsonWF j) :
    (fromValidator val).isValidJsonFast j = true ↔
      Validates val.registry val.rootCtx val.rootResource.schema (Value.ofJson j) := by
  rcases fromValidator_isValidJson_total val j hfast hwf with ⟨b, _, rfl, hiff⟩
  exact hiff

end CompiledValidator

end Jsonschema.Optimize
