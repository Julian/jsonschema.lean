module

public import Jsonschema.Optimize.Compile

@[expose] public section

namespace Jsonschema.Eval

open Jsonschema.Referencing Jsonschema.Spec Jsonschema.Optimize

/-!
# Proof-Carrying & Fast-Compiled `Decidable` Validation API

Bridges the declarative specification (`Spec.Validates`), the verified multi-tier fast compiler
(`CompiledSchema` / `$ref`-inlined `CompiledSchema` / `CompiledProgram` node-table IR), and
proof-carrying Lean 4 APIs:

1. `CertifiedCompiledValidator reg ctx s`: compiles `(reg, ctx, s)` ONCE into the fastest verified
   execution tier (Tier 1 Direct, Tier 2 `$ref`-Inlined, Tier 3 Node-Table IR, or Tier 4 `Guarded`
   reference fallback) paired with a formal kernel proof `eval_iff_validates` and zero-copy
   `Lean.Json` bridge `evalJson_eq`.
2. `decValidates`, `decValidatesClosed`, and `parseValidated`: automatically execute the verified
   compiled fast path whenever applicable, only invoking the full reference evaluator on invalid
   instances to collect structured `ValidationError` diagnostics!
-/

/-- Proof-carrying validation result: either annotations + proof of validity,
or structured errors + proof of invalidity. -/
inductive CertifiedResult (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) where
  | valid (annotations : List Annotation) (proof : Validates reg ctx s v)
  | invalid (errors : List ValidationError) (proof : ¬Validates reg ctx s v)

/-- Boolean projection of a `CertifiedResult`. -/
def CertifiedResult.isValid {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value} :
    CertifiedResult reg ctx s v → Bool
  | .valid _ _ => true
  | .invalid _ _ => false

/-- Subtype of JSON values certified to satisfy a schema. -/
abbrev ValidatedInstance (reg : Registry) (ctx : EvalCtx) (s : Schema) :=
  { v : Value // Validates reg ctx s v }

/--
A pre-compiled, proof-carrying validator for `(reg, ctx, s)` backed by the verified 4-tier
compiler (`CompiledSchema` / `$ref`-inlined / `CompiledProgram` node-table IR / `Guarded`
reference fallback).

Compile once with `CertifiedCompiledValidator.compile` and reuse across arbitrary instances to
produce actual Lean kernel proof terms (`Validates reg ctx s v` or `¬Validates reg ctx s v`) at
compiled fast-path speed!
-/
structure CertifiedCompiledValidator (reg : Registry) (ctx : EvalCtx) (s : Schema) where
  /-- Fast pre-compiled boolean evaluator over `Value`. -/
  eval : Value → Bool
  /-- Fast boolean evaluator over well-formed `Lean.Json` (zero-copy on Tiers 1–2; single
  `Value.ofJson` conversion on Tiers 3–4, avoiding any `ofJson → toJson` round-trip). -/
  evalJson : Lean.Json → Bool
  /-- Whether a compiled fast tier (Tier 1 direct, Tier 2 inlined, or Tier 3 node-table IR) is active. -/
  usingFastPath : Bool
  /-- Guardedness proof powering structured diagnostic/annotation fallback. -/
  fallbackGuarded : Guarded reg ctx s
  /-- Machine-checked soundness & completeness against declarative `Spec.Validates`. -/
  eval_iff_validates : ∀ v : Value, eval v = true ↔ Validates reg ctx s v
  /-- Machine-checked equivalence between `Lean.Json` and `Value` evaluation on well-formed JSON. -/
  evalJson_eq : ∀ j : Lean.Json, JsonWF j → evalJson j = eval (Value.ofJson j)

namespace CertifiedCompiledValidator

/-- Compile `(reg, ctx, s)` once into the fastest formally verified execution tier!
- Tier 1: Direct `CompiledSchema` (zero-copy `Lean.Json`, pure schemas).
- Tier 2: Verified `$ref`-inlined `CompiledSchema` (zero-copy `Lean.Json`, lazy Tier-3 thunk!).
- Tier 3: Verified `CompiledProgram` node-table IR (recursive `$ref`s, large DAGs, AND self-contained
  `unevaluatedProperties`/`unevaluatedItems` schemas even under `Registry.empty`!).
- Tier 4: Certified `evalGuarded` fallback (general remote URIs / `$dynamicRef`). -/
def compile (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    CertifiedCompiledValidator reg ctx s :=
  let vocabs := ctx.spec.vocabularies
  let mkFallback (_ : Unit) : CertifiedCompiledValidator reg ctx s :=
    { eval := fun v => (evalGuarded reg ctx s v h).valid
      evalJson := fun j => (evalGuarded reg ctx s (Value.ofJson j) h).valid
      usingFastPath := false
      fallbackGuarded := h
      eval_iff_validates := fun v => evalGuarded_valid_iff reg ctx s v h
      evalJson_eq := fun _ _ => rfl }
  let trySelfContainedTable (_ : Unit) : CertifiedCompiledValidator reg ctx s :=
    if hsc : s.isSelfContained && noSubDialectSwitch s then
      match hprog : compileProgram vocabs s with
      | some prog =>
        have hsc' : s.isSelfContained = true := ((Bool.and_eq_true _ _).mp hsc).1
        have hns' : noSubDialectSwitch s = true := ((Bool.and_eq_true _ _).mp hsc).2
        { eval := evalProgram prog
          evalJson := fun j => evalProgram prog (Value.ofJson j)
          usingFastPath := true
          fallbackGuarded := h
          eval_iff_validates := fun v =>
            evalProgram_iff_validates_of_selfContained hsc' hns' hprog v
          evalJson_eq := fun _ _ => rfl }
      | none => mkFallback ()
    else mkFallback ()
  if hdirect : !s.mayNeedAnnotations && noSubVocabSwitch s then
    let cs := compilePure vocabs s
    have hno : s.mayNeedAnnotations = false := by
      have := (Bool.and_eq_true _ _).mp hdirect |>.1
      cases hm : s.mayNeedAnnotations <;> simp_all
    have hns : noSubVocabSwitch s = true := ((Bool.and_eq_true _ _).mp hdirect).2
    { eval := evalCompiled cs
      evalJson := evalCompiledJson cs
      usingFastPath := true
      fallbackGuarded := h
      eval_iff_validates := fun v => evalCompiled_iff_validates reg ctx s v hno hns
      evalJson_eq := fun j hwf => evalCompiledJson_eq cs j hwf }
  else if hcore : vocabs.core then
    match hget : reg.resources.get? ctx.dynamicScope.currentBaseUri with
    | some res =>
      if hcond : res.baseUri == ctx.dynamicScope.currentBaseUri &&
          decide (res.spec = ctx.spec) && Schema.structEq res.schema s then
        have hbase : res.baseUri = ctx.dynamicScope.currentBaseUri := by
          have := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).1
          exact beq_iff_eq.mp this
        have hspec : res.spec = ctx.spec := by
          have := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcond).1).2
          exact of_decide_eq_true this
        have hschema : res.schema = s :=
          (Schema.structEq_iff _ _).mp ((Bool.and_eq_true _ _).mp hcond).2
        let tryTable (_ : Unit) : CertifiedCompiledValidator reg ctx s :=
          match hprog : compileProgram vocabs s with
          | some prog =>
            { eval := evalProgram prog
              evalJson := fun j => evalProgram prog (Value.ofJson j)
              usingFastPath := true
              fallbackGuarded := h
              eval_iff_validates := fun v =>
                evalProgram_iff_validates hget hbase hschema hspec rfl hprog v
              evalJson_eq := fun _ _ => rfl }
          | none => mkFallback ()
        if happ : vocabs.applicator then
          match hinl : inlineLocalDefs s with
          | some inlined =>
            let inlined' := maybeSimplifyForCompile vocabs inlined
            if inlined'.size ≤ CompiledValidator.maxInlinedSize then
              let cs := compileNode vocabs inlined'
              { eval := evalCompiled cs
                evalJson := evalCompiledJson cs
                usingFastPath := true
                fallbackGuarded := h
                eval_iff_validates := fun v =>
                  evalCompiled_inlineLocalDefs_iff_validates hget hbase hschema hspec rfl hcore happ hinl v
                evalJson_eq := fun j hwf => evalCompiledJson_eq cs j hwf }
            else tryTable ()
          | none => tryTable ()
        else tryTable ()
      else trySelfContainedTable ()
    | none => trySelfContainedTable ()
  else mkFallback ()

/-- Any pure annotation-free, vocab-switch-free schema activates a verified fast tier in
`CertifiedCompiledValidator.compile`. -/
theorem compile_usingFastPath_of_pure (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (h : Guarded reg ctx s)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    (compile reg ctx s h).usingFastPath = true := by
  simp [compile, hno, hns]

/-- Any self-contained schema (including `unevaluatedProperties`/`unevaluatedItems`) for which
`compileProgram` succeeds activates a verified fast tier in `CertifiedCompiledValidator.compile`
even under `Registry.empty`! -/
theorem compile_usingFastPath_of_selfContained_table (reg : Registry) (ctx : EvalCtx) (s : Schema)
    (h : Guarded reg ctx s) {prog : CompiledProgram}
    (hsc : s.isSelfContained = true) (hns : noSubDialectSwitch s = true)
    (hprog : compileProgram ctx.spec.vocabularies s = some prog) :
    (compile reg ctx s h).usingFastPath = true := by
  have hcore : ctx.spec.vocabularies.core = true := by
    unfold compileProgram at hprog
    cases hc : ctx.spec.vocabularies.core with
    | true => rfl
    | false => simp [hc] at hprog
  unfold compile
  dsimp only
  repeat (first
    | rfl
    | simp only [hcore, hsc, hns, Bool.and_self, ↓reduceDIte]
    | split
    | (rw [hprog] at *; contradiction))

/-- Fast pre-compiled `Decidable` decision procedure for `Validates reg ctx s v`. -/
def decide {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (v : Value) :
    Decidable (Validates reg ctx s v) :=
  decidable_of_iff (ccv.eval v = true) (ccv.eval_iff_validates v)

/-- Zero-copy `Lean.Json` proof-carrying `Decidable` decision procedure. -/
def decideJson {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (j : Lean.Json) (hwf : JsonWF j) :
    Decidable (Validates reg ctx s (Value.ofJson j)) :=
  decidable_of_iff (ccv.evalJson j = true) (by
    rw [ccv.evalJson_eq j hwf]
    exact ccv.eval_iff_validates (Value.ofJson j))

/-- Fast proof-carrying validation into `{ v : Value // Validates reg ctx s v }`:
runs the verified fast tier FIRST (zero annotation/error overhead when valid), and only invokes
`evalGuarded` on invalid instances to gather structured `ValidationError` diagnostics! -/
def parseValidated {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (v : Value) :
    Except (List ValidationError) (ValidatedInstance reg ctx s) :=
  match hok : ccv.eval v with
  | true => .ok ⟨v, (ccv.eval_iff_validates v).mp hok⟩
  | false => .error (evalGuarded reg ctx s v ccv.fallbackGuarded).errors

/-- Whenever `parseValidated` rejects an instance, the returned diagnostic error list is
formally guaranteed non-empty (by `evaluatesTo_invalid_nonempty_errors`)! -/
theorem parseValidated_err_nonempty {reg : Registry} {ctx : EvalCtx} {s : Schema}
    (ccv : CertifiedCompiledValidator reg ctx s) (v : Value) (errs : List ValidationError)
    (h : ccv.parseValidated v = .error errs) :
    errs ≠ [] := by
  unfold parseValidated at h
  split at h
  · cases h
  · rename_i hok
    injection h with herr
    subst herr
    have hnotVal : ¬Validates reg ctx s v := fun hv => by
      have ht := (ccv.eval_iff_validates v).mpr hv
      rw [hok] at ht; cases ht
    have hinv : (evalGuarded reg ctx s v ccv.fallbackGuarded).valid = false := by
      cases hg : (evalGuarded reg ctx s v ccv.fallbackGuarded).valid with
      | false => rfl
      | true => exact absurd ((evalGuarded_valid_iff reg ctx s v ccv.fallbackGuarded).mp hg) hnotVal
    exact evaluatesTo_invalid_nonempty_errors (evalGuarded_sound reg ctx s v ccv.fallbackGuarded) hinv

end CertifiedCompiledValidator

/-- `Decidable` decision procedure for `Validates reg ctx s v`, backed by the verified
multi-tier fast compiler (`CertifiedCompiledValidator`). -/
def decValidates (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    Decidable (Validates reg ctx s v) :=
  (CertifiedCompiledValidator.compile reg ctx s h).decide v

/-- Validate an instance and return a proof-carrying `CertifiedResult` (including full surviving
annotations when valid, or structured errors when invalid). -/
def validateCertified (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    CertifiedResult reg ctx s v :=
  let out := evalGuarded reg ctx s v h
  match hout : out.valid with
  | true =>
    .valid out.annotations ((evalGuarded_valid_iff reg ctx s v h).mp hout)
  | false =>
    .invalid out.errors fun hval => by
      have ht := (evalGuarded_valid_iff reg ctx s v h).mpr hval
      rw [hout] at ht
      cases ht

/-- Validate `v` into a certified dependent subtype `{ v : Value // Validates reg ctx s v }`,
executing the verified compiled fast path when valid and falling back to structured errors only
on invalid instances. -/
def parseValidated (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (h : Guarded reg ctx s := by jsonschema_wf) :
    Except (List ValidationError) (ValidatedInstance reg ctx s) :=
  (CertifiedCompiledValidator.compile reg ctx s h).parseValidated v

/-- Convenience `Decidable` instance for any self-contained closed schema, backed by the
verified fast compiler. -/
def decValidatesClosed (spec : Specification) (s : Schema) (v : Value)
    (hsc : s.isSelfContained = true := by decide) :
    Decidable (ValidatesClosed spec s v) :=
  decValidates Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v (Guarded.of_isSelfContained hsc)

end Jsonschema.Eval
