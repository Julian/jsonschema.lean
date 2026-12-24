module

public import Jsonschema
public import JsonschemaInterop.Theory.FullAbstraction
public import JsonschemaInterop.Theory.MetaTheorems
public import JsonschemaInterop.Mathlib
public import Cslib.Foundations.Syntax.HasWellFormed
public import Cslib.Foundations.Syntax.Context
public import Cslib.Foundations.Syntax.Congruence
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Foundations.Logic.LogicalEquivalence
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Termination
public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.EpsilonNA.OfRegularExpression
public import Cslib.Computability.Languages.RegularLanguage

/-!
# Cslib Interoperability Bridge for `Jsonschema`

Connects `Jsonschema` to Lean's Computer Science Library (`Cslib`) under `JsonschemaInterop.CslibBridge`
(avoiding any namespace collision with `_root_.Cslib`):

1. **Well-Formedness (`Cslib.HasWellFormed`)**:
   - `HasWellFormed Value := ⟨Value.WellFormed⟩` (`v✓` notation) and full-spec nested JSON
     equivalence invariance restated with `v✓`.
2. **Contexts, Positive & Negative Congruence, and Logical Equivalence**:
   - **Boolean combinators on `TotalSchema reg ctx`**: `TotalSchema.Equiv` is both a
     `Cslib.LawfulCongruence` and a `Cslib.Logic.LogicalEquivalence`.
   - **Full 17-keyword JSON Schema contexts (`DialectPreservingSchemaCtx`, including
     `unevaluatedProperties` & `unevaluatedItems`)**:
     - **Positive**: annotation-preserving equivalence `SchemaAnnotEquiv spec` IS a
       `Cslib.LawfulCongruence` under full 17-keyword contexts!
     - **Negative**: raw validation equivalence `SchemaEquiv Specification.draft202012` is
       **provably NOT** a `Cslib.LawfulCongruence` under the exact same contexts!
3. **Unindexed Operational `Cslib.LTS` & `GuardedInvariant` Termination Bridge**:
   - Defines `inPlaceOpLTS reg : LTS (EvalCtx × Schema) InPlaceLabel` directly on raw unindexed
     `(EvalCtx × Schema)` pairs with exact list-index binding (`subs[i]? = some sub`).
   - Proves non-tautologically (via `G.closed` and `InPlaceStep`) that the operationally reachable
     sub-LTS `guardedInPlaceLTS reg D G` is `LTS.Bounded` (`BoundedUpTo (D + 1)`), unlocking
     `LTS.Terminating` and `LTS.Acyclic`, and connects `G` directly to `evalFuel` / `Guarded`
     plus Cslib's finite-state converse `Acyclic.toBoundedUpTo`.
4. **Automata Acceptors, Regular String Languages & Pure-Regular `Regex.Pattern` → `εNA` Bridge**:
   - `Cslib.Automata.Acceptor Jsonschema.Regex.Compiled Char` agreement with `{"pattern": pat}`.
   - Formal `Cslib.Language.IsRegular` proofs for `bool`, `type` (including `type: "string"`),
     `minLength`, `maxLength`, `const` strings, `not`, `allOf`, `anyOf`, `oneOf`, and
     `if`/`then`/`else`.
   - Linear-size compilation `patternToRegularExpression?` of pure-regular `Jsonschema.Regex.Pattern`
     ASTs (including literal chars, bounded `[a-z]` ranges, `\d`, `\w`, concatenation, alternation,
     groups, and linear `O(max)` bounded/unbounded repetition) into Mathlib's `RegularExpression Char`
     and Cslib's Thompson-construction `εNA.FinAcc` (`RegularExpression.toEpsilonNA`), **verified
     sound and complete directly against BOTH the backtracking matcher `Jsonschema.Regex.matchStep`
     AND the production lockstep Thompson NFA `Jsonschema.Regex.runNfa` / `Regex.isMatch`**
     (`runNfa_iff_mem_unanchored_epsilonNA`, `isMatch_nfa_iff_mem_unanchored_epsilonNA`, and
     literal Cslib language equality `compiled_nfa_acceptor_language_eq`)!
5. **Full Abstraction & Coarsest Congruence in Cslib (`LocalExactObsEquiv`, `LocalObsEquiv`)**:
   - Proves `LocalExactObsEquiv spec` IS a `Cslib.LawfulCongruence` under `DialectPreservingSchemaCtx`,
     coincides exactly with Cslib contextual equivalence (`C<[s1]` ↔ `C<[s2]`), and is the **unique
     coarsest Cslib `LawfulCongruence`** refining root validity equivalence!
   - Instantiates the official Draft 2020-12 (`D = 5`) and v1 (`D = 4`) meta-schemas as concrete
     `Cslib.LTS.Bounded`, `Cslib.LTS.Terminating`, and `Cslib.LTS.Acyclic` operational transition
     systems (`draft202012MetaOpLTS`, `v1MetaOpLTS`).
-/

@[expose] public section

namespace JsonschemaInterop.CslibBridge

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems JsonschemaInterop.Mathlib
open Cslib Cslib.Automata Cslib.Logic

/-! ### 1. `Cslib.HasWellFormed` for JSON `Value` -/

/-- Well-formed JSON values (`Value.WellFormed` — unique object keys recursively) as a
Cslib `HasWellFormed` instance (enabling `v✓` notation). -/
instance instHasWellFormedValue : HasWellFormed Value where
  wf := Value.WellFormed

/-- Full-spec nested JSON equivalence invariance restated using Cslib's `v✓` notation. -/
theorem validates_of_value_eqv_wf (reg : Registry) (ctx : EvalCtx) (s : Schema)
    {v1 v2 : Value} (h1 : v1✓) (h2 : v2✓) (heqv : v1.eqv v2) :
    Validates reg ctx s v1 ↔ Validates reg ctx s v2 :=
  Spec.validates_of_value_eqv reg ctx s h1 h2 heqv

/-! ### 2. `Cslib.HasContext`, Positive & Negative `LawfulCongruence`, & `LogicalEquivalence` -/

section BooleanCongruence

variable {reg : Registry} {ctx : EvalCtx}

/-- Single-hole Boolean combinator contexts over `TotalSchema reg ctx`
(`not`, `allOf`, `anyOf`, `oneOf`, `if`/`then`/`else`). -/
inductive TotalBoolContext (reg : Registry) (ctx : EvalCtx) where
  | hole
  | not (inner : TotalBoolContext reg ctx)
  | andL (inner : TotalBoolContext reg ctx) (rhs : TotalSchema reg ctx)
  | andR (lhs : TotalSchema reg ctx) (inner : TotalBoolContext reg ctx)
  | orL (inner : TotalBoolContext reg ctx) (rhs : TotalSchema reg ctx)
  | orR (lhs : TotalSchema reg ctx) (inner : TotalBoolContext reg ctx)
  | xorL (inner : TotalBoolContext reg ctx) (rhs : TotalSchema reg ctx)
  | xorR (lhs : TotalSchema reg ctx) (inner : TotalBoolContext reg ctx)
  | iteC (inner : TotalBoolContext reg ctx) (t e : TotalSchema reg ctx)
  | iteT (c : TotalSchema reg ctx) (inner : TotalBoolContext reg ctx) (e : TotalSchema reg ctx)
  | iteE (c t : TotalSchema reg ctx) (inner : TotalBoolContext reg ctx)

/-- Plug a `TotalSchema reg ctx` into a `TotalBoolContext`. -/
def TotalBoolContext.fill (ha : ctx.spec.vocabularies.applicator = true) :
    TotalBoolContext reg ctx → TotalSchema reg ctx → TotalSchema reg ctx
  | .hole, s => s
  | .not inner, s => TotalSchema.not ha (inner.fill ha s)
  | .andL inner r, s => TotalSchema.and ha (inner.fill ha s) r
  | .andR l inner, s => TotalSchema.and ha l (inner.fill ha s)
  | .orL inner r, s => TotalSchema.or ha (inner.fill ha s) r
  | .orR l inner, s => TotalSchema.or ha l (inner.fill ha s)
  | .xorL inner r, s => TotalSchema.xor ha (inner.fill ha s) r
  | .xorR l inner, s => TotalSchema.xor ha l (inner.fill ha s)
  | .iteC inner t e, s => TotalSchema.ite ha (inner.fill ha s) t e
  | .iteT c inner e, s => TotalSchema.ite ha c (inner.fill ha s) e
  | .iteE c t inner, s => TotalSchema.ite ha c t (inner.fill ha s)

instance instHasContextTotalSchema [h : Fact (ctx.spec.vocabularies.applicator = true)] :
    HasContext (TotalSchema reg ctx) where
  Context := TotalBoolContext reg ctx
  fill c s := c.fill h.out s

instance instCongruenceTotalSchemaEquiv : Congruence (TotalSchema.Equiv (reg := reg) (ctx := ctx)) := ⟨⟩

private theorem totalBoolContext_fill_congr (ha : ctx.spec.vocabularies.applicator = true)
    (c : TotalBoolContext reg ctx) {a b : TotalSchema reg ctx}
    (hab : TotalSchema.Equiv a b) :
    TotalSchema.Equiv (c.fill ha a) (c.fill ha b) := by
  induction c with
  | hole => exact hab
  | not inner ih =>
    have hq := congrArg (TotalSchemaQuot.compl ha) (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | andL inner r ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.inf ha x (TotalSchemaQuot.mk r))
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | andR l inner ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.inf ha (TotalSchemaQuot.mk l) x)
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | orL inner r ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.sup ha x (TotalSchemaQuot.mk r))
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | orR l inner ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.sup ha (TotalSchemaQuot.mk l) x)
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | xorL inner r ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.xor ha x (TotalSchemaQuot.mk r))
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | xorR l inner ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.xor ha (TotalSchemaQuot.mk l) x)
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | iteC inner t e ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.ite ha x (TotalSchemaQuot.mk t) (TotalSchemaQuot.mk e))
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | iteT c inner e ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.ite ha (TotalSchemaQuot.mk c) x (TotalSchemaQuot.mk e))
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq
  | iteE c t inner ih =>
    have hq := congrArg (fun x => TotalSchemaQuot.ite ha (TotalSchemaQuot.mk c) (TotalSchemaQuot.mk t) x)
      (TotalSchemaQuot.mk_eq_mk ih)
    exact TotalSchemaQuot.mk_eq_mk_iff.mp hq

/-- **Positive Cslib Congruence Theorem (Boolean combinators)**: semantic equivalence on
`TotalSchema reg ctx` is a `Cslib.LawfulCongruence` with respect to all Boolean combinator contexts. -/
instance instLawfulCongruenceTotalSchemaEquiv [h : Fact (ctx.spec.vocabularies.applicator = true)] :
    LawfulCongruence (TotalSchema.Equiv (reg := reg) (ctx := ctx)) where
  refl a := SchemaEquivIn.refl reg ctx a.schema
  symm _ _ hab := SchemaEquivIn.symm hab
  trans _ _ _ h12 h23 := SchemaEquivIn.trans h12 h23
  elim c _ _ hab := totalBoolContext_fill_congr h.out c hab

/-- Tag for the JSON Schema validation inference system in Cslib's `InferenceSystem` framework. -/
structure SchemaValidationTag (reg : Registry) (ctx : EvalCtx) where

/-- A validation judgement `(s, v)` asserts that JSON value `v` satisfies `s`. -/
abbrev SchemaJudgement (reg : Registry) (ctx : EvalCtx) := TotalSchema reg ctx × Value

instance : InferenceSystem (SchemaValidationTag reg ctx) (SchemaJudgement reg ctx) where
  derivation j := Validates reg ctx j.1.schema j.2

/-- Heterogeneous judgemental context: a Boolean schema context paired with a target JSON value. -/
instance [h : Fact (ctx.spec.vocabularies.applicator = true)] :
    HasHContext (SchemaJudgement reg ctx) (TotalSchema reg ctx) where
  Context := TotalBoolContext reg ctx × Value
  fill cv s := (cv.1.fill h.out s, cv.2)

/-- **Cslib `LogicalEquivalence` Theorem**: `TotalSchema.Equiv` is a `Cslib.Logic.LogicalEquivalence`
for JSON Schema validation under all Boolean schema contexts. -/
instance instLogicalEquivalenceTotalSchemaEquiv [h : Fact (ctx.spec.vocabularies.applicator = true)] :
    LogicalEquivalence (Judgement := SchemaJudgement reg ctx)
      (SchemaValidationTag reg ctx) (TotalSchema.Equiv (reg := reg) (ctx := ctx)) where
  eqvFillValid := by
    intro a b hab cv hvalid
    have hcongr := totalBoolContext_fill_congr h.out cv.1 hab
    exact (hcongr cv.2).mp hvalid

end BooleanCongruence

section FullSchemaCongruenceAndNonCongruence

/-- Canonical full 17-keyword JSON Schema single-hole contexts (covering `allOf`, `anyOf`, `oneOf`,
`not`, `if`/`then`/`else`, `dependentSchemas`, `prefixItems`, `items`, `contains`, `properties`,
`patternProperties`, `additionalProperties`, `propertyNames`, `unevaluatedItems`, and
`unevaluatedProperties`) that do not switch dialects via embedded `$id`+`$schema`. -/
abbrev DialectPreservingSchemaCtx : Type :=
  { C : SchemaCtx // C.noDialectSwitch = true }

/-- Scoped canonical `HasContext Schema` instance over full 17-keyword dialect-preserving contexts
(declared `scoped` so importing `CslibBridge` never pollutes downstream typeclass search unless
`open scoped JsonschemaInterop.CslibBridge` is active). -/
scoped instance instHasContextSchemaFull : HasContext Schema where
  Context := DialectPreservingSchemaCtx
  fill C s := C.val.plug s

instance instCongruenceSchemaAnnotEquiv (spec : Specification) : Congruence (SchemaAnnotEquiv spec) := ⟨⟩
instance instCongruenceSchemaEquiv (spec : Specification) : Congruence (SchemaEquiv spec) := ⟨⟩

/--
**Positive Full-Language Cslib Congruence Theorem (`SchemaAnnotEquiv`)**:
Annotation-preserving equivalence `SchemaAnnotEquiv spec` **IS** a genuine `Cslib.LawfulCongruence`
under ALL 17 JSON Schema subschema positions (including `unevaluatedProperties` and
`unevaluatedItems`, as well as embedded `$id` boundaries without `$schema` switches)!
-/
scoped instance instLawfulCongruenceSchemaAnnotEquiv (spec : Specification) :
    LawfulCongruence (SchemaAnnotEquiv spec) where
  refl s := SchemaAnnotEquiv.refl spec s
  symm _ _ h := SchemaAnnotEquiv.symm h
  trans _ _ _ h12 h23 := SchemaAnnotEquiv.trans h12 h23
  elim C _ _ h := SchemaAnnotEquiv.congr_ctx C.val C.property h

/-- Concrete full-schema context `{ "allOf": [□], "unevaluatedProperties": false }`. -/
def allOfUnevalPropsFalseCtx : DialectPreservingSchemaCtx :=
  ⟨.frame (.allOf { unevaluatedProperties := some (.bool false) } [] []) .hole, rfl⟩

/--
**Negative Full-Language Cslib Congruence Theorem (`SchemaEquiv`)**:
Under the **exact same** 17-keyword `HasContext Schema` instance where `SchemaAnnotEquiv` IS a
`LawfulCongruence`, raw validation equivalence `SchemaEquiv Specification.draft202012` is
**provably NOT** a `Cslib.LawfulCongruence`!
-/
theorem not_lawfulCongruence_schemaEquiv :
    IsEmpty (LawfulCongruence (SchemaEquiv Specification.draft202012)) := by
  constructor
  intro hcong
  let s1 : Schema := .obj { properties := some [("a", .bool true)] }
  let s2 : Schema := mkNot (mkNot s1)
  have heqv : SchemaEquiv Specification.draft202012 s1 s2 :=
    (not_not_equiv (spec := Specification.draft202012) rfl rfl).symm
  have hctx : SchemaEquiv Specification.draft202012
      (allOfUnevalPropsFalseCtx<[s1])
      (allOfUnevalPropsFalseCtx<[s2]) :=
    hcong.covariant.elim allOfUnevalPropsFalseCtx heqv
  have ⟨hpass, hfail⟩ := not_not_breaks_unevaluatedProperties
  have hplug1 : allOfUnevalPropsFalseCtx<[s1] =
      Schema.obj { allOf := some [s1], unevaluatedProperties := some (.bool false) } := rfl
  have hplug2 : allOfUnevalPropsFalseCtx<[s2] =
      Schema.obj { allOf := some [s2], unevaluatedProperties := some (.bool false) } := rfl
  rw [hplug1, hplug2] at hctx
  exact hfail ((hctx (.obj [("a", .num (Decimal.ofInt 1))])).mp hpass)

instance instCongruenceLocalExactObsEquiv (spec : Specification) :
    Congruence (LocalExactObsEquiv spec) := ⟨⟩

private theorem enterSubschema_instLoc_cslib (c : EvalCtx) (reg : Registry)
    (kws : List String) (s : Schema) :
    (c.enterSubschema reg kws s).instanceLocation = c.instanceLocation := by
  unfold EvalCtx.enterSubschema
  cases s with
  | bool _ => rfl
  | obj o =>
    dsimp only
    cases o.id with
    | none => rfl
    | some _ => dsimp only; split <;> rfl

/--
**Positive Full-Language Cslib Congruence Theorem (`LocalExactObsEquiv`)**:
Local exact observational equivalence `LocalExactObsEquiv spec` **IS** a genuine
`Cslib.LawfulCongruence` under the full 17-keyword `DialectPreservingSchemaCtx` `HasContext`
instance (strictly coarser than `SchemaAnnotEquiv`, ignoring descendant annotations!).
-/
scoped instance instLawfulCongruenceLocalExactObsEquiv (spec : Specification) :
    LawfulCongruence (LocalExactObsEquiv spec) where
  refl s reg baseUri scope v :=
    ⟨fun o ho => ⟨o, ho, localOutcomeRel_refl true _ v o⟩,
     fun o ho => ⟨o, ho, localOutcomeRel_refl true _ v o⟩⟩
  symm s1 s2 h reg baseUri scope v := by
    have hloc : ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s1).instanceLocation =
        ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s2).instanceLocation := by
      rw [enterSubschema_instLoc_cslib, enterSubschema_instLoc_cslib]
    rcases h reg baseUri scope v with ⟨h12, h21⟩
    exact ⟨fun o2 ho2 => let ⟨o1, ho1, hr⟩ := h21 o2 ho2; ⟨o1, ho1, hloc ▸ localOutcomeRel_symm hr⟩,
           fun o1 ho1 => let ⟨o2, ho2, hr⟩ := h12 o1 ho1; ⟨o2, ho2, hloc ▸ localOutcomeRel_symm hr⟩⟩
  trans s1 s2 s3 h12 h23 reg baseUri scope v := by
    have hloc : ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s1).instanceLocation =
        ((mkScopeCtx JsonPointer.empty baseUri spec scope).enterSubschema reg [] s2).instanceLocation := by
      rw [enterSubschema_instLoc_cslib, enterSubschema_instLoc_cslib]
    rcases h12 reg baseUri scope v with ⟨f12, b12⟩
    rcases h23 reg baseUri scope v with ⟨f23, b23⟩
    exact ⟨fun o1 ho1 =>
             let ⟨o2, ho2, hr12⟩ := f12 o1 ho1
             let ⟨o3, ho3, hr23⟩ := f23 o2 ho2
             ⟨o3, ho3, localOutcomeRel_trans hr12 (hloc ▸ hr23)⟩,
           fun o3 ho3 =>
             let ⟨o2, ho2, hr23⟩ := b23 o3 ho3
             let ⟨o1, ho1, hr12⟩ := b12 o2 ho2
             ⟨o1, ho1, localOutcomeRel_trans hr12 (hloc ▸ hr23)⟩⟩
  elim C _ _ h := LocalExactObsEquiv.congr_ctx C.val C.property h

/-- **Cslib Full Abstraction Theorem (Unrestricted 17-Keyword Contexts)**:
Using Cslib's `C<[s]` plugging notation over `DialectPreservingSchemaCtx`, two schemas have
identical validity in EVERY 17-keyword dialect-preserving context (across all registries, scopes,
and JSON values) **if and only if** they satisfy `LocalExactObsEquiv spec`. -/
theorem localExactObsEquiv_iff_cslib_ctxEquiv {spec : Specification}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    {s1 s2 : Schema} :
    LocalExactObsEquiv spec s1 s2 ↔
      ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope)
        (C : DialectPreservingSchemaCtx) (v : Value),
        let c := mkScopeCtx JsonPointer.empty baseUri spec scope
        Validates reg (c.enterSubschema reg [] (C<[s1])) (C<[s1]) v ↔
        Validates reg (c.enterSubschema reg [] (C<[s2])) (C<[s2]) v := by
  rw [localExactObsEquiv_iff_unrestrictedCtxEquiv happ hunev]
  exact ⟨fun h reg b sc C v => h reg b sc C.val C.property v,
         fun h reg b sc C hnd v => h reg b sc ⟨C, hnd⟩ v⟩

/-- **Coarsest Cslib Congruence Theorem**:
`LocalExactObsEquiv spec` is the **unique coarsest** `Cslib.LawfulCongruence` under
`DialectPreservingSchemaCtx` that refines unrestricted root validation equivalence: ANY
`LawfulCongruence R` implying root validity equivalence is contained in `LocalExactObsEquiv spec`! -/
theorem localExactObsEquiv_coarsest_congruence {spec : Specification}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    {R : Schema → Schema → Prop} [Congruence R] [hcong : LawfulCongruence R]
    (hrefine : ∀ a b, R a b →
      ∀ (reg : Registry) (baseUri : String) (scope : DynamicScope) (v : Value),
        let c := mkScopeCtx JsonPointer.empty baseUri spec scope
        Validates reg (c.enterSubschema reg [] a) a v ↔
        Validates reg (c.enterSubschema reg [] b) b v)
    {s1 s2 : Schema} (h : R s1 s2) :
    LocalExactObsEquiv spec s1 s2 :=
  (localExactObsEquiv_iff_cslib_ctxEquiv happ hunev).mpr fun reg b sc C v =>
    hrefine (C<[s1]) (C<[s2]) (hcong.covariant.elim C h) reg b sc v

/-- Standard (`NoSpoofedUnknown`) dialect-preserving 17-keyword contexts. -/
abbrev StdDialectPreservingSchemaCtx : Type :=
  { C : SchemaCtx // C.noDialectSwitch = true ∧ C.noSpoofedUnknown = true }

/-- **Cslib Full Abstraction Theorem (Standard JSON Schema Contexts)**:
Over all standard (`RegistryNoSpoofedUnknown`) registries, standard 17-keyword contexts
`C : StdDialectPreservingSchemaCtx`, and well-formed JSON values `v✓`, contextual equivalence
coincides *exactly* with `LocalObsEquiv spec`. -/
theorem localObsEquiv_iff_cslib_stdCtxEquiv {spec : Specification}
    (happ : spec.vocabularies.applicator = true)
    (hunev : spec.vocabularies.unevaluated = true)
    (hval : spec.vocabularies.validation = true)
    {s1 s2 : Schema} :
    LocalObsEquiv spec s1 s2 ↔
      ∀ (reg : Registry), RegistryNoSpoofedUnknown reg →
        ∀ (baseUri : String) (scope : DynamicScope)
          (C : StdDialectPreservingSchemaCtx) (v : Value), v✓ →
          let c := mkScopeCtx JsonPointer.empty baseUri spec scope
          Validates reg (c.enterSubschema reg [] (C.val.plug s1)) (C.val.plug s1) v ↔
          Validates reg (c.enterSubschema reg [] (C.val.plug s2)) (C.val.plug s2) v := by
  rw [localObsEquiv_iff_stdCtxEquiv happ hunev hval]
  exact ⟨fun h reg hr b sc C v hwf => h reg hr b sc C.val C.property.1 C.property.2 v hwf,
         fun h reg hr b sc C hnd hnsu v hwf => h reg hr b sc ⟨C, hnd, hnsu⟩ v hwf⟩

/-- **Complete 4-Level Cslib Strictness Hierarchy**:
`SchemaAnnotEquiv ⊊ LocalExactObsEquiv = UnrestrictedCtxEquiv ⊊ LocalObsEquiv = StdCtxEquiv ⊊ ValidEquiv`
on Draft 2020-12, with explicit separating schemas for every strict inclusion. -/
theorem draft202012_cslib_strictness_hierarchy :
    (∀ s1 s2, SchemaAnnotEquiv Specification.draft202012 s1 s2 →
        LocalExactObsEquiv Specification.draft202012 s1 s2) ∧
    (∃ s1 s2, LocalExactObsEquiv Specification.draft202012 s1 s2 ∧
        ¬SchemaAnnotEquiv Specification.draft202012 s1 s2) ∧
    (∀ s1 s2, LocalExactObsEquiv Specification.draft202012 s1 s2 →
        LocalObsEquiv Specification.draft202012 s1 s2) ∧
    (∃ s1 s2, LocalObsEquiv Specification.draft202012 s1 s2 ∧
        ¬LocalExactObsEquiv Specification.draft202012 s1 s2) ∧
    (∀ s1 s2, LocalObsEquiv Specification.draft202012 s1 s2 →
        ValidEquiv Specification.draft202012 s1 s2) ∧
    (∃ s1 s2, ValidEquiv Specification.draft202012 s1 s2 ∧
        ¬LocalObsEquiv Specification.draft202012 s1 s2) := by
  refine ⟨fun _ _ => schemaAnnotEquiv_imp_localExactObsEquiv, ?_,
          fun _ _ => localExactObsEquiv_imp_localObsEquiv, ?_,
          fun _ _ h reg hreg b sc v hwf =>
            localObsEquiv_imp_stdCtxEquiv h reg hreg b sc .hole rfl rfl v hwf, ?_⟩
  · rcases schemaAnnotEquiv_strictly_finer_unrestricted with ⟨s1, s2, hu, hna⟩
    exact ⟨s1, s2, draft202012_unrestricted_full_abstraction.mpr hu, hna⟩
  · rcases unrestrictedCtxEquiv_strictly_finer_std with ⟨s1, s2, hs, hnu⟩
    exact ⟨s1, s2, draft202012_std_full_abstraction.mpr hs,
      fun h => hnu (draft202012_unrestricted_full_abstraction.mp h)⟩
  · rcases stdCtxEquiv_strictly_finer_validEquiv with ⟨s1, s2, hv, hns⟩
    exact ⟨s1, s2, hv, fun h => hns (draft202012_std_full_abstraction.mp h)⟩

end FullSchemaCongruenceAndNonCongruence

/-! ### 3. Unindexed Operational Cslib `LTS` & `GuardedInvariant` Termination Bridge -/

/-- Labels for in-place JSON Schema transitions (steps that do not shrink the JSON `Value`). -/
inductive InPlaceLabel where
  | ref (uri : String)
  | dynamicRef (uri : String)
  | allOf (idx : Nat)
  | anyOf (idx : Nat)
  | oneOf (idx : Nat)
  | not
  | ifCond
  | ifThen
  | ifElse
  | dependentSchema (key : String)
  deriving DecidableEq, Repr

/--
**Unindexed operational single-step in-place transition relation** on raw `(EvalCtx × Schema)` pairs
(no synthetic depth counter or invariant baked into the state; list combinators bind exact index
`subs[i]? = some sub`).
-/
inductive InPlaceOpTr (reg : Registry) :
    (EvalCtx × Schema) → InPlaceLabel → (EvalCtx × Schema) → Prop where
  | ref {ctx : EvalCtx} {o : SchemaObj} {refStr : String} {t : ResolvedTarget}
      (hcore : ctx.spec.vocabularies.core = true)
      (ho : o.ref = some refStr)
      (hres : reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr = some t) :
      InPlaceOpTr reg (ctx, .obj o) (.ref refStr) (ctx.fromResolved t, t.schema)
  | dynamicRef {ctx : EvalCtx} {o : SchemaObj} {drefStr : String} {t : ResolvedTarget}
      (hcore : ctx.spec.vocabularies.core = true)
      (ho : o.dynamicRef = some drefStr)
      (hres : reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr = some t) :
      InPlaceOpTr reg (ctx, .obj o) (.dynamicRef drefStr) (ctx.fromResolved t, t.schema)
  | allOf {ctx : EvalCtx} {o : SchemaObj} {subs : List Schema} {i : Nat} {sub : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.allOf = some subs) (hget : subs[i]? = some sub) :
      InPlaceOpTr reg (ctx, .obj o) (.allOf i) (ctx.enterSubschema reg ["allOf", toString i] sub, sub)
  | anyOf {ctx : EvalCtx} {o : SchemaObj} {subs : List Schema} {i : Nat} {sub : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.anyOf = some subs) (hget : subs[i]? = some sub) :
      InPlaceOpTr reg (ctx, .obj o) (.anyOf i) (ctx.enterSubschema reg ["anyOf", toString i] sub, sub)
  | oneOf {ctx : EvalCtx} {o : SchemaObj} {subs : List Schema} {i : Nat} {sub : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.oneOf = some subs) (hget : subs[i]? = some sub) :
      InPlaceOpTr reg (ctx, .obj o) (.oneOf i) (ctx.enterSubschema reg ["oneOf", toString i] sub, sub)
  | not {ctx : EvalCtx} {o : SchemaObj} {sub : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.«not» = some sub) :
      InPlaceOpTr reg (ctx, .obj o) .not (ctx.enterSubschema reg ["not"] sub, sub)
  | ifCond {ctx : EvalCtx} {o : SchemaObj} {ifS : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.«if» = some ifS) :
      InPlaceOpTr reg (ctx, .obj o) .ifCond (ctx.enterSubschema reg ["if"] ifS, ifS)
  | ifThen {ctx : EvalCtx} {o : SchemaObj} {ifS thenS : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.«if» = some ifS) (ht : o.«then» = some thenS) :
      InPlaceOpTr reg (ctx, .obj o) .ifThen (ctx.enterSubschema reg ["then"] thenS, thenS)
  | ifElse {ctx : EvalCtx} {o : SchemaObj} {ifS elseS : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.«if» = some ifS) (he : o.«else» = some elseS) :
      InPlaceOpTr reg (ctx, .obj o) .ifElse (ctx.enterSubschema reg ["else"] elseS, elseS)
  | dependentSchema {ctx : EvalCtx} {o : SchemaObj}
      {deps : List (String × Schema)} {k : String} {sub : Schema}
      (ha : ctx.spec.vocabularies.applicator = true)
      (ho : o.dependentSchemas = some deps) (hmem : (k, sub) ∈ deps) :
      InPlaceOpTr reg (ctx, .obj o) (.dependentSchema k)
        (ctx.enterSubschema reg ["dependentSchemas", k] sub, sub)

/-- The raw unindexed `Cslib.LTS` of operational in-place transitions for a `Registry`. -/
def inPlaceOpLTS (reg : Registry) : LTS (EvalCtx × Schema) InPlaceLabel where
  Tr := InPlaceOpTr reg

/-- Key semantic bridge: every operational `InPlaceOpTr` step from a state satisfying
`InPlaceStep reg D P d` strictly decreases the step rank `d` (proving `d ≥ 1` and preserving
`InPlaceStep` at `d - 1`). -/
theorem inPlaceOpTr_preserves_inPlaceStep {reg : Registry} {D : Nat}
    {P : EvalCtx → Schema → Prop} {d : Nat} {p1 p2 : EvalCtx × Schema} {μ : InPlaceLabel}
    (hstep : InPlaceStep reg D P d p1.1 p1.2)
    (htr : InPlaceOpTr reg p1 μ p2) :
    ∃ d', d = d' + 1 ∧ InPlaceStep reg D P d' p2.1 p2.2 := by
  cases htr with
  | ref hcore ho hres =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have href := hstep.1 hcore
      rw [ho] at href
      rcases href with ⟨t', hres', hnext⟩
      rw [hres] at hres'
      injection hres' with ht; subst ht
      exact hnext
  | dynamicRef hcore ho hres =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have hdref := hstep.2.1 hcore
      rw [ho] at hdref
      rcases hdref with ⟨t', hres', hnext⟩
      rw [hres] at hres'
      injection hres' with ht; subst ht
      exact hnext
  | allOf ha ho hget =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).1
      rw [ho] at happ
      exact happ _ _ (List.mem_of_getElem? hget)
  | anyOf ha ho hget =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.1
      rw [ho] at happ
      exact happ _ _ (List.mem_of_getElem? hget)
  | oneOf ha ho hget =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.1
      rw [ho] at happ
      exact happ _ _ (List.mem_of_getElem? hget)
  | not ha ho =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.2.1
      rw [ho] at happ
      exact happ
  | ifCond ha ho =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.2.2.1
      rw [ho] at happ
      exact happ.1
  | ifThen ha ho ht =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.2.2.1
      rw [ho] at happ
      have hth := happ.2.1
      rw [ht] at hth
      exact hth
  | ifElse ha ho he =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.2.2.1
      rw [ho] at happ
      have hel := happ.2.2
      rw [he] at hel
      exact hel
  | dependentSchema ha ho hmem =>
    cases d with
    | zero => cases hstep
    | succ d' =>
      refine ⟨d', rfl, ?_⟩
      have happ := (hstep.2.2.1 ha).2.2.2.2.2.1
      rw [ho] at happ
      exact happ _ hmem

/-- **Non-tautological trace-length bound**: from any `(c, s)` satisfying `InPlaceStep reg D P d`,
every multistep operational trace in `inPlaceOpLTS reg` has length at most `d`. -/
theorem inPlaceOpLTS_mtr_length_le {reg : Registry} {D : Nat}
    {P : EvalCtx → Schema → Prop} {d : Nat} {p1 p2 : EvalCtx × Schema}
    {μs : List InPlaceLabel}
    (hstep : InPlaceStep reg D P d p1.1 p1.2)
    (hmtr : (inPlaceOpLTS reg).MTr p1 μs p2) :
    μs.length ≤ d := by
  induction hmtr generalizing d with
  | refl => exact Nat.zero_le _
  | stepL htr _ ih =>
    rcases inPlaceOpTr_preserves_inPlaceStep hstep htr with ⟨d', rfl, hnext⟩
    have hrest := ih hnext
    simp only [List.length_cons]
    omega

/-- Unindexed operational states reachable via `inPlaceOpLTS reg` from any root satisfying `G.inv`.
Notice there is NO depth counter or `InPlaceStep` proof carried in the state! -/
def ReachableInPlaceState (reg : Registry) (D : Nat) (G : GuardedInvariant reg D) : Type :=
  { p : EvalCtx × Schema // ∃ c0 s0 μs, G.inv c0 s0 ∧ (inPlaceOpLTS reg).MTr (c0, s0) μs p }

/-- The operational sub-LTS on `ReachableInPlaceState reg D G` (transitions are literally
`InPlaceOpTr reg`). -/
def guardedInPlaceLTS (reg : Registry) (D : Nat) (G : GuardedInvariant reg D) :
    LTS (ReachableInPlaceState reg D G) InPlaceLabel where
  Tr a μ b := InPlaceOpTr reg a.val μ b.val

private theorem guardedInPlaceLTS_mtr_lift {reg : Registry} {D : Nat}
    {G : GuardedInvariant reg D} {s1 s2 : ReachableInPlaceState reg D G}
    {μs : List InPlaceLabel}
    (hmtr : (guardedInPlaceLTS reg D G).MTr s1 μs s2) :
    (inPlaceOpLTS reg).MTr s1.val μs s2.val := by
  induction hmtr with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL htr ih

/-- **Non-tautological Cslib `LTS.Bounded` Theorem**:
Every `GuardedInvariant reg D` makes the unindexed operational LTS `guardedInPlaceLTS reg D G`
globally bounded (`BoundedUpTo (D + 1)`), proved directly from `G.closed` and `InPlaceStep`! -/
instance guardedInPlaceLTS_bounded (reg : Registry) (D : Nat) (G : GuardedInvariant reg D) :
    (guardedInPlaceLTS reg D G).Bounded where
  bounded := ⟨D + 1, fun s1 μs s2 hmtr => by
    rcases s1.property with ⟨c0, s0, μs0, hinv0, hreach0⟩
    have hstep0 : InPlaceStep reg D G.inv D c0 s0 := G.closed c0 s0 hinv0
    have hlift : (inPlaceOpLTS reg).MTr s1.val μs s2.val := guardedInPlaceLTS_mtr_lift hmtr
    have hcomp : (inPlaceOpLTS reg).MTr (c0, s0) (μs0 ++ μs) s2.val :=
      LTS.MTr.comp (inPlaceOpLTS reg) hreach0 hlift
    have hlen : (μs0 ++ μs).length ≤ D := inPlaceOpLTS_mtr_length_le hstep0 hcomp
    simp only [List.length_append] at hlen
    omega⟩

/-- Via Cslib's `LTS.bounded_terminating`, every `GuardedInvariant` operational LTS is `Terminating`. -/
theorem guardedInPlaceLTS_terminating (reg : Registry) (D : Nat) (G : GuardedInvariant reg D) :
    (guardedInPlaceLTS reg D G).Terminating :=
  inferInstance

/-- Via Cslib's `LTS.terminating_acyclic`, every `GuardedInvariant` operational LTS is `Acyclic`. -/
theorem guardedInPlaceLTS_acyclic (reg : Registry) (D : Nat) (G : GuardedInvariant reg D) :
    (guardedInPlaceLTS reg D G).Acyclic :=
  inferInstance

/-- **Joint Operational & Denotational Soundness (`evalFuel` + `inPlaceOpLTS`)**:
Any root `(c, s)` satisfying `G.inv c s` simultaneously:
1. Terminates in `evalFuel` (witnessed by `Guarded reg c s`, with explicit fuel bound
   `(v.size - 1) * (D + 1) + D + 1`), AND
2. Admits no operational in-place trace in `inPlaceOpLTS reg` longer than `D` steps! -/
theorem guardedInvariant_evalFuel_and_opLTS {reg : Registry} {D : Nat}
    (G : GuardedInvariant reg D) {c : EvalCtx} {s : Schema} (hinv : G.inv c s) :
    (∀ v : Value, Terminates reg c s v) ∧
    (∀ μs p', (inPlaceOpLTS reg).MTr (c, s) μs p' → μs.length ≤ D) :=
  ⟨fun _ => Terminates.of_guarded (Guarded.of_invariant G hinv),
   fun _ _ hmtr => inPlaceOpLTS_mtr_length_le (G.closed c s hinv) hmtr⟩

/-- **Finite-State Converse via Cslib's `LTS.Acyclic.toBoundedUpTo`**:
Any finite sub-LTS `S ⊆ EvalCtx × Schema` of `inPlaceOpLTS reg` that is `LTS.Acyclic` is
automatically bounded by `Nat.card S` steps (every in-place resolution chain terminates in strictly
fewer than `Nat.card S` steps)! -/
theorem inPlaceSubLTS_bounded_of_finite_acyclic (reg : Registry)
    (S : Set (EvalCtx × Schema)) [Finite S]
    (hacyc : (⟨fun a μ b => InPlaceOpTr reg a.val μ b.val⟩ : LTS S InPlaceLabel).Acyclic) :
    (⟨fun a μ b => InPlaceOpTr reg a.val μ b.val⟩ : LTS S InPlaceLabel).BoundedUpTo (Nat.card S) :=
  hacyc.toBoundedUpTo

/-- Operational in-place Cslib `LTS` of the official Draft 2020-12 meta-schema (all 8 linked
vocabulary resources in `Registry.standardMetaschemas`, depth bound `D = 5`). Automatically
`LTS.Bounded`, `LTS.Terminating`, and `LTS.Acyclic`! -/
abbrev draft202012MetaOpLTS :
    LTS (ReachableInPlaceState Registry.standardMetaschemas 5 draft202012MetaGuardedInvariant) InPlaceLabel :=
  guardedInPlaceLTS Registry.standardMetaschemas 5 draft202012MetaGuardedInvariant

/-- Operational in-place Cslib `LTS` of the official JSON Schema v1 meta-schema (including
in-place `$dynamicRef: "extension"` and recursive `$dynamicRef: "meta"`, depth bound `D = 4`).
Automatically `LTS.Bounded`, `LTS.Terminating`, and `LTS.Acyclic`! -/
abbrev v1MetaOpLTS :
    LTS (ReachableInPlaceState Registry.standardMetaschemas 4 v1MetaGuardedInvariant) InPlaceLabel :=
  guardedInPlaceLTS Registry.standardMetaschemas 4 v1MetaGuardedInvariant

/-- Every operational in-place resolution trace from the official Draft 2020-12 meta-schema root
terminates in at most `5` steps. -/
theorem draft202012_metaschema_opLTS_bounded_le_5 (μs : List InPlaceLabel) (p' : EvalCtx × Schema)
    (hmtr : (inPlaceOpLTS Registry.standardMetaschemas).MTr
      (draft202012MetaCtx, Referencing.Metaschemas.draft202012SchemaTyped.toCore) μs p') :
    μs.length ≤ 5 :=
  (guardedInvariant_evalFuel_and_opLTS draft202012MetaGuardedInvariant
    draft202012MetaGuardedInvariant_root).2 μs p' hmtr

/-- Every operational in-place resolution trace from the official JSON Schema v1 meta-schema root
terminates in at most `4` steps. -/
theorem v1_metaschema_opLTS_bounded_le_4 (μs : List InPlaceLabel) (p' : EvalCtx × Schema)
    (hmtr : (inPlaceOpLTS Registry.standardMetaschemas).MTr
      (v1MetaCtx, Referencing.Metaschemas.v1SchemaTyped.toCore) μs p') :
    μs.length ≤ 4 :=
  (guardedInvariant_evalFuel_and_opLTS v1MetaGuardedInvariant
    v1MetaGuardedInvariant_root).2 μs p' hmtr

/-! ### 4. Cslib `Acceptor`, Complete `Language.IsRegular` & Pure-Regular `Regex.Pattern` → `εNA` Bridge -/

/-- Compiled JSON Schema ECMA-262 regular expressions as a Cslib `Acceptor` over `Char`. -/
instance instAcceptorCompiledRegex : Acceptor Jsonschema.Regex.Compiled Char where
  Accepts r cs := Jsonschema.Regex.isMatch r (String.ofList cs) = true

@[simp]
theorem accepts_compiledRegex_iff (r : Jsonschema.Regex.Compiled) (cs : List Char) :
    Acceptor.Accepts r cs ↔ Jsonschema.Regex.isMatch r (String.ofList cs) = true :=
  Iff.rfl

theorem mem_compiledRegex_language (r : Jsonschema.Regex.Compiled) (cs : List Char) :
    cs ∈ Acceptor.language r ↔ Jsonschema.Regex.isMatch r (String.ofList cs) = true :=
  Iff.rfl

/-- Agreement between Cslib's `Acceptor.language` and JSON Schema `{ "pattern": pat }` validation
on string instances. -/
theorem pattern_validates_iff_mem_acceptor_language
    {spec : Specification} (hv : spec.vocabularies.validation = true)
    {pat : String} {r : Jsonschema.Regex.Compiled} (hc : Jsonschema.Regex.compile pat = .ok r)
    (cs : List Char) :
    ValidatesClosed spec (.obj { pattern := some pat }) (.str (String.ofList cs)) ↔
      cs ∈ Acceptor.language r := by
  have hfast := evalFastNoAnnot_iff_validatesClosed spec (.obj { pattern := some pat })
    (.str (String.ofList cs)) rfl (by simp [noSubVocabSwitch, optBool])
  rw [← hfast, evalFastNoAnnot_obj_unfold, evalValidationFast_eq, mem_compiledRegex_language]
  cases spec.vocabularies.applicator <;>
    simp [evalValidationB, hv, optBool, checkPatternB, Jsonschema.Regex.test_eq_isMatch hc]

/-- The formal language (`Language Char`) of strings accepted by a closed JSON Schema `s`. -/
def stringLanguage (spec : Specification) (s : Schema) : Language Char :=
  { cs | ValidatesClosed spec s (.str (String.ofList cs)) }

@[simp]
theorem mem_stringLanguage {spec : Specification} {s : Schema} {cs : List Char} :
    cs ∈ stringLanguage spec s ↔ ValidatesClosed spec s (.str (String.ofList cs)) :=
  Iff.rfl

/-- `stringLanguage spec (.bool b)` is regular (`⊤` for `true`, `0` for `false`). -/
theorem isRegular_stringLanguage_bool (spec : Specification) (b : Bool) :
    (stringLanguage spec (.bool b)).IsRegular := by
  cases b with
  | true =>
    have heq : stringLanguage spec (.bool true) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (.bool true) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      exact validates_bool_true _ _ _
    rw [heq]; exact Cslib.Language.IsRegular.top
  | false =>
    have heq : stringLanguage spec (.bool false) = 0 := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (.bool false) (.str (String.ofList cs)) ↔ cs ∈ (∅ : Set (List Char))
      simp only [Set.mem_empty_iff_false, iff_false]
      exact not_validates_bool_false _ _ _
    rw [heq]; exact Cslib.Language.IsRegular.zero

/-- **Cslib Regular Language Theorem for `type`**:
`stringLanguage spec { "type": t }` is regular for EVERY `SimpleType` (`⊤` when `t = .string` or
`validation = false`, `0` otherwise)! -/
theorem isRegular_stringLanguage_type (spec : Specification) (t : SimpleType) :
    (stringLanguage spec (mkType t)).IsRegular := by
  cases hval : spec.vocabularies.validation with
  | false =>
    have heq : stringLanguage spec (mkType t) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkType t) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkType t)
        (.str (String.ofList cs)) rfl (by simp [mkType, noSubVocabSwitch, optBool])
      rw [← hfast, mkType, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      cases spec.vocabularies.applicator <;> simp [evalValidationB, hval]
    rw [heq]; exact Cslib.Language.IsRegular.top
  | true =>
    cases ht : t with
    | string =>
      have heq : stringLanguage spec (mkType .string) = ⊤ := by
        ext cs
        rw [mem_stringLanguage]
        change ValidatesClosed spec (mkType .string) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
        simp only [Set.mem_univ, iff_true]
        have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkType .string)
          (.str (String.ofList cs)) rfl (by simp [mkType, noSubVocabSwitch, optBool])
        rw [← hfast, mkType, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
        cases spec.vocabularies.applicator <;> simp [evalValidationB, hval, optBool, checkTypeB, SimpleType.matchesB]
      rw [heq]; exact Cslib.Language.IsRegular.top
    | null | boolean | object | array | number | integer =>
      have heq : stringLanguage spec (mkType t) = 0 := by
        ext cs
        rw [mem_stringLanguage]
        change ValidatesClosed spec (mkType t) (.str (String.ofList cs)) ↔ cs ∈ (∅ : Set (List Char))
        simp only [Set.mem_empty_iff_false, iff_false]
        have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkType t)
          (.str (String.ofList cs)) rfl (by simp [mkType, noSubVocabSwitch, optBool])
        rw [← hfast, mkType, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
        cases spec.vocabularies.applicator <;> simp [evalValidationB, hval, optBool, checkTypeB, SimpleType.matchesB, ht]
      rw [← ht, heq]; exact Cslib.Language.IsRegular.zero

/-- Specialized headline theorem for `{ "type": "string" }`. -/
theorem isRegular_stringLanguage_type_string (spec : Specification) :
    (stringLanguage spec (mkType .string)).IsRegular :=
  isRegular_stringLanguage_type spec .string

private def saturatingCounterFLTS (n : Nat) : FLTS (Fin (n + 1)) Char where
  tr k _ := if h : k.val < n then ⟨k.val + 1, by omega⟩ else ⟨n, Nat.lt_succ_self n⟩

private theorem saturatingCounterFLTS_mtr (n : Nat) (k : Fin (n + 1)) (cs : List Char) :
    ((saturatingCounterFLTS n).mtr k cs).val = min (k.val + cs.length) n := by
  induction cs generalizing k with
  | nil =>
    simp [FLTS.mtr]
    omega
  | cons c rest ih =>
    simp only [FLTS.mtr, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    unfold saturatingCounterFLTS
    dsimp only
    split_ifs with h
    · dsimp only; omega
    · dsimp only; omega

/-- **Cslib Regular Language Theorem for `minLength`**:
`stringLanguage spec { "minLength": n }` is formally `Language.IsRegular`, witnessed by an
explicit `(n + 1)`-state `Cslib.Automata.DA.FinAcc` DFA! -/
theorem isRegular_stringLanguage_minLength (spec : Specification) (n : Nat) :
    (stringLanguage spec (mkMinLength n)).IsRegular := by
  cases hval : spec.vocabularies.validation with
  | false =>
    have heq : stringLanguage spec (mkMinLength n) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkMinLength n) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkMinLength n)
        (.str (String.ofList cs)) rfl (by simp [mkMinLength, noSubVocabSwitch, optBool])
      rw [← hfast, mkMinLength, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      cases spec.vocabularies.applicator <;> simp [evalValidationB, hval]
    rw [heq]; exact Cslib.Language.IsRegular.top
  | true =>
    rw [Cslib.Language.IsRegular.iff_dfa]
    refine ⟨Fin (n + 1), inferInstance,
      ⟨⟨saturatingCounterFLTS n, 0⟩, { ⟨n, Nat.lt_succ_self n⟩ }⟩, ?_⟩
    ext cs
    simp only [Acceptor.mem_language, Acceptor.Accepts, Set.mem_singleton_iff, mem_stringLanguage]
    have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkMinLength n)
      (.str (String.ofList cs)) rfl (by simp [mkMinLength, noSubVocabSwitch, optBool])
    rw [← hfast, mkMinLength, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
    have hmtr : ((saturatingCounterFLTS n).mtr 0 cs).val = min cs.length n := by
      simpa using saturatingCounterFLTS_mtr n 0 cs
    have hlen : (String.ofList cs).length = cs.length := String.length_ofList
    cases spec.vocabularies.applicator <;>
      simp [evalValidationB, hval, optBool, checkMinLengthB, hlen, Fin.ext_iff, hmtr]

/-- **Cslib Regular Language Theorem for `maxLength`**:
`stringLanguage spec { "maxLength": n }` is formally `Language.IsRegular`, witnessed by an
explicit `(n + 2)`-state `Cslib.Automata.DA.FinAcc` DFA! -/
theorem isRegular_stringLanguage_maxLength (spec : Specification) (n : Nat) :
    (stringLanguage spec (mkMaxLength n)).IsRegular := by
  cases hval : spec.vocabularies.validation with
  | false =>
    have heq : stringLanguage spec (mkMaxLength n) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkMaxLength n) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkMaxLength n)
        (.str (String.ofList cs)) rfl (by simp [mkMaxLength, noSubVocabSwitch, optBool])
      rw [← hfast, mkMaxLength, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      cases spec.vocabularies.applicator <;> simp [evalValidationB, hval]
    rw [heq]; exact Cslib.Language.IsRegular.top
  | true =>
    rw [Cslib.Language.IsRegular.iff_dfa]
    refine ⟨Fin (n + 2), inferInstance,
      ⟨⟨saturatingCounterFLTS (n + 1), 0⟩, { k | k.val ≤ n }⟩, ?_⟩
    ext cs
    simp only [Acceptor.mem_language, Acceptor.Accepts, Set.mem_ofPred_eq, mem_stringLanguage]
    have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkMaxLength n)
      (.str (String.ofList cs)) rfl (by simp [mkMaxLength, noSubVocabSwitch, optBool])
    rw [← hfast, mkMaxLength, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
    have hmtr : ((saturatingCounterFLTS (n + 1)).mtr 0 cs).val = min cs.length (n + 1) := by
      simpa using saturatingCounterFLTS_mtr (n + 1) 0 cs
    have hlen : (String.ofList cs).length = cs.length := String.length_ofList
    cases spec.vocabularies.applicator <;>
      simp [evalValidationB, hval, optBool, checkMaxLengthB, hlen, hmtr]

private theorem isRegular_singleton_word (w : List Char) :
    ({w} : Language Char).IsRegular := by
  induction w with
  | nil => exact Cslib.Language.IsRegular.one
  | cons c rest ih =>
    have heq : ({c :: rest} : Language Char) = ({[c]} : Language Char) * ({rest} : Language Char) := by
      ext xs
      rw [Language.mem_mul]
      change xs = c :: rest ↔ ∃ a ∈ ({[c]} : Set (List Char)), ∃ b ∈ ({rest} : Set (List Char)), a ++ b = xs
      constructor
      · rintro rfl; exact ⟨[c], rfl, rest, rfl, rfl⟩
      · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    rw [heq]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char c) ih

/-- **Cslib Regular Language Theorem for `const` strings**:
`stringLanguage spec { "const": s }` is formally `Language.IsRegular`. -/
theorem isRegular_stringLanguage_const_str (spec : Specification) (str : String) :
    (stringLanguage spec (mkConst (.str str))).IsRegular := by
  cases hval : spec.vocabularies.validation with
  | false =>
    have heq : stringLanguage spec (mkConst (.str str)) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkConst (.str str)) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkConst (.str str))
        (.str (String.ofList cs)) rfl (by simp [mkConst, noSubVocabSwitch, optBool])
      rw [← hfast, mkConst, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      cases spec.vocabularies.applicator <;> simp [evalValidationB, hval]
    rw [heq]; exact Cslib.Language.IsRegular.top
  | true =>
    have heq : stringLanguage spec (mkConst (.str str)) = {str.toList} := by
      ext cs
      simp only [mem_stringLanguage]
      have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkConst (.str str))
        (.str (String.ofList cs)) rfl (by simp [mkConst, noSubVocabSwitch, optBool])
      rw [← hfast, mkConst, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      have heqv : (Value.str (String.ofList cs)).eqvB (.str str) = true ↔ cs = str.toList := by
        rw [Value.eqvB_iff_eqv, Value.eqv.eq_def]
        exact ⟨fun h => by rw [← h, String.toList_ofList], fun h => by rw [h, String.ofList_toList]⟩
      cases spec.vocabularies.applicator <;>
        (simp [evalValidationB, hval, optBool, checkConstB, heqv]; rfl)
    rw [heq]
    exact isRegular_singleton_word str.toList

/-- Closure of regular JSON Schema string languages under `not`. -/
theorem isRegular_stringLanguage_not {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {s : Schema}
    (hn : s.noRootId = true)
    (ht : ∀ cs : List Char, Terminates Registry.empty (closedCtx spec) s (.str (String.ofList cs)))
    (hreg : (stringLanguage spec s).IsRegular) :
    (stringLanguage spec (mkNot s)).IsRegular := by
  have heq : stringLanguage spec (mkNot s) = (stringLanguage spec s)ᶜ := by
    ext cs
    simp only [mem_stringLanguage]
    exact validates_not_iff Registry.empty (closedCtx spec) ha hn (ht cs)
  rw [heq]
  exact Cslib.Language.IsRegular.compl hreg

/-- Closure of regular JSON Schema string languages under `allOf`. -/
theorem isRegular_stringLanguage_allOf {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {ss : List Schema}
    (hn : ∀ s ∈ ss, s.noRootId = true)
    (ht : ∀ s ∈ ss, ∀ cs : List Char,
      Terminates Registry.empty (closedCtx spec) s (.str (String.ofList cs)))
    (hreg : ∀ s ∈ ss, (stringLanguage spec s).IsRegular) :
    (stringLanguage spec (mkAllOf ss)).IsRegular := by
  induction ss with
  | nil =>
    have heq : stringLanguage spec (mkAllOf []) = ⊤ := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkAllOf []) (.str (String.ofList cs)) ↔ cs ∈ (Set.univ : Set (List Char))
      simp only [Set.mem_univ, iff_true]
      exact (allOf_nil_equiv_true ha (.str (String.ofList cs))).mpr (validates_bool_true _ _ _)
    rw [heq]; exact Cslib.Language.IsRegular.top
  | cons x rest ih =>
    have heq : stringLanguage spec (mkAllOf (x :: rest)) =
        stringLanguage spec x ⊓ stringLanguage spec (mkAllOf rest) := by
      ext cs
      simp only [mem_stringLanguage, Language.mem_inf]
      change Validates Registry.empty (closedCtx spec) (mkAllOf (x :: rest)) (.str (String.ofList cs)) ↔
        Validates Registry.empty (closedCtx spec) x (.str (String.ofList cs)) ∧
        Validates Registry.empty (closedCtx spec) (mkAllOf rest) (.str (String.ofList cs))
      rw [validates_allOf_iff Registry.empty (closedCtx spec) ha hn (fun s hs => ht s hs cs),
          validates_allOf_iff Registry.empty (closedCtx spec) ha
            (fun s hs => hn s (List.mem_cons_of_mem _ hs))
            (fun s hs => ht s (List.mem_cons_of_mem _ hs) cs)]
      simp
    rw [heq]
    exact Cslib.Language.IsRegular.inf (hreg x List.mem_cons_self)
      (ih (fun s hs => hn s (List.mem_cons_of_mem _ hs))
          (fun s hs => ht s (List.mem_cons_of_mem _ hs))
          (fun s hs => hreg s (List.mem_cons_of_mem _ hs)))

/-- Closure of regular JSON Schema string languages under `anyOf`. -/
theorem isRegular_stringLanguage_anyOf {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {ss : List Schema}
    (hn : ∀ s ∈ ss, s.noRootId = true)
    (ht : ∀ s ∈ ss, ∀ cs : List Char,
      Terminates Registry.empty (closedCtx spec) s (.str (String.ofList cs)))
    (hreg : ∀ s ∈ ss, (stringLanguage spec s).IsRegular) :
    (stringLanguage spec (mkAnyOf ss)).IsRegular := by
  induction ss with
  | nil =>
    have heq : stringLanguage spec (mkAnyOf []) = 0 := by
      ext cs
      rw [mem_stringLanguage]
      change ValidatesClosed spec (mkAnyOf []) (.str (String.ofList cs)) ↔ cs ∈ (∅ : Set (List Char))
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      exact not_validates_bool_false _ _ _ ((anyOf_nil_equiv_false ha (.str (String.ofList cs))).mp hv)
    rw [heq]; exact Cslib.Language.IsRegular.zero
  | cons x rest ih =>
    have heq : stringLanguage spec (mkAnyOf (x :: rest)) =
        stringLanguage spec x + stringLanguage spec (mkAnyOf rest) := by
      ext cs
      simp only [mem_stringLanguage, Language.mem_add]
      change Validates Registry.empty (closedCtx spec) (mkAnyOf (x :: rest)) (.str (String.ofList cs)) ↔
        Validates Registry.empty (closedCtx spec) x (.str (String.ofList cs)) ∨
        Validates Registry.empty (closedCtx spec) (mkAnyOf rest) (.str (String.ofList cs))
      rw [validates_anyOf_iff Registry.empty (closedCtx spec) ha hn (fun s hs => ht s hs cs),
          validates_anyOf_iff Registry.empty (closedCtx spec) ha
            (fun s hs => hn s (List.mem_cons_of_mem _ hs))
            (fun s hs => ht s (List.mem_cons_of_mem _ hs) cs)]
      simp
    rw [heq]
    exact Cslib.Language.IsRegular.add (hreg x List.mem_cons_self)
      (ih (fun s hs => hn s (List.mem_cons_of_mem _ hs))
          (fun s hs => ht s (List.mem_cons_of_mem _ hs))
          (fun s hs => hreg s (List.mem_cons_of_mem _ hs)))

/-- Closure of regular JSON Schema string languages under n-ary `oneOf`! -/
theorem isRegular_stringLanguage_oneOf {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {ss : List Schema}
    (hn : ∀ s ∈ ss, s.noRootId = true)
    (ht : ∀ s ∈ ss, ∀ cs : List Char,
      Terminates Registry.empty (closedCtx spec) s (.str (String.ofList cs)))
    (hreg : ∀ s ∈ ss, (stringLanguage spec s).IsRegular) :
    (stringLanguage spec (mkOneOf ss)).IsRegular := by
  induction ss with
  | nil =>
    have heq : stringLanguage spec (mkOneOf []) = 0 := by
      ext cs
      rw [mem_stringLanguage]
      change Validates Registry.empty (closedCtx spec) (mkOneOf []) (.str (String.ofList cs)) ↔
        cs ∈ (∅ : Set (List Char))
      rw [validates_oneOf_iff_count Registry.empty (closedCtx spec) ha (fun _ h => by cases h) (fun _ h => by cases h)]
      simp
    rw [heq]; exact Cslib.Language.IsRegular.zero
  | cons x rest ih =>
    have hrestN : ∀ s ∈ rest, s.noRootId = true := fun s hs => hn s (List.mem_cons_of_mem _ hs)
    have hrestT : ∀ s ∈ rest, ∀ cs : List Char,
        Terminates Registry.empty (closedCtx spec) s (.str (String.ofList cs)) :=
      fun s hs => ht s (List.mem_cons_of_mem _ hs)
    have hrestR : ∀ s ∈ rest, (stringLanguage spec s).IsRegular :=
      fun s hs => hreg s (List.mem_cons_of_mem _ hs)
    have heq : stringLanguage spec (mkOneOf (x :: rest)) =
        (stringLanguage spec x ⊓ (stringLanguage spec (mkAnyOf rest))ᶜ) +
        ((stringLanguage spec x)ᶜ ⊓ stringLanguage spec (mkOneOf rest)) := by
      ext cs
      simp only [mem_stringLanguage, Language.mem_add, Language.mem_inf]
      change Validates Registry.empty (closedCtx spec) (mkOneOf (x :: rest)) (.str (String.ofList cs)) ↔
        (Validates Registry.empty (closedCtx spec) x (.str (String.ofList cs)) ∧
         ¬Validates Registry.empty (closedCtx spec) (mkAnyOf rest) (.str (String.ofList cs))) ∨
        (¬Validates Registry.empty (closedCtx spec) x (.str (String.ofList cs)) ∧
         Validates Registry.empty (closedCtx spec) (mkOneOf rest) (.str (String.ofList cs)))
      rw [validates_oneOf_iff_count Registry.empty (closedCtx spec) ha hn (fun s hs => ht s hs cs),
          validates_oneOf_iff_count Registry.empty (closedCtx spec) ha hrestN (fun s hs => hrestT s hs cs),
          validates_anyOf_iff Registry.empty (closedCtx spec) ha hrestN (fun s hs => hrestT s hs cs),
          List.countP_cons]
      have hzero : rest.countP (validatesBool Registry.empty (closedCtx spec) (.str (String.ofList cs))) = 0 ↔
          ¬∃ s ∈ rest, Validates Registry.empty (closedCtx spec) s (.str (String.ofList cs)) := by
        rw [List.countP_eq_zero]
        simp [validatesBool_eq_true]
      by_cases hvx : Validates Registry.empty (closedCtx spec) x (.str (String.ofList cs))
      · simp [hvx, ← hzero]
      · simp [hvx]
    rw [heq]
    exact Cslib.Language.IsRegular.add
      (Cslib.Language.IsRegular.inf (hreg x List.mem_cons_self)
        (Cslib.Language.IsRegular.compl (isRegular_stringLanguage_anyOf ha hrestN hrestT hrestR)))
      (Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.compl (hreg x List.mem_cons_self))
        (ih hrestN hrestT hrestR))

/-- Closure of regular JSON Schema string languages under `if`/`then`/`else`! -/
theorem isRegular_stringLanguage_ifThenElse {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {c t e : Schema}
    (hnc : c.noRootId = true) (hnt : t.noRootId = true) (hne : e.noRootId = true)
    (htc : ∀ cs : List Char, Terminates Registry.empty (closedCtx spec) c (.str (String.ofList cs)))
    (htt : ∀ cs : List Char, Terminates Registry.empty (closedCtx spec) t (.str (String.ofList cs)))
    (hte : ∀ cs : List Char, Terminates Registry.empty (closedCtx spec) e (.str (String.ofList cs)))
    (hrc : (stringLanguage spec c).IsRegular)
    (hrt : (stringLanguage spec t).IsRegular)
    (hre : (stringLanguage spec e).IsRegular) :
    (stringLanguage spec (mkIfThenElse c t e)).IsRegular := by
  have heq : stringLanguage spec (mkIfThenElse c t e) =
      (stringLanguage spec c ⊓ stringLanguage spec t) +
      ((stringLanguage spec c)ᶜ ⊓ stringLanguage spec e) := by
    ext cs
    simp only [mem_stringLanguage, Language.mem_add, Language.mem_inf]
    change Validates Registry.empty (closedCtx spec) (mkIfThenElse c t e) (.str (String.ofList cs)) ↔
      (Validates Registry.empty (closedCtx spec) c (.str (String.ofList cs)) ∧
       Validates Registry.empty (closedCtx spec) t (.str (String.ofList cs))) ∨
      (¬Validates Registry.empty (closedCtx spec) c (.str (String.ofList cs)) ∧
       Validates Registry.empty (closedCtx spec) e (.str (String.ofList cs)))
    rw [validates_ifThenElse_iff Registry.empty (closedCtx spec) ha hnc (htc cs)
          (fun ts hts => by cases hts; exact ⟨hnt, htt cs⟩)
          (fun es hes => by cases hes; exact ⟨hne, hte cs⟩)]
    tauto
  rw [heq]
  exact Cslib.Language.IsRegular.add
    (Cslib.Language.IsRegular.inf hrc hrt)
    (Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.compl hrc) hre)

/-! ### 5. Pure-Regular `Jsonschema.Regex.Pattern` → `RegularExpression Char` → Cslib `εNA.FinAcc` & `Regex.matchStep` Bridge -/

/-- Exact declarative matching semantics for the pure-regular fragment of `Jsonschema.Regex.Pattern`
(literals, bounded character classes/ranges/`\d`/`\w`, concatenation, alternation, Kleene star,
bounded repetition, and grouping without backreferences or lookaround).
Proven sound and complete directly against the executable `Jsonschema.Regex.matchStep` engine
below (`matchStep_sound_pureRegex`, `matchStep_complete_pureRegex`)! -/
inductive PureRegexMatches : Jsonschema.Regex.Pattern → List Char → Prop where
  | empty : PureRegexMatches .empty []
  | char (c : Char) : PureRegexMatches (.char c) [c]
  | charClass {atoms : List Jsonschema.Regex.CharAtom} {c : Char}
      (h : atoms.any (Jsonschema.Regex.matchAtom · c) = true) :
      PureRegexMatches (.charClass false atoms) [c]
  | seq_nil : PureRegexMatches (.seq []) []
  | seq_cons {p : Jsonschema.Regex.Pattern} {ps : List Jsonschema.Regex.Pattern}
      {u v : List Char}
      (hp : PureRegexMatches p u) (hps : PureRegexMatches (.seq ps) v) :
      PureRegexMatches (.seq (p :: ps)) (u ++ v)
  | alt_left {l r : Jsonschema.Regex.Pattern} {w : List Char}
      (hl : PureRegexMatches l w) : PureRegexMatches (.alt l r) w
  | alt_right {l r : Jsonschema.Regex.Pattern} {w : List Char}
      (hr : PureRegexMatches r w) : PureRegexMatches (.alt l r) w
  | group {idx : Option Nat} {body : Jsonschema.Regex.Pattern} {w : List Char}
      (hb : PureRegexMatches body w) : PureRegexMatches (.group idx body) w
  | repeat_star_nil {body : Jsonschema.Regex.Pattern} {g : Bool} :
      PureRegexMatches (.repeat body 0 none g) []
  | repeat_star_cons {body : Jsonschema.Regex.Pattern} {g : Bool} {u v : List Char}
      (hu : PureRegexMatches body u) (hv : PureRegexMatches (.repeat body 0 none g) v) :
      PureRegexMatches (.repeat body 0 none g) (u ++ v)
  | repeat_succ_unbounded {body : Jsonschema.Regex.Pattern} {n : Nat} {g : Bool} {u v : List Char}
      (hu : PureRegexMatches body u) (hv : PureRegexMatches (.repeat body n none g) v) :
      PureRegexMatches (.repeat body (n + 1) none g) (u ++ v)
  | repeat_zero_zero {body : Jsonschema.Regex.Pattern} {g : Bool} :
      PureRegexMatches (.repeat body 0 (some 0) g) []
  | repeat_zero_succ_nil {body : Jsonschema.Regex.Pattern} {m : Nat} {g : Bool} :
      PureRegexMatches (.repeat body 0 (some (m + 1)) g) []
  | repeat_zero_succ_take {body : Jsonschema.Regex.Pattern} {m : Nat} {g : Bool} {u v : List Char}
      (hu : PureRegexMatches body u) (hv : PureRegexMatches (.repeat body 0 (some m) g) v) :
      PureRegexMatches (.repeat body 0 (some (m + 1)) g) (u ++ v)
  | repeat_succ_bounded {body : Jsonschema.Regex.Pattern} {n m : Nat} {g : Bool} {u v : List Char}
      (hu : PureRegexMatches body u) (hv : PureRegexMatches (.repeat body n (some m) g) v) :
      PureRegexMatches (.repeat body (n + 1) (some (m + 1)) g) (u ++ v)

/-- Build a `RegularExpression Char` repeating `r` between `min` and `max` times in linear `O(max)` size. -/
def repeatRegex (r : RegularExpression Char) : Nat → Option Nat → RegularExpression Char
  | 0, none => .star r
  | n + 1, none => r * repeatRegex r n none
  | 0, some 0 => 1
  | 0, some (m + 1) => 1 + r * repeatRegex r 0 (some m)
  | _ + 1, some 0 => 0
  | n + 1, some (m + 1) => r * repeatRegex r n (some m)

/-- Build a `RegularExpression Char` matching any valid Unicode scalar value in `[lo, lo + n)`. -/
def charRangeRegex (lo : Nat) : Nat → RegularExpression Char
  | 0 => 0
  | n + 1 =>
    let k := lo + n
    (if Nat.IsValidChar k then RegularExpression.char (Char.ofNat k) else 0) + charRangeRegex lo n

/-- Compile a positive character class consisting of literal characters, bounded ranges
(`hi - lo ≤ 256`), `\d`, and `\w` into `RegularExpression Char`. -/
def charAtomsToRegularExpression? : List Jsonschema.Regex.CharAtom → Option (RegularExpression Char)
  | [] => some 0
  | .single c :: rest => (charAtomsToRegularExpression? rest).map (fun r => .char c + r)
  | .range lo hi :: rest =>
    if lo.toNat ≤ hi.toNat then
      if hi.toNat - lo.toNat ≤ 256 then
        (charAtomsToRegularExpression? rest).map (fun r =>
          charRangeRegex lo.toNat (hi.toNat - lo.toNat + 1) + r)
      else none
    else
      charAtomsToRegularExpression? rest
  | .digit false :: rest =>
    (charAtomsToRegularExpression? rest).map (fun r => charRangeRegex '0'.toNat 10 + r)
  | .word false :: rest =>
    (charAtomsToRegularExpression? rest).map (fun r =>
      (charRangeRegex 'a'.toNat 26 + charRangeRegex 'A'.toNat 26 +
       charRangeRegex '0'.toNat 10 + .char '_') + r)
  | _ :: _ => none

mutual
/-- Compile the pure-regular fragment of `Jsonschema.Regex.Pattern` into Mathlib/Cslib
`RegularExpression Char` (which Cslib's Thompson construction `RegularExpression.toEpsilonNA`
directly compiles into a verified finite-state `εNA.FinAcc`)! -/
def patternToRegularExpression? : Jsonschema.Regex.Pattern → Option (RegularExpression Char)
  | .empty => some 1
  | .char c => some (.char c)
  | .charClass false atoms => charAtomsToRegularExpression? atoms
  | .seq ps => patternListToRegularExpression? ps
  | .alt l r => do
    let rl ← patternToRegularExpression? l
    let rr ← patternToRegularExpression? r
    some (rl + rr)
  | .repeat body min max _ => do
    let rb ← patternToRegularExpression? body
    some (repeatRegex rb min max)
  | .group _ body => patternToRegularExpression? body
  | _ => none

/-- Compile a list of pure-regular `Jsonschema.Regex.Pattern`s into a concatenated
`RegularExpression Char`. -/
def patternListToRegularExpression? : List Jsonschema.Regex.Pattern → Option (RegularExpression Char)
  | [] => some 1
  | p :: ps => do
    let rp ← patternToRegularExpression? p
    let rps ← patternListToRegularExpression? ps
    some (rp * rps)
end

private theorem char_toNat_ofNat_of_isValidChar {k : Nat} (hk : Nat.IsValidChar k) :
    (Char.ofNat k).toNat = k := by
  simp [Char.ofNat, Char.ofNatAux, hk, Char.toNat]

private theorem charRangeRegex_matches_iff (lo n : Nat) (w : List Char) :
    w ∈ (charRangeRegex lo n).matches' ↔ ∃ c : Char, w = [c] ∧ lo ≤ c.toNat ∧ c.toNat < lo + n := by
  induction n with
  | zero =>
    simp only [charRangeRegex, RegularExpression.matches'_zero]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h1, h2⟩; omega
  | succ n ih =>
    simp only [charRangeRegex, RegularExpression.matches'_add, Language.mem_add, ih]
    constructor
    · rintro (h | ⟨c, rfl, h1, h2⟩)
      · split at h
        · rename_i hk
          rw [RegularExpression.matches'_char] at h
          refine ⟨Char.ofNat (lo + n), h, ?_, ?_⟩
          · rw [char_toNat_ofNat_of_isValidChar hk]; omega
          · rw [char_toNat_ofNat_of_isValidChar hk]; omega
        · simp at h
      · exact ⟨c, rfl, h1, by omega⟩
    · rintro ⟨c, rfl, h1, h2⟩
      by_cases hlast : c.toNat = lo + n
      · left
        rw [← hlast, Char.ofNat_toNat]
        have hk : Nat.IsValidChar c.toNat := c.isValidChar_val
        simp only [hk, ↓reduceIte, RegularExpression.matches'_char]
        rfl
      · right
        exact ⟨c, rfl, h1, by omega⟩

private theorem charAtomsToRegularExpression?_matches_iff
    {atoms : List Jsonschema.Regex.CharAtom} {r : RegularExpression Char}
    (hc : charAtomsToRegularExpression? atoms = some r) (w : List Char) :
    w ∈ r.matches' ↔ PureRegexMatches (.charClass false atoms) w := by
  induction atoms generalizing r with
  | nil =>
    simp only [charAtomsToRegularExpression?, Option.some.injEq] at hc
    subst hc
    constructor
    · intro h; simp at h
    · intro h; cases h with | charClass ha => simp at ha
  | cons a rest ih =>
    cases a with
    | single c =>
      simp only [charAtomsToRegularExpression?, Option.map_eq_some_iff] at hc
      rcases hc with ⟨rRest, hRest, rfl⟩
      rw [RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_add, ih hRest]
      constructor
      · intro h
        rcases h with rfl | hm
        · exact .charClass (by simp [Jsonschema.Regex.matchAtom])
        · cases hm with
          | charClass ha => exact .charClass (by simp [ha])
      · intro h
        cases h with
        | charClass ha =>
          rename_i ch
          simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, beq_iff_eq] at ha
          rcases ha with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (.charClass hrest)
    | range lo hi =>
      simp only [charAtomsToRegularExpression?] at hc
      split at hc
      · rename_i hle
        split at hc
        · simp only [Option.map_eq_some_iff] at hc
          rcases hc with ⟨rRest, hRest, rfl⟩
          rw [RegularExpression.matches'_add, Language.mem_add, charRangeRegex_matches_iff, ih hRest]
          constructor
          · rintro (⟨c, rfl, h1, h2⟩ | hm)
            · refine .charClass ?_
              simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.and_eq_true,
                         decide_eq_true_eq]
              left
              constructor
              · exact UInt32.le_iff_toNat_le.mpr h1
              · exact UInt32.le_iff_toNat_le.mpr (by
                  change c.toNat ≤ hi.toNat; omega)
            · cases hm with
              | charClass ha => exact .charClass (by simp [ha])
          · intro h
            cases h with
            | charClass ha =>
              rename_i ch
              simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.and_eq_true,
                         decide_eq_true_eq] at ha
              rcases ha with ⟨h1, h2⟩ | hrest
              · left
                refine ⟨ch, rfl, UInt32.le_iff_toNat_le.mp h1, ?_⟩
                have h2' := UInt32.le_iff_toNat_le.mp h2
                change ch.toNat ≤ hi.toNat at h2'
                omega
              · exact Or.inr (.charClass hrest)
        · cases hc
      · rename_i hgt
        rw [ih hc]
        constructor
        · intro hm
          cases hm with | charClass ha => exact .charClass (by simp [ha])
        · intro hm
          cases hm with
          | charClass ha =>
            rename_i ch
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.and_eq_true,
                       decide_eq_true_eq] at ha
            rcases ha with ⟨h1, h2⟩ | hrest
            · have h1' : lo.toNat ≤ ch.toNat := UInt32.le_iff_toNat_le.mp h1
              have h2' : ch.toNat ≤ hi.toNat := UInt32.le_iff_toNat_le.mp h2
              omega
            · exact .charClass hrest
    | digit neg =>
      cases neg with
      | true => simp [charAtomsToRegularExpression?] at hc
      | false =>
        simp only [charAtomsToRegularExpression?, Option.map_eq_some_iff] at hc
        rcases hc with ⟨rRest, hRest, rfl⟩
        rw [RegularExpression.matches'_add, Language.mem_add, charRangeRegex_matches_iff, ih hRest]
        constructor
        · rintro (⟨c, rfl, h1, h2⟩ | hm)
          · refine .charClass ?_
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]
            left
            exact ⟨UInt32.le_iff_toNat_le.mpr h1,
                   UInt32.le_iff_toNat_le.mpr (by
                     have h9 : '9'.toNat = '0'.toNat + 9 := rfl
                     change c.toNat ≤ '9'.toNat; omega)⟩
          · cases hm with
            | charClass ha => exact .charClass (by simp [ha])
        · intro h
          cases h with
          | charClass ha =>
            rename_i ch
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at ha
            rcases ha with ⟨h1, h2⟩ | hrest
            · left
              have h1' : '0'.toNat ≤ ch.toNat := UInt32.le_iff_toNat_le.mp h1
              have h2' : ch.toNat ≤ '9'.toNat := UInt32.le_iff_toNat_le.mp h2
              have h9 : '9'.toNat = '0'.toNat + 9 := rfl
              exact ⟨ch, rfl, h1', by omega⟩
            · exact Or.inr (.charClass hrest)
    | word neg =>
      cases neg with
      | true => simp [charAtomsToRegularExpression?] at hc
      | false =>
        simp only [charAtomsToRegularExpression?, Option.map_eq_some_iff] at hc
        rcases hc with ⟨rRest, hRest, rfl⟩
        simp only [RegularExpression.matches'_add, Language.mem_add, charRangeRegex_matches_iff,
                   RegularExpression.matches'_char, ih hRest]
        have hz : 'z'.toNat = 'a'.toNat + 25 := rfl
        have hZ : 'Z'.toNat = 'A'.toNat + 25 := rfl
        have h9 : '9'.toNat = '0'.toNat + 9 := rfl
        constructor
        · intro h
          rcases h with (((⟨c, rfl, h1, h2⟩ | ⟨c, rfl, h1, h2⟩) | ⟨c, rfl, h1, h2⟩) | rfl) | hm
          · refine .charClass ?_
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiWord, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inl (Or.inl ⟨UInt32.le_iff_toNat_le.mpr h1,
              UInt32.le_iff_toNat_le.mpr (by change c.toNat ≤ 'z'.toNat; omega)⟩)))
          · refine .charClass ?_
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiWord, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨UInt32.le_iff_toNat_le.mpr h1,
              UInt32.le_iff_toNat_le.mpr (by change c.toNat ≤ 'Z'.toNat; omega)⟩)))
          · refine .charClass ?_
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiWord, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl (Or.inl (Or.inr ⟨UInt32.le_iff_toNat_le.mpr h1,
              UInt32.le_iff_toNat_le.mpr (by change c.toNat ≤ '9'.toNat; omega)⟩))
          · refine .charClass ?_
            simp [Jsonschema.Regex.matchAtom, Jsonschema.Regex.isAsciiWord]
          · cases hm with | charClass ha => exact .charClass (by simp [ha])
        · intro h
          cases h with
          | charClass ha =>
            rename_i ch
            simp only [List.any_cons, Bool.or_eq_true, Jsonschema.Regex.matchAtom, Bool.xor_false,
                       Jsonschema.Regex.isAsciiWord, Bool.and_eq_true, decide_eq_true_eq,
                       beq_iff_eq] at ha
            rcases ha with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | rfl) | hrest
            · have h1' : 'a'.toNat ≤ ch.toNat := UInt32.le_iff_toNat_le.mp h1
              have h2' : ch.toNat ≤ 'z'.toNat := UInt32.le_iff_toNat_le.mp h2
              exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ch, rfl, h1', by omega⟩)))
            · have h1' : 'A'.toNat ≤ ch.toNat := UInt32.le_iff_toNat_le.mp h1
              have h2' : ch.toNat ≤ 'Z'.toNat := UInt32.le_iff_toNat_le.mp h2
              exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ch, rfl, h1', by omega⟩)))
            · have h1' : '0'.toNat ≤ ch.toNat := UInt32.le_iff_toNat_le.mp h1
              have h2' : ch.toNat ≤ '9'.toNat := UInt32.le_iff_toNat_le.mp h2
              exact Or.inl (Or.inl (Or.inr ⟨ch, rfl, h1', by omega⟩))
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (.charClass hrest)
    | space _ | unicodeProp _ _ =>
      simp [charAtomsToRegularExpression?] at hc

private theorem repeatRegex_matches_iff {body : Jsonschema.Regex.Pattern} {rb : RegularExpression Char}
    (ihb : ∀ w, w ∈ rb.matches' ↔ PureRegexMatches body w) (g : Bool) :
    ∀ (min : Nat) (max : Option Nat) (w : List Char),
      w ∈ (repeatRegex rb min max).matches' ↔ PureRegexMatches (.repeat body min max g) w := by
  intro min
  induction min with
  | zero =>
    intro max
    cases max with
    | none =>
      intro w
      simp only [repeatRegex, RegularExpression.matches'_star]
      constructor
      · intro hw
        rw [Language.mem_kstar] at hw
        rcases hw with ⟨L, rfl, hL⟩
        induction L with
        | nil => exact .repeat_star_nil
        | cons u rest ihL =>
          exact .repeat_star_cons ((ihb u).mp (hL u List.mem_cons_self))
            (ihL fun x hx => hL x (List.mem_cons_of_mem _ hx))
      · intro hw
        have haux : ∀ pat w', PureRegexMatches pat w' →
            pat = .repeat body 0 none g → w' ∈ KStar.kstar rb.matches' := by
          intro pat w' h
          induction h with
          | repeat_star_nil =>
            intro _; exact Language.nil_mem_kstar _
          | repeat_star_cons hu _ _ ihv =>
            intro hpat
            injection hpat with hb _ _ hg; subst hb; subst hg
            have h1 : _ ∈ rb.matches' := (ihb _).mpr hu
            have h2 : _ ∈ KStar.kstar rb.matches' := ihv rfl
            rw [Language.mem_kstar] at h2 ⊢
            rcases h2 with ⟨L, rfl, hL⟩
            refine ⟨_ :: L, rfl, fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact h1
            · exact hL x hx'
          | empty | char _ | charClass _ | seq_nil | seq_cons _ _ | alt_left _ | alt_right _
          | group _ | repeat_succ_unbounded _ _ | repeat_zero_zero | repeat_zero_succ_nil
          | repeat_zero_succ_take _ _ | repeat_succ_bounded _ _ =>
            intro hpat; cases hpat
        exact haux _ w hw rfl
    | some m =>
      induction m with
      | zero =>
        intro w
        simp only [repeatRegex, RegularExpression.matches'_epsilon, Language.mem_one]
        constructor
        · rintro rfl; exact .repeat_zero_zero
        · intro h; cases h; rfl
      | succ m ihm =>
        intro w
        simp only [repeatRegex, RegularExpression.matches'_add, RegularExpression.matches'_epsilon,
                   RegularExpression.matches'_mul, Language.mem_add, Language.mem_one]
        constructor
        · rintro (rfl | h)
          · exact .repeat_zero_succ_nil
          · rw [Language.mem_mul] at h
            rcases h with ⟨u, hu, v, hv, rfl⟩
            exact .repeat_zero_succ_take ((ihb u).mp hu) ((ihm v).mp hv)
        · intro h
          cases h with
          | repeat_zero_succ_nil => exact Or.inl rfl
          | repeat_zero_succ_take hu hv =>
            exact Or.inr (Language.mem_mul.mpr ⟨_, (ihb _).mpr hu, _, (ihm _).mpr hv, rfl⟩)
  | succ n ihn =>
    intro max
    cases max with
    | none =>
      intro w
      simp only [repeatRegex, RegularExpression.matches'_mul, Language.mem_mul]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact .repeat_succ_unbounded ((ihb u).mp hu) ((ihn none v).mp hv)
      · intro h
        cases h with
        | repeat_succ_unbounded hu hv =>
          exact ⟨_, (ihb _).mpr hu, _, (ihn none _).mpr hv, rfl⟩
    | some m =>
      cases m with
      | zero =>
        intro w
        simp only [repeatRegex, RegularExpression.matches'_zero]
        constructor
        · intro h; cases h
        · intro h; cases h
      | succ m' =>
        intro w
        simp only [repeatRegex, RegularExpression.matches'_mul, Language.mem_mul]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          exact .repeat_succ_bounded ((ihb u).mp hu) ((ihn (some m') v).mp hv)
        · intro h
          cases h with
          | repeat_succ_bounded hu hv =>
            exact ⟨_, (ihb _).mpr hu, _, (ihn (some m') _).mpr hv, rfl⟩

/-- **Exact Semantic Soundness & Completeness of `patternToRegularExpression?`**:
Whenever `patternToRegularExpression? p = some r`, Mathlib's `r.matches'` coincides identically
with `PureRegexMatches p`! -/
theorem patternToRegularExpression?_matches_iff (p : Jsonschema.Regex.Pattern)
    {r : RegularExpression Char} (hc : patternToRegularExpression? p = some r) (w : List Char) :
    w ∈ r.matches' ↔ PureRegexMatches p w := by
  have hstrong : ∀ (n : Nat),
      (∀ (p : Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf p ≤ n → patternToRegularExpression? p = some r →
        ∀ w, w ∈ r.matches' ↔ PureRegexMatches p w) ∧
      (∀ (ps : List Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf ps ≤ n → patternListToRegularExpression? ps = some r →
        ∀ w, w ∈ r.matches' ↔ PureRegexMatches (.seq ps) w) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro p; cases p <;> simp
      · intro ps; cases ps <;> simp
    | succ k ih =>
      constructor
      · intro p r hle hc w
        cases p with
        | empty =>
          simp only [patternToRegularExpression?, Option.some.injEq] at hc; subst hc
          simp only [RegularExpression.matches'_epsilon, Language.mem_one]
          exact ⟨fun h => h ▸ .empty, fun h => by cases h; rfl⟩
        | char c =>
          simp only [patternToRegularExpression?, Option.some.injEq] at hc; subst hc
          simp only [RegularExpression.matches'_char]
          exact ⟨fun h => h ▸ .char c, fun h => by cases h; rfl⟩
        | charClass neg atoms =>
          cases neg with
          | true => simp [patternToRegularExpression?] at hc
          | false =>
            simp only [patternToRegularExpression?] at hc
            exact charAtomsToRegularExpression?_matches_iff hc w
        | seq ps =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.seq.sizeOf_spec] at hle
          exact ih.2 ps r (by omega) hc w
        | alt l rPat =>
          simp only [patternToRegularExpression?] at hc
          cases hrl : patternToRegularExpression? l with
          | none => simp [hrl] at hc
          | some rl =>
            cases hrr : patternToRegularExpression? rPat with
            | none => simp [hrl, hrr] at hc
            | some rr =>
              simp [hrl, hrr] at hc
              subst hc
              simp only [Jsonschema.Regex.Pattern.alt.sizeOf_spec] at hle
              rw [RegularExpression.matches'_add, Language.mem_add,
                  ih.1 l rl (by omega) hrl w, ih.1 rPat rr (by omega) hrr w]
              exact ⟨fun h => h.elim .alt_left .alt_right, fun h => by cases h with
                | alt_left hl => exact Or.inl hl
                | alt_right hr => exact Or.inr hr⟩
        | «repeat» body min max g =>
          simp only [patternToRegularExpression?] at hc
          cases hrb : patternToRegularExpression? body with
          | none => simp [hrb] at hc
          | some rb =>
            simp [hrb] at hc
            subst hc
            simp only [Jsonschema.Regex.Pattern.repeat.sizeOf_spec] at hle
            exact repeatRegex_matches_iff (ih.1 body rb (by omega) hrb) g min max w
        | group idx body =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.group.sizeOf_spec] at hle
          rw [ih.1 body r (by omega) hc w]
          exact ⟨.group, fun h => by cases h with | group hb => exact hb⟩
        | any | anchorStart | anchorEnd | wordBoundary _ | backref _ | lookahead _ _ | lookbehind _ _ =>
          simp [patternToRegularExpression?] at hc
      · intro ps r hle hc w
        cases ps with
        | nil =>
          simp only [patternListToRegularExpression?, Option.some.injEq] at hc; subst hc
          simp only [RegularExpression.matches'_epsilon, Language.mem_one]
          exact ⟨fun h => h ▸ .seq_nil, fun h => by cases h; rfl⟩
        | cons p rest =>
          simp only [patternListToRegularExpression?] at hc
          cases hrp : patternToRegularExpression? p with
          | none => simp [hrp] at hc
          | some rp =>
            cases hrps : patternListToRegularExpression? rest with
            | none => simp [hrp, hrps] at hc
            | some rps =>
              simp [hrp, hrps] at hc
              subst hc
              simp only [List.cons.sizeOf_spec] at hle
              rw [RegularExpression.matches'_mul, Language.mem_mul]
              constructor
              · rintro ⟨u, hu, v, hv, rfl⟩
                exact .seq_cons ((ih.1 p rp (by omega) hrp u).mp hu) ((ih.2 rest rps (by omega) hrps v).mp hv)
              · intro h
                cases h with
                | seq_cons hp hps =>
                  exact ⟨_, (ih.1 p rp (by omega) hrp _).mpr hp, _, (ih.2 rest rps (by omega) hrps _).mpr hps, rfl⟩
  exact (hstrong (sizeOf p)).1 p r (Nat.le_refl _) hc w

/-- The formal `Language Char` of strings matching a pure-regular `Jsonschema.Regex.Pattern`. -/
abbrev pureRegexLanguage (p : Jsonschema.Regex.Pattern) : Language Char :=
  { w | PureRegexMatches p w }

/-- **Cslib Thompson-Construction `εNA.FinAcc` Bridge**:
Compiling a pure-regular `Jsonschema.Regex.Pattern` via `patternToRegularExpression?` and
feeding it to Cslib's `RegularExpression.toEpsilonNA` produces a finite-state `εNA.FinAcc` whose
accepted language is literally `pureRegexLanguage p`! -/
theorem patternToEpsilonNA_language {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r) :
    Acceptor.language r.toEpsilonNA = pureRegexLanguage p := by
  rw [RegularExpression.language_toEpsilonNA]
  ext w
  exact patternToRegularExpression?_matches_iff p hc w

/-- **Regularity of Pure-Regular `Jsonschema.Regex.Pattern` (Anchored)**:
Every `Jsonschema.Regex.Pattern` accepted by `patternToRegularExpression?` defines a formally
`Cslib.Language.IsRegular` language (witnessed by Cslib's finite-state `r.toEpsilonNA`)! -/
theorem isRegular_pureRegexMatches {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r) :
    (pureRegexLanguage p).IsRegular := by
  rw [← patternToEpsilonNA_language hc]
  exact Cslib.Language.IsRegular.iff_epsilon_nfa.mpr ⟨r.State, inferInstance, r.toEpsilonNA, rfl⟩

/-- **Regularity of Pure-Regular `Jsonschema.Regex.Pattern` (ECMA-262 Unanchored Substring Match)**:
The language of strings *containing* a substring matching `p` (`⊤ * pureRegexLanguage p * ⊤`) is
also formally `Cslib.Language.IsRegular`! -/
theorem isRegular_pureRegexMatches_unanchored {p : Jsonschema.Regex.Pattern}
    {r : RegularExpression Char} (hc : patternToRegularExpression? p = some r) :
    ((⊤ : Language Char) * pureRegexLanguage p * (⊤ : Language Char)).IsRegular :=
  Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.mul Cslib.Language.IsRegular.top (isRegular_pureRegexMatches hc))
    Cslib.Language.IsRegular.top

/-! ### 6. Direct Soundness & Completeness Bridge to Executable `Jsonschema.Regex.matchStep` -/

/-- Substring slice `chars[i..j)` as a `List Char`. -/
abbrev charSlice (chars : Array Char) (i j : Nat) : List Char :=
  (chars.toList.drop i).take (j - i)

private theorem charSlice_self (chars : Array Char) (i : Nat) :
    charSlice chars i i = [] := by
  simp [charSlice]

private theorem charSlice_length {chars : Array Char} {i j : Nat} (hij : i ≤ j) (hj : j ≤ chars.size) :
    (charSlice chars i j).length = j - i := by
  simp only [charSlice, List.length_take, List.length_drop, Array.length_toList]
  omega

private theorem charSlice_append {chars : Array Char} {i k j : Nat} (hik : i ≤ k) (hkj : k ≤ j) :
    charSlice chars i k ++ charSlice chars k j = charSlice chars i j := by
  simp only [charSlice]
  have hdrop : chars.toList.drop k = (chars.toList.drop i).drop (k - i) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop, ← List.take_add]
  congr 1; omega

private theorem charSlice_succ {chars : Array Char} {i : Nat} {ch : Char}
    (h : chars[i]? = some ch) :
    charSlice chars i (i + 1) = [ch] := by
  have hi : i < chars.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (by omega)] at h
    cases h
  have hget : chars[i] = ch := by
    rw [Array.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  have hlist : chars.toList[i]'(by simpa using hi) = ch := by
    simpa [Array.getElem_toList] using hget
  simp only [charSlice, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons (by simpa using hi), hlist]
  rfl

private theorem charSlice_eq_nil_iff {chars : Array Char} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ chars.size) :
    charSlice chars i j = [] ↔ j = i := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [charSlice_length hij hj] at hlen
    simp at hlen; omega
  · rintro rfl; exact charSlice_self chars _

private theorem charSlice_eq_singleton_iff {chars : Array Char} {i j : Nat} {c : Char}
    (hij : i ≤ j) (hj : j ≤ chars.size) :
    charSlice chars i j = [c] ↔ j = i + 1 ∧ chars[i]? = some c := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [charSlice_length hij hj] at hlen
    simp only [List.length_singleton] at hlen
    have hji : j = i + 1 := by omega
    subst hji
    refine ⟨rfl, ?_⟩
    have hi : i < chars.size := by omega
    rw [Array.getElem?_eq_getElem hi]
    have hs := charSlice_succ (Array.getElem?_eq_getElem hi)
    rw [hs] at h
    exact congrArg some (List.cons.inj h).1
  · rintro ⟨rfl, hget⟩
    exact charSlice_succ hget

private theorem charSlice_eq_append_iff {chars : Array Char} {i j : Nat} {u v : List Char}
    (hij : i ≤ j) (hj : j ≤ chars.size) :
    charSlice chars i j = u ++ v ↔
      ∃ k, i ≤ k ∧ k ≤ j ∧ charSlice chars i k = u ∧ charSlice chars k j = v := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [charSlice_length hij hj, List.length_append] at hlen
    refine ⟨i + u.length, by omega, by omega, ?_, ?_⟩
    · have htake := congrArg (List.take u.length) h
      rw [List.take_left] at htake
      have hsub : i + u.length - i = u.length := Nat.add_sub_cancel_left i u.length
      rw [charSlice, hsub]
      calc (chars.toList.drop i).take u.length
          = (chars.toList.drop i).take (min u.length (j - i)) := by rw [Nat.min_eq_left (by omega)]
        _ = ((chars.toList.drop i).take (j - i)).take u.length := (List.take_take ..).symm
        _ = u := htake
    · have hdrop := congrArg (List.drop u.length) h
      rw [List.drop_left] at hdrop
      rw [← hdrop, charSlice, charSlice, List.drop_take, List.drop_drop]
      congr 1
      omega
  · rintro ⟨k, hik, hkj, rfl, rfl⟩
    exact (charSlice_append hik hkj).symm

/-- Exact `k`-fold concatenation of a character-list language `L`. -/
def repeatLang (L : List Char → Prop) : Nat → List Char → Prop
  | 0, w => w = []
  | k + 1, w => ∃ u v, L u ∧ repeatLang L k v ∧ u ++ v = w

private theorem repeatLang_append {L : List Char → Prop} {k1 k2 : Nat} {u v : List Char}
    (h1 : repeatLang L k1 u) (h2 : repeatLang L k2 v) :
    repeatLang L (k1 + k2) (u ++ v) := by
  induction k1 generalizing u with
  | zero =>
    simp only [repeatLang] at h1; subst h1
    simpa using h2
  | succ n ih =>
    rcases h1 with ⟨a, b, ha, hb, rfl⟩
    rw [Nat.succ_add]
    exact ⟨a, b ++ v, ha, ih hb, (List.append_assoc a b v).symm⟩

private theorem pureRegexMatches_repeat_iff {body : Jsonschema.Regex.Pattern}
    {min : Nat} {max : Option Nat} {g : Bool} {w : List Char} :
    PureRegexMatches (.repeat body min max g) w ↔
      ∃ k, min ≤ k ∧ (∀ m, max = some m → k ≤ m) ∧ repeatLang (PureRegexMatches body) k w := by
  induction min generalizing max w with
  | zero =>
    cases max with
    | none =>
      constructor
      · intro h
        have haux : ∀ pat w', PureRegexMatches pat w' → pat = .repeat body 0 none g →
            ∃ k, repeatLang (PureRegexMatches body) k w' := by
          intro pat w' hpm
          induction hpm with
          | repeat_star_nil => intro _; exact ⟨0, rfl⟩
          | repeat_star_cons hu _ _ ihv =>
            intro hp
            injection hp with hb _ _ hg; subst hb; subst hg
            rcases ihv rfl with ⟨k, hk⟩
            exact ⟨k + 1, _, _, hu, hk, rfl⟩
          | empty | char _ | charClass _ | seq_nil | seq_cons _ _ | alt_left _ | alt_right _
          | group _ | repeat_succ_unbounded _ _ | repeat_zero_zero | repeat_zero_succ_nil
          | repeat_zero_succ_take _ _ | repeat_succ_bounded _ _ =>
            intro hp; cases hp
        rcases haux _ w h rfl with ⟨k, hk⟩
        exact ⟨k, Nat.zero_le _, (fun _ hm => by cases hm), hk⟩
      · rintro ⟨k, h0, h1, hk⟩
        clear h0 h1
        induction k generalizing w with
        | zero =>
          simp only [repeatLang] at hk; subst hk; exact .repeat_star_nil
        | succ k ihk =>
          rcases hk with ⟨u, v, hu, hv, rfl⟩
          exact .repeat_star_cons hu (ihk hv)
    | some m =>
      induction m generalizing w with
      | zero =>
        constructor
        · intro h; cases h; exact ⟨0, Nat.le_refl _, (fun _ hm => by cases hm; exact Nat.le_refl _), rfl⟩
        · rintro ⟨k, _, hm, hk⟩
          have hk0 : k = 0 := Nat.le_zero.mp (hm 0 rfl)
          subst hk0; simp only [repeatLang] at hk; subst hk; exact .repeat_zero_zero
      | succ m ihm =>
        constructor
        · intro h
          cases h with
          | repeat_zero_succ_nil =>
            exact ⟨0, Nat.zero_le _, (fun _ hm => by cases hm; exact Nat.zero_le _), rfl⟩
          | repeat_zero_succ_take hu hv =>
            rcases (ihm.mp hv) with ⟨k, _, hkm, hk⟩
            exact ⟨k + 1, Nat.zero_le _, (fun m' hm => by cases hm; exact Nat.succ_le_succ (hkm m rfl)),
                   _, _, hu, hk, rfl⟩
        · rintro ⟨k, _, hkm, hk⟩
          cases k with
          | zero =>
            simp only [repeatLang] at hk; subst hk; exact .repeat_zero_succ_nil
          | succ k =>
            rcases hk with ⟨u, v, hu, hv, rfl⟩
            exact .repeat_zero_succ_take hu (ihm.mpr ⟨k, Nat.zero_le _, (fun m' hm => by
              cases hm; exact Nat.le_of_succ_le_succ (hkm (m + 1) rfl)), hv⟩)
  | succ n ihn =>
    cases max with
    | none =>
      constructor
      · intro h
        cases h with
        | repeat_succ_unbounded hu hv =>
          rcases (ihn.mp hv) with ⟨k, hnk, _, hk⟩
          exact ⟨k + 1, Nat.succ_le_succ hnk, (fun _ hm => by cases hm), _, _, hu, hk, rfl⟩
      · rintro ⟨k, hnk, _, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          rcases hk with ⟨u, v, hu, hv, rfl⟩
          exact .repeat_succ_unbounded hu (ihn.mpr ⟨k, Nat.le_of_succ_le_succ hnk, (fun _ hm => by cases hm), hv⟩)
    | some m =>
      cases m with
      | zero =>
        constructor
        · intro h; cases h
        · rintro ⟨k, hnk, hkm, _⟩
          have := hkm 0 rfl; omega
      | succ m =>
        constructor
        · intro h
          cases h with
          | repeat_succ_bounded hu hv =>
            rcases (ihn.mp hv) with ⟨k, hnk, hkm, hk⟩
            exact ⟨k + 1, Nat.succ_le_succ hnk, (fun _ hm => by
              cases hm; exact Nat.succ_le_succ (hkm m rfl)), _, _, hu, hk, rfl⟩
        · rintro ⟨k, hnk, hkm, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            rcases hk with ⟨u, v, hu, hv, rfl⟩
            exact .repeat_succ_bounded hu (ihn.mpr ⟨k, Nat.le_of_succ_le_succ hnk, (fun _ hm => by
              cases hm; exact Nat.le_of_succ_le_succ (hkm (m + 1) rfl)), hv⟩)

private theorem mem_of_mem_dedupMatchStates_go
    (seen : Std.HashSet Jsonschema.Regex.MatchState) (count : Nat)
    (acc xs : List Jsonschema.Regex.MatchState) (s : Jsonschema.Regex.MatchState)
    (h : s ∈ Jsonschema.Regex.dedupMatchStates.go seen count acc xs) :
    s ∈ acc ∨ s ∈ xs := by
  induction xs generalizing seen count acc with
  | nil =>
    simp only [Jsonschema.Regex.dedupMatchStates.go, List.mem_reverse] at h
    exact Or.inl h
  | cons x rest ih =>
    simp only [Jsonschema.Regex.dedupMatchStates.go] at h
    split at h
    · exact Or.inl (List.mem_reverse.mp h)
    · split at h
      · rcases ih _ _ _ h with ha | hr
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem x hr)
      · rcases ih _ _ _ h with ha | hr
        · simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl ha'
        · exact Or.inr (List.mem_cons_of_mem x hr)

private theorem mem_of_mem_dedupMatchStates {xs : List Jsonschema.Regex.MatchState}
    {s : Jsonschema.Regex.MatchState} (h : s ∈ Jsonschema.Regex.dedupMatchStates xs) :
    s ∈ xs := by
  cases xs with
  | nil => exact h
  | cons a t =>
    cases t with
    | nil => exact h
    | cons b t2 =>
      cases t2 with
      | nil =>
        simp only [Jsonschema.Regex.dedupMatchStates] at h
        split at h
        · simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self
        · exact h
      | cons c t3 =>
        simp only [Jsonschema.Regex.dedupMatchStates] at h
        rcases mem_of_mem_dedupMatchStates_go _ _ [] _ _ h with hnil | hmem
        · cases hnil
        · exact hmem

private theorem dedupMatchStates_go_complete
    (caps : Array (Option (Nat × Nat)))
    (seen : Std.HashSet Jsonschema.Regex.MatchState) (count : Nat)
    (acc xs : List Jsonschema.Regex.MatchState)
    (hlen : acc.length = count)
    (hseen : ∀ y, y ∈ seen ↔ y ∈ acc)
    (hnodup : acc.Nodup)
    (haccB : ∀ y ∈ acc, y.captures = caps ∧ y.pos < Jsonschema.Regex.maxBacktrackStates)
    (hxsB : ∀ y ∈ xs, y.captures = caps ∧ y.pos < Jsonschema.Regex.maxBacktrackStates)
    (s : Jsonschema.Regex.MatchState) (hs : s ∈ acc ∨ s ∈ xs) :
    s ∈ Jsonschema.Regex.dedupMatchStates.go seen count acc xs := by
  induction xs generalizing seen count acc with
  | nil =>
    simp only [Jsonschema.Regex.dedupMatchStates.go, List.mem_reverse]
    rcases hs with h | h
    · exact h
    · cases h
  | cons x rest ih =>
    have hxB := hxsB x List.mem_cons_self
    have hrestB : ∀ y ∈ rest, y.captures = caps ∧ y.pos < Jsonschema.Regex.maxBacktrackStates :=
      fun y hy => hxsB y (List.mem_cons_of_mem x hy)
    simp only [Jsonschema.Regex.dedupMatchStates.go]
    by_cases hge : count ≥ Jsonschema.Regex.maxBacktrackStates
    · -- All elements of `acc` have distinct `pos < maxBacktrackStates`, so `count = maxBacktrackStates`
      -- means every possible `pos < maxBacktrackStates` is already in `acc`, hence `s ∈ acc`!
      simp only [hge, ↓reduceIte, List.mem_reverse]
      rcases hs with hacc | hmem
      · exact hacc
      · have hsB := hxsB s hmem
        by_contra hsNotAcc
        have hposNodup : (s.pos :: acc.map Jsonschema.Regex.MatchState.pos).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmemPos
            rw [List.mem_map] at hmemPos
            rcases hmemPos with ⟨y, hyAcc, hyPos⟩
            have hyB := haccB y hyAcc
            have heq : y = s := by
              cases y; cases s; simp only at hyPos hyB hsB
              congr 1; exact hyB.1.trans hsB.1.symm
            exact hsNotAcc (heq ▸ hyAcc)
          · refine List.Nodup.map_on ?_ hnodup
            intro y1 hy1 y2 hy2 hposEq
            have hb1 := haccB y1 hy1; have hb2 := haccB y2 hy2
            cases y1; cases y2; simp only at hposEq hb1 hb2
            congr 1; exact hb1.1.trans hb2.1.symm
        have hsub : (s.pos :: acc.map Jsonschema.Regex.MatchState.pos).toFinset ⊆
            Finset.range Jsonschema.Regex.maxBacktrackStates := by
          intro p hp
          rw [List.mem_toFinset, List.mem_cons, List.mem_map] at hp
          rw [Finset.mem_range]
          rcases hp with rfl | ⟨y, hyAcc, rfl⟩
          · exact hsB.2
          · exact (haccB y hyAcc).2
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hposNodup, Finset.card_range,
            List.length_cons, List.length_map, hlen] at hcard
        omega
    · simp only [hge, ↓reduceIte]
      have hcti : seen.containsThenInsert x = (seen.contains x, seen.insert x) :=
        Prod.ext (Std.HashSet.containsThenInsert_fst ..) (Std.HashSet.containsThenInsert_snd ..)
      rw [hcti]
      by_cases hpres : seen.contains x = true
      · simp only [hpres, ↓reduceIte]
        have hxAcc : x ∈ acc := (hseen x).mp (Std.HashSet.contains_iff_mem.mp hpres)
        apply ih (seen.insert x) count acc hlen
        · intro y
          rw [Std.HashSet.mem_insert, hseen y, beq_iff_eq]
          exact ⟨fun h => h.elim (fun heq => heq ▸ hxAcc) id, Or.inr⟩
        · exact hnodup
        · exact haccB
        · exact hrestB
        · rcases hs with ha | hm
          · exact Or.inl ha
          · simp only [List.mem_cons] at hm
            rcases hm with rfl | hr
            · exact Or.inl hxAcc
            · exact Or.inr hr
      · simp only [hpres, Bool.false_eq_true, ↓reduceIte]
        have hxNotAcc : x ∉ acc := fun h => hpres (Std.HashSet.contains_iff_mem.mpr ((hseen x).mpr h))
        apply ih (seen.insert x) (count + 1) (x :: acc) (by simp [hlen])
        · intro y
          rw [Std.HashSet.mem_insert, hseen y, beq_iff_eq, List.mem_cons]
          exact ⟨fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr,
                 fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr⟩
        · exact List.nodup_cons.mpr ⟨hxNotAcc, hnodup⟩
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hxB
          · exact haccB y hy'
        · exact hrestB
        · rcases hs with ha | hm
          · exact Or.inl (List.mem_cons_of_mem x ha)
          · simp only [List.mem_cons] at hm
            rcases hm with rfl | hr
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hr

private theorem mem_dedupMatchStates_iff {xs : List Jsonschema.Regex.MatchState}
    {caps : Array (Option (Nat × Nat))}
    (hbound : ∀ y ∈ xs, y.captures = caps ∧ y.pos < Jsonschema.Regex.maxBacktrackStates)
    (s : Jsonschema.Regex.MatchState) :
    s ∈ Jsonschema.Regex.dedupMatchStates xs ↔ s ∈ xs := by
  refine ⟨mem_of_mem_dedupMatchStates, fun hs => ?_⟩
  cases xs with
  | nil => exact hs
  | cons a t =>
    cases t with
    | nil => exact hs
    | cons b t2 =>
      cases t2 with
      | nil =>
        simp only [Jsonschema.Regex.dedupMatchStates]
        split
        · rename_i hab
          have heq : a = b := eq_of_beq hab
          subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl | rfl <;> rfl
        · exact hs
      | cons c t3 =>
        simp only [Jsonschema.Regex.dedupMatchStates]
        exact dedupMatchStates_go_complete caps _ 0 [] (a :: b :: c :: t3) rfl
          (fun y => by simp) List.nodup_nil (fun _ h => by cases h) hbound s (Or.inr hs)

private theorem iteElim {c : Prop} [Decidable c] {α : Type} {a b : α} {P : α → Prop}
    (ht : c → P a) (hf : ¬ c → P b) : P (if c then a else b) := by
  split
  · exact ht ‹_›
  · exact hf ‹_›

private theorem iteElim_mp {c : Prop} [Decidable c] {α : Type} {a b : α} {P : α → Prop} {Q : Prop}
    (h : P (if c then a else b)) (ht : c → P a → Q) (hf : ¬ c → P b → Q) : Q := by
  split at h
  · exact ht ‹_› h
  · exact hf ‹_› h

/-- **Soundness of Executable `Jsonschema.Regex.matchStep` on Pure-Regular Patterns**:
For ANY pure-regular `p` accepted by `patternToRegularExpression?`, ANY input array `chars`,
ANY `fuel`, and ANY valid starting state `st` (`st.pos ≤ chars.size`), every resulting state
`st' ∈ Jsonschema.Regex.matchStep chars fuel p st` satisfies `st.pos ≤ st'.pos ≤ chars.size`,
preserves empty captures (`st.captures = #[] → st'.captures = #[]`), and matches
`PureRegexMatches p (charSlice chars st.pos st'.pos)`! -/
theorem matchStep_sound_pureRegex {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r)
    (chars : Array Char) (fuel : Nat) (st st' : Jsonschema.Regex.MatchState)
    (hpos : st.pos ≤ chars.size)
    (hmem : st' ∈ Jsonschema.Regex.matchStep chars fuel p st) :
    st.pos ≤ st'.pos ∧ st'.pos ≤ chars.size ∧
    (st.captures = #[] → st'.captures = #[]) ∧
    PureRegexMatches p (charSlice chars st.pos st'.pos) := by
  have hstrong : ∀ (N : Nat) (f : Nat), f ≤ N →
      ∀ (p : Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        patternToRegularExpression? p = some r →
        ∀ (st st' : Jsonschema.Regex.MatchState),
          st.pos ≤ chars.size →
          st' ∈ Jsonschema.Regex.matchStep chars f p st →
          st.pos ≤ st'.pos ∧ st'.pos ≤ chars.size ∧
          (st.captures = #[] → st'.captures = #[]) ∧
          PureRegexMatches p (charSlice chars st.pos st'.pos) := by
    intro N
    induction N with
    | zero =>
      intro f hf _ _ _ _ _ _ hm
      have hf0 : f = 0 := Nat.le_zero.mp hf
      subst hf0; simp [Jsonschema.Regex.matchStep] at hm
    | succ N ih =>
      intro f hf p r hc st st' hpos hm
      cases f with
      | zero => simp [Jsonschema.Regex.matchStep] at hm
      | succ f' =>
        have hlt : f' ≤ N := Nat.le_of_succ_le_succ hf
        cases p with
        | empty =>
          simp only [Jsonschema.Regex.matchStep, List.mem_singleton] at hm
          subst hm
          exact ⟨Nat.le_refl _, hpos, id, by rw [charSlice_self]; exact .empty⟩
        | char c =>
          simp only [Jsonschema.Regex.matchStep] at hm
          cases hget : chars[st.pos]? with
          | none => simp [hget] at hm
          | some ch =>
            simp only [hget] at hm
            split at hm
            · rename_i hch
              have hcheq : ch = c := eq_of_beq hch
              subst hcheq
              simp only [List.mem_singleton] at hm
              subst hm
              have hltPos : st.pos < chars.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hget
                cases hget
              exact ⟨by simp, by simp; omega, fun h => h,
                     by simpa [charSlice_succ hget] using PureRegexMatches.char ch⟩
            · simp at hm
        | charClass neg atoms =>
          cases neg with
          | true => simp [patternToRegularExpression?] at hc
          | false =>
            simp only [Jsonschema.Regex.matchStep] at hm
            cases hget : chars[st.pos]? with
            | none => simp [hget] at hm
            | some ch =>
              simp only [hget] at hm
              split at hm
              · rename_i hmcc
                simp only [List.mem_singleton] at hm
                subst hm
                have hltPos : st.pos < chars.size := by
                  by_contra hge
                  rw [Array.getElem?_eq_none (by omega)] at hget
                  cases hget
                have hany : atoms.any (Jsonschema.Regex.matchAtom · ch) = true := by
                  simpa [Jsonschema.Regex.matchCharClass] using hmcc
                exact ⟨by simp, by simp; omega, fun h => h,
                       by simpa [charSlice_succ hget] using PureRegexMatches.charClass hany⟩
              · simp at hm
        | group idx body =>
          simp only [patternToRegularExpression?] at hc
          cases idx with
          | none =>
            simp only [Jsonschema.Regex.matchStep] at hm
            rcases ih f' hlt body r hc st st' hpos hm with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, .group h4⟩
          | some i =>
            simp only [Jsonschema.Regex.matchStep] at hm
            have hmap := mem_of_mem_dedupMatchStates hm
            rw [List.mem_map] at hmap
            rcases hmap with ⟨s0, hs0, rfl⟩
            rcases ih f' hlt body r hc st s0 hpos hs0 with ⟨h1, h2, h3, h4⟩
            refine ⟨h1, h2, fun hcaps => ?_, .group h4⟩
            have hs0c := h3 hcaps
            simp [hs0c]
        | alt l rPat =>
          simp only [patternToRegularExpression?] at hc
          cases hrl : patternToRegularExpression? l with
          | none => simp [hrl] at hc
          | some rl =>
            cases hrr : patternToRegularExpression? rPat with
            | none => simp [hrl, hrr] at hc
            | some rr =>
              simp only [Jsonschema.Regex.matchStep] at hm
              have hmem' := mem_of_mem_dedupMatchStates hm
              rw [List.mem_append] at hmem'
              rcases hmem' with hl | hr
              · rcases ih f' hlt l rl hrl st st' hpos hl with ⟨h1, h2, h3, h4⟩
                exact ⟨h1, h2, h3, .alt_left h4⟩
              · rcases ih f' hlt rPat rr hrr st st' hpos hr with ⟨h1, h2, h3, h4⟩
                exact ⟨h1, h2, h3, .alt_right h4⟩
        | seq ps =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.matchStep] at hm
          have hseq : ∀ (k : Nat), k ≤ f' →
              ∀ (qs : List Jsonschema.Regex.Pattern) (rq : RegularExpression Char),
                patternListToRegularExpression? qs = some rq →
                ∀ (sts : List Jsonschema.Regex.MatchState) (sOut : Jsonschema.Regex.MatchState),
                  sOut ∈ Jsonschema.Regex.matchStep.matchSeqList chars k qs sts →
                  ∃ sIn ∈ sts, sIn.pos ≤ chars.size →
                    sIn.pos ≤ sOut.pos ∧ sOut.pos ≤ chars.size ∧
                    (sIn.captures = #[] → sOut.captures = #[]) ∧
                    PureRegexMatches (.seq qs) (charSlice chars sIn.pos sOut.pos) := by
            intro k
            induction k with
            | zero =>
              intro _ _ _ _ _ _ hms; simp [Jsonschema.Regex.matchStep.matchSeqList] at hms
            | succ k' ihk =>
              intro hkle qs rq hq sts sOut hms
              cases qs with
              | nil =>
                simp only [Jsonschema.Regex.matchStep.matchSeqList] at hms
                exact ⟨sOut, hms, fun hle => ⟨Nat.le_refl _, hle, id, by rw [charSlice_self]; exact .seq_nil⟩⟩
              | cons q rest =>
                simp only [patternListToRegularExpression?] at hq
                cases hrq1 : patternToRegularExpression? q with
                | none => simp [hrq1] at hq
                | some rq1 =>
                  cases hrq2 : patternListToRegularExpression? rest with
                  | none => simp [hrq1, hrq2] at hq
                  | some rq2 =>
                    simp only [Jsonschema.Regex.matchStep.matchSeqList] at hms
                    split at hms
                    · cases hms
                    · rcases ihk (by omega) rest rq2 hrq2 _ sOut hms with ⟨sMid, hsMid, hsMidOk⟩
                      have hsMid' := mem_of_mem_dedupMatchStates hsMid
                      rw [List.mem_flatMap] at hsMid'
                      rcases hsMid' with ⟨sIn, hsIn, hsStep⟩
                      refine ⟨sIn, hsIn, fun hsInPos => ?_⟩
                      rcases ih k' (by omega) q rq1 hrq1 sIn sMid hsInPos hsStep with ⟨h1, h2, h3, h4⟩
                      rcases hsMidOk h2 with ⟨h5, h6, h7, h8⟩
                      refine ⟨le_trans h1 h5, h6, fun hc0 => h7 (h3 hc0), ?_⟩
                      rw [← charSlice_append h1 h5]
                      exact .seq_cons h4 h8
          rcases hseq f' (Nat.le_refl _) ps r hc [st] st' hm with ⟨sIn, hsIn, hok⟩
          simp only [List.mem_singleton] at hsIn
          subst hsIn
          exact hok hpos
        | «repeat» body min max g =>
          simp only [patternToRegularExpression?] at hc
          cases hrb : patternToRegularExpression? body with
          | none => simp [hrb] at hc
          | some rb =>
            simp only [Jsonschema.Regex.matchStep] at hm
            have hrep : ∀ (k : Nat), k ≤ f' →
                ∀ (count : Nat) (frontier results : List Jsonschema.Regex.MatchState),
                  (∀ m, max = some m → count ≤ m) →
                  (∀ s ∈ frontier, st.pos ≤ s.pos ∧ s.pos ≤ chars.size ∧
                    (st.captures = #[] → s.captures = #[]) ∧
                    repeatLang (PureRegexMatches body) count (charSlice chars st.pos s.pos)) →
                  (∀ s ∈ results, st.pos ≤ s.pos ∧ s.pos ≤ chars.size ∧
                    (st.captures = #[] → s.captures = #[]) ∧
                    PureRegexMatches (.repeat body min max g) (charSlice chars st.pos s.pos)) →
                  ∀ (sOut : Jsonschema.Regex.MatchState),
                    sOut ∈ Jsonschema.Regex.matchStep.matchRepeatFrontier chars k body min max g count frontier results →
                    st.pos ≤ sOut.pos ∧ sOut.pos ≤ chars.size ∧
                    (st.captures = #[] → sOut.captures = #[]) ∧
                    PureRegexMatches (.repeat body min max g) (charSlice chars st.pos sOut.pos) := by
              intro k
              induction k with
              | zero =>
                intro _ _ _ _ _ _ hres sOut hmr
                simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier] at hmr
                exact hres sOut (mem_of_mem_dedupMatchStates hmr)
              | succ k' ihk =>
                intro hkle count frontier results hmaxC hfront hres sOut hmr
                simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier] at hmr
                split at hmr
                · exact hres sOut (mem_of_mem_dedupMatchStates hmr)
                · have hres' : ∀ s ∈ (if count ≥ min then
                      if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
                      else Jsonschema.Regex.dedupMatchStates (results ++ frontier)
                    else results),
                      st.pos ≤ s.pos ∧ s.pos ≤ chars.size ∧
                      (st.captures = #[] → s.captures = #[]) ∧
                      PureRegexMatches (.repeat body min max g) (charSlice chars st.pos s.pos) := by
                    intro s hs
                    split at hs
                    · rename_i hge
                      have hmemU : s ∈ frontier ∨ s ∈ results := by
                        split at hs
                        · exact List.mem_append.mp (mem_of_mem_dedupMatchStates hs)
                        · exact (List.mem_append.mp (mem_of_mem_dedupMatchStates hs)).symm
                      rcases hmemU with hfMem | hrMem
                      · rcases hfront s hfMem with ⟨h1, h2, h3, h4⟩
                        exact ⟨h1, h2, h3, pureRegexMatches_repeat_iff.mpr ⟨count, hge, hmaxC, h4⟩⟩
                      · exact hres s hrMem
                    · exact hres s hs
                  refine iteElim_mp (P := fun L => sOut ∈ L) hmr (fun _ h => hres' sOut h) (fun hcanF hmr => ?_)
                  have hmaxNext : ∀ m, max = some m → count + 1 ≤ m := by
                    intro m hmEq
                    simp only [hmEq, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hcanF
                    omega
                  have hnextStep : ∀ s ∈ Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                        let stepped := Jsonschema.Regex.matchStep chars k' body s0
                        if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped),
                      ∃ s0 ∈ frontier, s ∈ Jsonschema.Regex.matchStep chars k' body s0 := by
                    intro s hs
                    have hfm := mem_of_mem_dedupMatchStates hs
                    rw [List.mem_flatMap] at hfm
                    rcases hfm with ⟨s0, hs0, hsStep⟩
                    refine ⟨s0, hs0, ?_⟩
                    split at hsStep
                    · exact (List.mem_filter.mp hsStep).1
                    · exact hsStep
                  have hnextFront : ∀ s ∈ Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                        let stepped := Jsonschema.Regex.matchStep chars k' body s0
                        if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped),
                      st.pos ≤ s.pos ∧ s.pos ≤ chars.size ∧
                      (st.captures = #[] → s.captures = #[]) ∧
                      repeatLang (PureRegexMatches body) (count + 1) (charSlice chars st.pos s.pos) := by
                    intro s hs
                    rcases hnextStep s hs with ⟨s0, hs0, hsStep⟩
                    rcases hfront s0 hs0 with ⟨h1, h2, h3, h4⟩
                    rcases ih k' (by omega) body rb hrb s0 s h2 hsStep with ⟨h5, h6, h7, h8⟩
                    refine ⟨le_trans h1 h5, h6, fun hc0 => h7 (h3 hc0), ?_⟩
                    rw [← charSlice_append h1 h5]
                    exact repeatLang_append h4 ⟨_, [], h8, rfl, List.append_nil _⟩
                  refine iteElim_mp (P := fun L => sOut ∈ L) hmr (fun _ h => hres' sOut h) (fun _ hmr => ?_)
                  refine iteElim_mp (P := fun L => sOut ∈ L) hmr (fun hfp hmr => ?_) (fun _ hmr =>
                    ihk (by omega) (count + 1) _ _ hmaxNext hnextFront hres' sOut hmr)
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfp
                  rcases hfp with ⟨hltMin, hnextEq⟩
                  have hfpIter : ∀ (d : Nat) (s : Jsonschema.Regex.MatchState), s ∈ frontier →
                      repeatLang (PureRegexMatches body) (count + d) (charSlice chars st.pos s.pos) := by
                    intro d
                    induction d with
                    | zero => intro s hs; exact (hfront s hs).2.2.2
                    | succ d ihd =>
                      intro s hs
                      have hsNext : s ∈ Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars k' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped) := by
                        rw [hnextEq]; exact hs
                      rcases hnextStep s hsNext with ⟨s0, hs0, hsStep⟩
                      rcases hfront s0 hs0 with ⟨h1, h2, _, _⟩
                      rcases ih k' (by omega) body rb hrb s0 s h2 hsStep with ⟨h5, _, _, h8⟩
                      rw [← charSlice_append h1 h5, show count + (d + 1) = (count + d) + 1 by omega]
                      exact repeatLang_append (ihd s0 hs0) ⟨_, [], h8, rfl, List.append_nil _⟩
                  cases hmax : max with
                  | none =>
                    simp only [hmax] at hmr
                    rcases hfront sOut hmr with ⟨h1, h2, h3, _⟩
                    have hrepMin := hfpIter (min - count) sOut hmr
                    rw [show count + (min - count) = min by omega] at hrepMin
                    exact ⟨h1, h2, h3, pureRegexMatches_repeat_iff.mpr
                      ⟨min, Nat.le_refl _, (fun _ h => by cases h), hrepMin⟩⟩
                  | some m =>
                    simp only [hmax] at hmr
                    split at hmr
                    · rename_i hminM
                      rcases hfront sOut hmr with ⟨h1, h2, h3, _⟩
                      have hrepMin := hfpIter (min - count) sOut hmr
                      rw [show count + (min - count) = min by omega] at hrepMin
                      exact ⟨h1, h2, h3, pureRegexMatches_repeat_iff.mpr
                        ⟨min, Nat.le_refl _, (fun m' hm' => by cases hm'; exact hminM), hrepMin⟩⟩
                    · cases hmr
            exact hrep f' (Nat.le_refl _) 0 [st] [] (fun _ _ => Nat.zero_le _)
              (fun s hs => by
                simp only [List.mem_singleton] at hs; subst hs
                exact ⟨Nat.le_refl _, hpos, id, by rw [charSlice_self]; rfl⟩)
              (fun _ hs => by cases hs) st' hm
        | any | anchorStart | anchorEnd | wordBoundary _ | backref _ | lookahead _ _ | lookbehind _ _ =>
          simp [patternToRegularExpression?] at hc
  exact hstrong fuel fuel (Nat.le_refl _) p r hc st st' hpos hmem

mutual
/-- Sufficient `Jsonschema.Regex.matchStep` fuel for completeness on a pure-regular pattern `p`
over an input of length `len`. -/
def pureRegexFuel : Jsonschema.Regex.Pattern → Nat → Nat
  | .empty, _ => 1
  | .char _, _ => 1
  | .charClass _ _, _ => 1
  | .group _ body, len => 1 + pureRegexFuel body len
  | .alt l r, len => 1 + max (pureRegexFuel l len) (pureRegexFuel r len)
  | .seq ps, len => 1 + pureRegexListFuel ps len
  | .repeat body min _ _, len => 1 + (min + len + 2) + pureRegexFuel body len
  | _, _ => 1

/-- Sufficient `Jsonschema.Regex.matchStep.matchSeqList` fuel for a sequence of pure-regular patterns. -/
def pureRegexListFuel : List Jsonschema.Regex.Pattern → Nat → Nat
  | [], _ => 1
  | p :: ps, len => 1 + max (pureRegexFuel p len) (pureRegexListFuel ps len)
end

/-- A chain of positions `i = p_0 ≤ p_1 ≤ ... ≤ p_k = j` witnessing `k` matches of `body`,
strictly advancing on every step from `strictFrom` onward (`strictFrom ≤ t → p_t < p_{t+1}`). -/
private def RepeatPath (chars : Array Char) (body : Jsonschema.Regex.Pattern)
    (strictFrom : Nat) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j ∧ j ≤ chars.size
  | k + 1, i, j =>
    ∃ mid, i ≤ mid ∧ mid ≤ j ∧ (strictFrom = 0 → i < mid) ∧
      PureRegexMatches body (charSlice chars i mid) ∧
      RepeatPath chars body (strictFrom - 1) k mid j

private theorem repeatPath_of_repeatLang {chars : Array Char} {body : Jsonschema.Regex.Pattern} :
    ∀ {k strictFrom i j : Nat}, i ≤ j → j ≤ chars.size →
      repeatLang (PureRegexMatches body) k (charSlice chars i j) →
      ∃ k', k' ≤ k ∧ min strictFrom k ≤ k' ∧ RepeatPath chars body strictFrom k' i j := by
  intro k
  induction k with
  | zero =>
    intro strictFrom i j hij hj hrl
    simp only [repeatLang] at hrl
    have hji : j = i := (charSlice_eq_nil_iff hij hj).mp hrl
    subst hji
    exact ⟨0, Nat.le_refl _, Nat.min_le_right _ _, rfl, hj⟩
  | succ k ih =>
    intro strictFrom i j hij hj hrl
    rcases hrl with ⟨u, v, hu, hv, huv⟩
    rcases (charSlice_eq_append_iff hij hj).mp huv.symm with ⟨mid, him, hmj, hcu, hcv⟩
    rw [← hcu] at hu
    rw [← hcv] at hv
    cases strictFrom with
    | zero =>
      by_cases heq : i = mid
      · subst heq
        rcases ih hmj hj hv with ⟨k', hk'le, _, hpath⟩
        exact ⟨k', by omega, Nat.zero_le _, hpath⟩
      · rcases ih hmj hj hv with ⟨k', hk'le, _, hpath⟩
        exact ⟨k' + 1, by omega, Nat.zero_le _, mid, him, hmj, fun _ => by omega, hu, hpath⟩
    | succ sf =>
      rcases ih (strictFrom := sf) hmj hj hv with ⟨k', hk'le, hk'ge, hpath⟩
      exact ⟨k' + 1, by omega, by omega, mid, him, hmj, (fun h => by cases h), hu, hpath⟩

private theorem repeatPath_len_le {chars : Array Char} {body : Jsonschema.Regex.Pattern} :
    ∀ {k strictFrom i j : Nat}, RepeatPath chars body strictFrom k i j →
      k ≤ strictFrom + (j - i) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; omega
  | succ k ih =>
    intro strictFrom i j hpath
    rcases hpath with ⟨mid, him, hmj, hstrict, _, hrest⟩
    have hrec := ih hrest
    cases strictFrom with
    | zero =>
      have hlt : i < mid := hstrict rfl
      simp only [Nat.zero_sub, Nat.zero_add] at hrec ⊢
      omega
    | succ sf =>
      simp only [Nat.add_sub_cancel] at hrec
      omega

private theorem repeatPath_le {chars : Array Char} {body : Jsonschema.Regex.Pattern} :
    ∀ {k strictFrom i j : Nat}, RepeatPath chars body strictFrom k i j → i ≤ j ∧ j ≤ chars.size := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ h; exact ⟨Nat.le_of_eq h.1, h.2⟩
  | succ k ih =>
    intro _ _ _ h
    rcases h with ⟨_, him, _, _, _, hrest⟩
    have ⟨h1, h2⟩ := ih hrest
    exact ⟨le_trans him h1, h2⟩

private theorem mem_results_matchRepeatFrontier_of_ge
    (chars : Array Char) {body : Jsonschema.Regex.Pattern} {rb : RegularExpression Char}
    (hrb : patternToRegularExpression? body = some rb)
    (hsize : chars.size < Jsonschema.Regex.maxBacktrackStates)
    (min : Nat) (max : Option Nat) (g : Bool) :
    ∀ (k count : Nat) (frontier results : List Jsonschema.Regex.MatchState),
      count ≥ min →
      (∀ y ∈ frontier, y.captures = #[] ∧ y.pos ≤ chars.size) →
      (∀ y ∈ results, y.captures = #[] ∧ y.pos ≤ chars.size) →
      ∀ s ∈ results,
        s ∈ Jsonschema.Regex.matchStep.matchRepeatFrontier chars k body min max g count frontier results := by
  intro k
  induction k with
  | zero =>
    intro count frontier results _ _ hresB s hs
    simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier]
    exact (mem_dedupMatchStates_iff (fun y hy => ⟨(hresB y hy).1, Nat.lt_of_le_of_lt (hresB y hy).2 hsize⟩) s).mpr hs
  | succ k' ihk =>
    intro count frontier results hge hfrontB hresB s hs
    simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier]
    split
    · exact (mem_dedupMatchStates_iff (fun y hy => ⟨(hresB y hy).1, Nat.lt_of_le_of_lt (hresB y hy).2 hsize⟩) s).mpr hs
    · have hres'B : ∀ y ∈ (if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
            else Jsonschema.Regex.dedupMatchStates (results ++ frontier)),
            y.captures = #[] ∧ y.pos ≤ chars.size := by
        intro y hy
        split at hy
        · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
          · exact hfrontB y h1
          · exact hresB y h2
        · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
          · exact hresB y h1
          · exact hfrontB y h2
      have hsRes' : s ∈ (if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
            else Jsonschema.Regex.dedupMatchStates (results ++ frontier)) := by
        have huB : ∀ y ∈ frontier ++ results, y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
          intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · exact ⟨(hfrontB y h1).1, Nat.lt_of_le_of_lt (hfrontB y h1).2 hsize⟩
          · exact ⟨(hresB y h2).1, Nat.lt_of_le_of_lt (hresB y h2).2 hsize⟩
        have huB2 : ∀ y ∈ results ++ frontier, y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
          intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · exact ⟨(hresB y h1).1, Nat.lt_of_le_of_lt (hresB y h1).2 hsize⟩
          · exact ⟨(hfrontB y h2).1, Nat.lt_of_le_of_lt (hfrontB y h2).2 hsize⟩
        split
        · exact (mem_dedupMatchStates_iff huB s).mpr (List.mem_append_right frontier hs)
        · exact (mem_dedupMatchStates_iff huB2 s).mpr (List.mem_append_left frontier hs)
      refine iteElim (P := fun L => s ∈ L) (fun _ => hsRes') (fun _ => ?_)
      refine iteElim (P := fun L => s ∈ L) (fun _ => hsRes') (fun _ => ?_)
      refine iteElim (P := fun L => s ∈ L) (fun hfp => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp; omega) (fun _ => ?_)
      apply ihk (count + 1) _ _ (by omega)
      · intro y hy
        have hfm := mem_of_mem_dedupMatchStates hy
        rw [List.mem_flatMap] at hfm
        rcases hfm with ⟨s0, hs0, hsStep⟩
        have hsStep' : y ∈ Jsonschema.Regex.matchStep chars k' body s0 :=
          (List.mem_filter.mp hsStep).1
        rcases matchStep_sound_pureRegex hrb chars k' s0 y (hfrontB s0 hs0).2 hsStep' with ⟨_, h2, h3, _⟩
        exact ⟨h3 (hfrontB s0 hs0).1, h2⟩
      · exact hres'B
      · exact hsRes'

/-- **Completeness of Executable `Jsonschema.Regex.matchStep` on Pure-Regular Patterns**:
For ANY pure-regular `p` accepted by `patternToRegularExpression?`, ANY input array `chars`
within the deduplication frontier budget (`chars.size < Jsonschema.Regex.maxBacktrackStates`),
ANY substring indices `i ≤ j ≤ chars.size`, and sufficient `fuel ≥ pureRegexFuel p chars.size`,
every match `PureRegexMatches p (charSlice chars i j)` is reached by `Jsonschema.Regex.matchStep`! -/
theorem matchStep_complete_pureRegex {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r)
    (chars : Array Char) (hsize : chars.size < Jsonschema.Regex.maxBacktrackStates)
    (fuel : Nat) (hfuel : pureRegexFuel p chars.size ≤ fuel)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ chars.size)
    (hpm : PureRegexMatches p (charSlice chars i j)) :
    ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈
      Jsonschema.Regex.matchStep chars fuel p { pos := i, captures := #[] } := by
  have hstrong : ∀ (n : Nat),
      (∀ (p : Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf p ≤ n → patternToRegularExpression? p = some r →
        ∀ (fuel : Nat), pureRegexFuel p chars.size ≤ fuel →
        ∀ {i j : Nat}, i ≤ j → j ≤ chars.size →
        PureRegexMatches p (charSlice chars i j) →
        ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈
          Jsonschema.Regex.matchStep chars fuel p { pos := i, captures := #[] }) ∧
      (∀ (ps : List Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf ps ≤ n → patternListToRegularExpression? ps = some r →
        ∀ (fuel : Nat), pureRegexListFuel ps chars.size ≤ fuel →
        ∀ (sts : List Jsonschema.Regex.MatchState),
        (∀ y ∈ sts, y.captures = #[] ∧ y.pos ≤ chars.size) →
        ∀ {i j : Nat}, i ≤ j → j ≤ chars.size →
        ({ pos := i, captures := #[] } : Jsonschema.Regex.MatchState) ∈ sts →
        PureRegexMatches (.seq ps) (charSlice chars i j) →
        ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈
          Jsonschema.Regex.matchStep.matchSeqList chars fuel ps sts) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro p; cases p <;> simp
      · intro ps; cases ps <;> simp
    | succ k ih =>
      constructor
      · intro p r hle hc fuel hfuel i j hij hj hpm
        cases p with
        | empty =>
          cases fuel with
          | zero => simp [pureRegexFuel] at hfuel
          | succ fuel' =>
            have hnil : charSlice chars i j = [] :=
              (show ∀ w, PureRegexMatches .empty w → w = [] from fun _ h => by cases h; rfl) _ hpm
            have hji : j = i := (charSlice_eq_nil_iff hij hj).mp hnil
            subst hji
            simp [Jsonschema.Regex.matchStep]
        | char c =>
          cases fuel with
          | zero => simp [pureRegexFuel] at hfuel
          | succ fuel' =>
            have heq : charSlice chars i j = [c] :=
              (show ∀ w, PureRegexMatches (.char c) w → w = [c] from fun _ h => by cases h; rfl) _ hpm
            rcases (charSlice_eq_singleton_iff hij hj).mp heq with ⟨rfl, hget⟩
            simp [Jsonschema.Regex.matchStep, hget]
        | charClass neg atoms =>
          cases neg with
          | true => simp [patternToRegularExpression?] at hc
          | false =>
            cases fuel with
            | zero => simp [pureRegexFuel] at hfuel
            | succ fuel' =>
              have hch : ∃ c, charSlice chars i j = [c] ∧ atoms.any (Jsonschema.Regex.matchAtom · c) = true :=
                (show ∀ w, PureRegexMatches (.charClass false atoms) w →
                  ∃ c, w = [c] ∧ atoms.any (Jsonschema.Regex.matchAtom · c) = true from
                  fun _ h => by cases h with | charClass ha => exact ⟨_, rfl, ha⟩) _ hpm
              rcases hch with ⟨c, heq, ha⟩
              rcases (charSlice_eq_singleton_iff hij hj).mp heq with ⟨rfl, hget⟩
              simp [Jsonschema.Regex.matchStep, hget, Jsonschema.Regex.matchCharClass, ha]
        | group idx body =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.group.sizeOf_spec] at hle
          simp only [pureRegexFuel] at hfuel
          cases fuel with
          | zero => omega
          | succ fuel' =>
            have hbody : PureRegexMatches body (charSlice chars i j) := by
              cases hpm with | group hb => exact hb
            have hrec := ih.1 body r (by omega) hc fuel' (by omega) hij hj hbody
            cases idx with
            | none => exact hrec
            | some idx' =>
              simp only [Jsonschema.Regex.matchStep]
              have hmapB : ∀ y ∈ (Jsonschema.Regex.matchStep chars fuel' body { pos := i, captures := #[] }).map
                  (fun st' => let caps := if idx' < st'.captures.size then st'.captures.set! idx' (some (i, st'.pos)) else st'.captures
                              { st' with captures := caps }),
                  y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                intro y hy
                rw [List.mem_map] at hy
                rcases hy with ⟨s0, hs0, rfl⟩
                rcases matchStep_sound_pureRegex hc chars fuel' { pos := i, captures := #[] } s0 (le_trans hij hj) hs0 with ⟨_, h2, h3, _⟩
                have hs0c := h3 rfl
                exact ⟨by simp [hs0c], Nat.lt_of_le_of_lt h2 hsize⟩
              rw [mem_dedupMatchStates_iff hmapB]
              rw [List.mem_map]
              exact ⟨{ pos := j, captures := #[] }, hrec, by simp⟩
        | alt l rPat =>
          simp only [patternToRegularExpression?] at hc
          cases hrl : patternToRegularExpression? l with
          | none => simp [hrl] at hc
          | some rl =>
            cases hrr : patternToRegularExpression? rPat with
            | none => simp [hrl, hrr] at hc
            | some rr =>
              simp only [Jsonschema.Regex.Pattern.alt.sizeOf_spec] at hle
              simp only [pureRegexFuel] at hfuel
              cases fuel with
              | zero => omega
              | succ fuel' =>
                simp only [Jsonschema.Regex.matchStep]
                have huB : ∀ y ∈ Jsonschema.Regex.matchStep chars fuel' l { pos := i, captures := #[] } ++
                    Jsonschema.Regex.matchStep chars fuel' rPat { pos := i, captures := #[] },
                    y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                  intro y hy
                  rcases List.mem_append.mp hy with hl | hr
                  · rcases matchStep_sound_pureRegex hrl chars fuel' _ y (le_trans hij hj) hl with ⟨_, h2, h3, _⟩
                    exact ⟨h3 rfl, Nat.lt_of_le_of_lt h2 hsize⟩
                  · rcases matchStep_sound_pureRegex hrr chars fuel' _ y (le_trans hij hj) hr with ⟨_, h2, h3, _⟩
                    exact ⟨h3 rfl, Nat.lt_of_le_of_lt h2 hsize⟩
                rw [mem_dedupMatchStates_iff huB, List.mem_append]
                cases hpm with
                | alt_left hl =>
                  exact Or.inl (ih.1 l rl (by omega) hrl fuel' (by omega) hij hj hl)
                | alt_right hr =>
                  exact Or.inr (ih.1 rPat rr (by omega) hrr fuel' (by omega) hij hj hr)
        | seq ps =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.seq.sizeOf_spec] at hle
          simp only [pureRegexFuel] at hfuel
          cases fuel with
          | zero => omega
          | succ fuel' =>
            simp only [Jsonschema.Regex.matchStep]
            exact ih.2 ps r (by omega) hc fuel' (by omega) [{ pos := i, captures := #[] }]
              (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ⟨rfl, le_trans hij hj⟩)
              hij hj List.mem_cons_self hpm
        | «repeat» body min max g =>
          simp only [patternToRegularExpression?] at hc
          cases hrb : patternToRegularExpression? body with
          | none => simp [hrb] at hc
          | some rb =>
            simp only [Jsonschema.Regex.Pattern.repeat.sizeOf_spec] at hle
            simp only [pureRegexFuel] at hfuel
            cases fuel with
            | zero => omega
            | succ fuel' =>
              simp only [Jsonschema.Regex.matchStep]
              rcases pureRegexMatches_repeat_iff.mp hpm with ⟨k0, hminK0, hmaxK0, hrl⟩
              rcases repeatPath_of_repeatLang (strictFrom := min) hij hj hrl with ⟨k', hk'le, hk'ge, hpath⟩
              have hminK' : min ≤ k' := by omega
              have hmaxK' : ∀ m, max = some m → k' ≤ m := fun m hm => le_trans hk'le (hmaxK0 m hm)
              have hk'Bound : k' ≤ min + (j - i) := repeatPath_len_le hpath
              have hbodyComp : ∀ (f : Nat), pureRegexFuel body chars.size ≤ f →
                  ∀ {a b : Nat}, a ≤ b → b ≤ chars.size →
                  PureRegexMatches body (charSlice chars a b) →
                  ({ pos := b, captures := #[] } : Jsonschema.Regex.MatchState) ∈
                    Jsonschema.Regex.matchStep chars f body { pos := a, captures := #[] } :=
                fun f hf a b hab hb hpmb => ih.1 body rb (by omega) hrb f hf hab hb hpmb
              have hgo : ∀ (rem count curI : Nat) (f : Nat)
                  (frontier results : List Jsonschema.Regex.MatchState),
                  rem + 1 + pureRegexFuel body chars.size ≤ f →
                  min ≤ count + rem →
                  (∀ m, max = some m → count + rem ≤ m) →
                  RepeatPath chars body (min - count) rem curI j →
                  ({ pos := curI, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier →
                  (∀ y ∈ frontier, y.captures = #[] ∧ y.pos ≤ chars.size) →
                  (∀ y ∈ results, y.captures = #[] ∧ y.pos ≤ chars.size) →
                  ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈
                    Jsonschema.Regex.matchStep.matchRepeatFrontier chars f body min max g count frontier results := by
                intro rem
                induction rem with
                | zero =>
                  intro count curI f frontier results hf hminC _ hpath0 hcurIn hfrontB hresB
                  rcases hpath0 with ⟨rfl, _⟩
                  cases f with
                  | zero => omega
                  | succ f' =>
                    simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier]
                    have hne : frontier.isEmpty = false := by
                      cases frontier with
                      | nil => cases hcurIn
                      | cons _ _ => rfl
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    have hgeMin : count ≥ min := by omega
                    have hres'B : ∀ y ∈ (if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
                          else Jsonschema.Regex.dedupMatchStates (results ++ frontier)),
                          y.captures = #[] ∧ y.pos ≤ chars.size := by
                      intro y hy
                      split at hy
                      · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
                        · exact hfrontB y h1
                        · exact hresB y h2
                      · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
                        · exact hresB y h1
                        · exact hfrontB y h2
                    have hjRes' : ({ pos := curI, captures := #[] } : Jsonschema.Regex.MatchState) ∈
                        (if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
                          else Jsonschema.Regex.dedupMatchStates (results ++ frontier)) := by
                      have huB1 : ∀ y ∈ frontier ++ results, y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                        intro y hy
                        rcases List.mem_append.mp hy with h1 | h2
                        · exact ⟨(hfrontB y h1).1, Nat.lt_of_le_of_lt (hfrontB y h1).2 hsize⟩
                        · exact ⟨(hresB y h2).1, Nat.lt_of_le_of_lt (hresB y h2).2 hsize⟩
                      have huB2 : ∀ y ∈ results ++ frontier, y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                        intro y hy
                        rcases List.mem_append.mp hy with h1 | h2
                        · exact ⟨(hresB y h1).1, Nat.lt_of_le_of_lt (hresB y h1).2 hsize⟩
                        · exact ⟨(hfrontB y h2).1, Nat.lt_of_le_of_lt (hfrontB y h2).2 hsize⟩
                      split
                      · exact (mem_dedupMatchStates_iff huB1 _).mpr (List.mem_append_left results hcurIn)
                      · exact (mem_dedupMatchStates_iff huB2 _).mpr (List.mem_append_right results hcurIn)
                    simp only [hgeMin, ↓reduceIte]
                    refine iteElim (P := fun L => ({ pos := curI, captures := #[] } : Jsonschema.Regex.MatchState) ∈ L)
                      (fun _ => hjRes') (fun _ => ?_)
                    refine iteElim (P := fun L => ({ pos := curI, captures := #[] } : Jsonschema.Regex.MatchState) ∈ L)
                      (fun _ => hjRes') (fun _ => ?_)
                    refine iteElim (P := fun L => ({ pos := curI, captures := #[] } : Jsonschema.Regex.MatchState) ∈ L)
                      (fun hfp => by
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfp; omega) (fun _ => ?_)
                    apply mem_results_matchRepeatFrontier_of_ge chars hrb hsize min max g f' (count + 1) _ _ (by omega)
                    · intro y hy
                      have hfm := mem_of_mem_dedupMatchStates hy
                      rw [List.mem_flatMap] at hfm
                      rcases hfm with ⟨s0, hs0, hsStep⟩
                      have hsStep' : y ∈ Jsonschema.Regex.matchStep chars f' body s0 :=
                        (List.mem_filter.mp hsStep).1
                      rcases matchStep_sound_pureRegex hrb chars f' s0 y (hfrontB s0 hs0).2 hsStep' with ⟨_, h2, h3, _⟩
                      exact ⟨h3 (hfrontB s0 hs0).1, h2⟩
                    · exact hres'B
                    · exact hjRes'
                | succ rem' ihRem =>
                  intro count curI f frontier results hf hminC hmaxC hpathS hcurIn hfrontB hresB
                  rcases hpathS with ⟨mid, hcm, hmj, hstrict, hbodyM, hrestPath⟩
                  cases f with
                  | zero => omega
                  | succ f' =>
                    simp only [Jsonschema.Regex.matchStep.matchRepeatFrontier]
                    have hne : frontier.isEmpty = false := by
                      cases frontier with
                      | nil => cases hcurIn
                      | cons _ _ => rfl
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    refine iteElim (P := fun L => ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈ L)
                      (fun hcanF => by
                        exfalso
                        cases hmax : max with
                        | none => simp [hmax] at hcanF
                        | some m =>
                          have hleM := hmaxC m hmax
                          simp only [hmax, Bool.not_eq_true', decide_eq_false_iff_not] at hcanF
                          omega)
                      (fun _ => ?_)
                    have hstepListB : ∀ y ∈ frontier.flatMap (fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars f' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped),
                        y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                      intro y hy
                      rw [List.mem_flatMap] at hy
                      rcases hy with ⟨s0, hs0, hsStep⟩
                      have hsStep' : y ∈ Jsonschema.Regex.matchStep chars f' body s0 := by
                        split at hsStep
                        · exact (List.mem_filter.mp hsStep).1
                        · exact hsStep
                      rcases matchStep_sound_pureRegex hrb chars f' s0 y (hfrontB s0 hs0).2 hsStep' with ⟨_, h2, h3, _⟩
                      exact ⟨h3 (hfrontB s0 hs0).1, Nat.lt_of_le_of_lt h2 hsize⟩
                    have hmidInNext : ({ pos := mid, captures := #[] } : Jsonschema.Regex.MatchState) ∈
                        Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars f' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped) := by
                      rw [mem_dedupMatchStates_iff hstepListB, List.mem_flatMap]
                      refine ⟨{ pos := curI, captures := #[] }, hcurIn, ?_⟩
                      have hmidStep := hbodyComp f' (by omega) hcm (le_trans hmj hj) hbodyM
                      split
                      · rename_i hge
                        rw [List.mem_filter]
                        refine ⟨hmidStep, ?_⟩
                        have hsf0 : min - count = 0 := by omega
                        have hltMid : curI < mid := hstrict hsf0
                        simp only [ne_eq, decide_eq_true_eq]; omega
                      · exact hmidStep
                    have hnextNe : (Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars f' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped)).isEmpty = false := by
                      cases h : Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars f' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped) with
                      | nil => rw [h] at hmidInNext; cases hmidInNext
                      | cons _ _ => rfl
                    simp only [hnextNe, Bool.false_eq_true, ↓reduceIte]
                    by_cases hfp : (decide (count < min) &&
                        (Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                          let stepped := Jsonschema.Regex.matchStep chars f' body s0
                          if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped) == frontier)) = true
                    · simp only [hfp, ↓reduceIte]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfp
                      rcases hfp with ⟨hltMin, hnextEq⟩
                      have hfpStep : ∀ (a b : Nat), a ≤ b → b ≤ chars.size →
                          PureRegexMatches body (charSlice chars a b) →
                          ({ pos := a, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier →
                          ({ pos := b, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier := by
                        intro a b hab hb hpmab haIn
                        rw [← hnextEq, mem_dedupMatchStates_iff hstepListB, List.mem_flatMap]
                        refine ⟨{ pos := a, captures := #[] }, haIn, ?_⟩
                        have hnotGe : ¬ (count ≥ min) := by omega
                        simp only [hnotGe, ↓reduceIte]
                        exact hbodyComp f' (by omega) hab hb hpmab
                      have hfpPath : ∀ (d sf a : Nat), RepeatPath chars body sf d a j →
                          ({ pos := a, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier →
                          ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier := by
                        intro d
                        induction d with
                        | zero =>
                          intro _ a hp haIn
                          rcases hp with ⟨rfl, _⟩; exact haIn
                        | succ d ihd =>
                          intro sf a hp haIn
                          rcases hp with ⟨m0, ham, hmj0, _, hbm, hrest0⟩
                          exact ihd _ m0 hrest0 (hfpStep a m0 ham (le_trans hmj0 hj) hbm haIn)
                      have hjInFront : ({ pos := j, captures := #[] } : Jsonschema.Regex.MatchState) ∈ frontier :=
                        hfpPath rem' (min - count - 1) mid hrestPath (hnextEq ▸ hmidInNext)
                      cases hmax : max with
                      | none => exact hjInFront
                      | some m =>
                        have hminM : min ≤ m := le_trans hminC (hmaxC m hmax)
                        simp only [hminM, ↓reduceIte]
                        exact hjInFront
                    · simp only [hfp]
                      have hres'B : ∀ y ∈ (if count ≥ min then
                            if g then Jsonschema.Regex.dedupMatchStates (frontier ++ results)
                            else Jsonschema.Regex.dedupMatchStates (results ++ frontier)
                          else results), y.captures = #[] ∧ y.pos ≤ chars.size := by
                        intro y hy
                        split at hy
                        · split at hy
                          · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
                            · exact hfrontB y h1
                            · exact hresB y h2
                          · rcases List.mem_append.mp (mem_of_mem_dedupMatchStates hy) with h1 | h2
                            · exact hresB y h1
                            · exact hfrontB y h2
                        · exact hresB y hy
                      have hnextFrontB : ∀ y ∈ Jsonschema.Regex.dedupMatchStates (frontier.flatMap fun s0 =>
                            let stepped := Jsonschema.Regex.matchStep chars f' body s0
                            if count ≥ min then stepped.filter (fun s' => s'.pos ≠ s0.pos) else stepped),
                          y.captures = #[] ∧ y.pos ≤ chars.size := by
                        intro y hy
                        have hfm := mem_of_mem_dedupMatchStates hy
                        rw [List.mem_flatMap] at hfm
                        rcases hfm with ⟨s0, hs0, hsStep⟩
                        have hsStep' : y ∈ Jsonschema.Regex.matchStep chars f' body s0 := by
                          split at hsStep
                          · exact (List.mem_filter.mp hsStep).1
                          · exact hsStep
                        rcases matchStep_sound_pureRegex hrb chars f' s0 y (hfrontB s0 hs0).2 hsStep' with ⟨_, h2, h3, _⟩
                        exact ⟨h3 (hfrontB s0 hs0).1, h2⟩
                      have hsubEq : min - (count + 1) = min - count - 1 := by omega
                      rw [← hsubEq] at hrestPath
                      exact ihRem (count + 1) mid f' _ _ (by omega) (by omega)
                        (fun m hm => by have := hmaxC m hm; omega)
                        hrestPath hmidInNext hnextFrontB hres'B
              have hsub0 : min - 0 = min := Nat.sub_zero min
              rw [← hsub0] at hpath
              exact hgo k' 0 i fuel' [{ pos := i, captures := #[] }] [] (by omega) (by omega)
                (fun m hm => by simpa using hmaxK' m hm)
                hpath List.mem_cons_self
                (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ⟨rfl, le_trans hij hj⟩)
                (fun _ hy => by cases hy)
        | any | anchorStart | anchorEnd | wordBoundary _ | backref _ | lookahead _ _ | lookbehind _ _ =>
          simp [patternToRegularExpression?] at hc
      · intro ps r hle hc fuel hfuel sts hstsB i j hij hj hiIn hpm
        cases ps with
        | nil =>
          cases fuel with
          | zero => simp [pureRegexListFuel] at hfuel
          | succ fuel' =>
            have hnil : charSlice chars i j = [] :=
              (show ∀ w, PureRegexMatches (.seq []) w → w = [] from fun _ h => by cases h; rfl) _ hpm
            have hji : j = i := (charSlice_eq_nil_iff hij hj).mp hnil
            subst hji
            simpa [Jsonschema.Regex.matchStep.matchSeqList] using hiIn
        | cons p rest =>
          simp only [patternListToRegularExpression?] at hc
          cases hrp : patternToRegularExpression? p with
          | none => simp [hrp] at hc
          | some rp =>
            cases hrps : patternListToRegularExpression? rest with
            | none => simp [hrp, hrps] at hc
            | some rps =>
              simp only [List.cons.sizeOf_spec] at hle
              simp only [pureRegexListFuel] at hfuel
              cases fuel with
              | zero => omega
              | succ fuel' =>
                have hsplit : ∃ u v, charSlice chars i j = u ++ v ∧
                    PureRegexMatches p u ∧ PureRegexMatches (.seq rest) v :=
                  (show ∀ w, PureRegexMatches (.seq (p :: rest)) w →
                    ∃ u v, w = u ++ v ∧ PureRegexMatches p u ∧ PureRegexMatches (.seq rest) v from
                    fun _ h => by cases h with | seq_cons hp hps => exact ⟨_, _, rfl, hp, hps⟩) _ hpm
                rcases hsplit with ⟨u, v, huv, hpM, hpsM⟩
                rcases (charSlice_eq_append_iff hij hj).mp huv with ⟨mid, him, hmj, hcu, hcv⟩
                rw [← hcu] at hpM
                rw [← hcv] at hpsM
                have hmidStep := ih.1 p rp (by omega) hrp fuel' (by omega) him (le_trans hmj hj) hpM
                have hfmB : ∀ y ∈ sts.flatMap (Jsonschema.Regex.matchStep chars fuel' p),
                    y.captures = #[] ∧ y.pos < Jsonschema.Regex.maxBacktrackStates := by
                  intro y hy
                  rw [List.mem_flatMap] at hy
                  rcases hy with ⟨s0, hs0, hsStep⟩
                  rcases matchStep_sound_pureRegex hrp chars fuel' s0 y (hstsB s0 hs0).2 hsStep with ⟨_, h2, h3, _⟩
                  exact ⟨h3 (hstsB s0 hs0).1, Nat.lt_of_le_of_lt h2 hsize⟩
                have hmidInNext : ({ pos := mid, captures := #[] } : Jsonschema.Regex.MatchState) ∈
                    Jsonschema.Regex.dedupMatchStates (sts.flatMap (Jsonschema.Regex.matchStep chars fuel' p)) := by
                  rw [mem_dedupMatchStates_iff hfmB, List.mem_flatMap]
                  exact ⟨{ pos := i, captures := #[] }, hiIn, hmidStep⟩
                have hnextNe : (Jsonschema.Regex.dedupMatchStates (sts.flatMap (Jsonschema.Regex.matchStep chars fuel' p))).isEmpty = false := by
                  cases h : Jsonschema.Regex.dedupMatchStates (sts.flatMap (Jsonschema.Regex.matchStep chars fuel' p)) with
                  | nil => rw [h] at hmidInNext; cases hmidInNext
                  | cons _ _ => rfl
                simp only [Jsonschema.Regex.matchStep.matchSeqList, hnextNe, Bool.false_eq_true, ↓reduceIte]
                have hnextB : ∀ y ∈ Jsonschema.Regex.dedupMatchStates (sts.flatMap (Jsonschema.Regex.matchStep chars fuel' p)),
                    y.captures = #[] ∧ y.pos ≤ chars.size := by
                  intro y hy
                  have hfm := mem_of_mem_dedupMatchStates hy
                  rw [List.mem_flatMap] at hfm
                  rcases hfm with ⟨s0, hs0, hsStep⟩
                  rcases matchStep_sound_pureRegex hrp chars fuel' s0 y (hstsB s0 hs0).2 hsStep with ⟨_, h2, h3, _⟩
                  exact ⟨h3 (hstsB s0 hs0).1, h2⟩
                exact ih.2 rest rps (by omega) hrps fuel' (by omega) _ hnextB hmj hj hmidInNext hpsM
  exact (hstrong (sizeOf p)).1 p r (Nat.le_refl _) hc fuel hfuel hij hj hpm

/-- **End-to-End Exact Equivalence (`Jsonschema.Regex.matchStep` ↔ Cslib `εNA.FinAcc`)**:
For EVERY pure-regular `p` accepted by `patternToRegularExpression? p = some r`, EVERY input
`chars` within the deduplication frontier budget (`chars.size < Jsonschema.Regex.maxBacktrackStates`),
EVERY substring `[i, j)` (`i ≤ j ≤ chars.size`), and sufficient fuel (`pureRegexFuel p chars.size ≤ fuel`),
the real executable matcher `Jsonschema.Regex.matchStep` reaches position `j` from `i` if and only
if the slice `charSlice chars i j` is accepted by Cslib's finite-state Thompson automaton
`r.toEpsilonNA`! -/
theorem matchStep_iff_mem_epsilonNA_language
    {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r)
    (chars : Array Char) (hsize : chars.size < Jsonschema.Regex.maxBacktrackStates)
    (fuel : Nat) (hfuel : pureRegexFuel p chars.size ≤ fuel)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ chars.size) :
    (∃ st' ∈ Jsonschema.Regex.matchStep chars fuel p { pos := i, captures := #[] }, st'.pos = j) ↔
      charSlice chars i j ∈ Acceptor.language r.toEpsilonNA := by
  rw [patternToEpsilonNA_language hc]
  constructor
  · rintro ⟨st', hmem, rfl⟩
    exact (matchStep_sound_pureRegex hc chars fuel { pos := i, captures := #[] } st' (le_trans hij hj) hmem).2.2.2
  · intro hpm
    exact ⟨{ pos := j, captures := #[] },
           matchStep_complete_pureRegex hc chars hsize fuel hfuel hij hj hpm, rfl⟩

/-- **End-to-End Unanchored ECMA-262 Substring Equivalence (`matchStep` ↔ `⊤ * L(r.toEpsilonNA) * ⊤`)**:
For EVERY pure-regular `p` accepted by `patternToRegularExpression? p = some r`, EVERY string `s`
with `s.toList.length < Jsonschema.Regex.maxBacktrackStates`, and sufficient fuel
(`pureRegexFuel p s.toList.length ≤ fuel`), unanchored substring matching by
`Jsonschema.Regex.matchStep` succeeds if and only if `s.toList` lies in the formally regular
unanchored language `⊤ * Acceptor.language r.toEpsilonNA * ⊤`! -/
theorem matchStep_unanchored_iff_mem_unanchored_language
    {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r)
    (s : String) (hsize : s.toList.length < Jsonschema.Regex.maxBacktrackStates)
    (fuel : Nat) (hfuel : pureRegexFuel p s.toList.length ≤ fuel) :
    (∃ start ≤ s.toList.length,
      !(Jsonschema.Regex.matchStep s.toList.toArray fuel p { pos := start, captures := #[] }).isEmpty) ↔
      s.toList ∈ (⊤ : Language Char) * Acceptor.language r.toEpsilonNA * (⊤ : Language Char) := by
  let chars := s.toList.toArray
  have hcharsSize : chars.size = s.toList.length := by simp [chars]
  have hcharsList : chars.toList = s.toList := by simp [chars]
  have hfull : charSlice chars 0 chars.size = s.toList := by
    simp [charSlice, hcharsList, hcharsSize]
  rw [patternToEpsilonNA_language hc]
  constructor
  · rintro ⟨start, hstart, hne⟩
    cases hres : Jsonschema.Regex.matchStep chars fuel p { pos := start, captures := #[] } with
    | nil => simp [chars, hres] at hne
    | cons st' rest =>
      have hmem : st' ∈ Jsonschema.Regex.matchStep chars fuel p { pos := start, captures := #[] } := by
        rw [hres]; exact List.mem_cons_self
      rcases matchStep_sound_pureRegex hc chars fuel { pos := start, captures := #[] } st'
        (by omega) hmem with ⟨hle1, hle2, _, hpm⟩
      rw [← hfull, ← charSlice_append (Nat.zero_le start) (le_trans hle1 hle2),
          ← charSlice_append hle1 hle2, ← List.append_assoc]
      exact Language.mem_mul.mpr ⟨charSlice chars 0 start ++ charSlice chars start st'.pos,
        Language.mem_mul.mpr ⟨charSlice chars 0 start, trivial, charSlice chars start st'.pos, hpm, rfl⟩,
        charSlice chars st'.pos chars.size, trivial, rfl⟩
  · intro hmem
    rcases Language.mem_mul.mp hmem with ⟨prefMid, hpm1, suf, _, heq1⟩
    rcases Language.mem_mul.mp hpm1 with ⟨pref, _, mid, hmid, rfl⟩
    have hfullEq : charSlice chars 0 chars.size = (pref ++ mid) ++ suf := hfull.trans heq1.symm
    rcases (charSlice_eq_append_iff (Nat.zero_le _) (Nat.le_refl _)).mp hfullEq with
      ⟨k2, _, hk2, hslice1, _⟩
    rcases (charSlice_eq_append_iff (Nat.zero_le k2) hk2).mp hslice1 with
      ⟨k1, _, hk12, _, hsliceMid⟩
    rw [← hsliceMid] at hmid
    have hcomp := matchStep_complete_pureRegex hc chars (by omega) fuel (by omega) hk12 hk2 hmid
    refine ⟨k1, by omega, ?_⟩
    cases hres : Jsonschema.Regex.matchStep chars fuel p { pos := k1, captures := #[] } with
    | nil => rw [hres] at hcomp; cases hcomp
    | cons _ _ => rfl

/-! ### 7. Production Lockstep Thompson NFA (`Regex.runNfa` / `Regex.isMatch`) ↔ Cslib `εNA.FinAcc` -/

/-- Exact equivalence between core `Jsonschema.Regex.RegexMatches` and `PureRegexMatches` across
the entire pure-regular fragment accepted by `patternToRegularExpression?`. -/
theorem regexMatches_iff_pureRegexMatches
    {p : Jsonschema.Regex.Pattern} {r : RegularExpression Char}
    (hc : patternToRegularExpression? p = some r)
    (chars : Array Char) {i j : Nat} (hij : i ≤ j) (hj : j ≤ chars.size) :
    Jsonschema.Regex.RegexMatches chars p i j ↔ PureRegexMatches p (charSlice chars i j) := by
  have hstrong : ∀ (n : Nat),
      (∀ (p : Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf p ≤ n → patternToRegularExpression? p = some r →
        ∀ {i j : Nat}, i ≤ j → j ≤ chars.size →
          (Jsonschema.Regex.RegexMatches chars p i j ↔ PureRegexMatches p (charSlice chars i j))) ∧
      (∀ (ps : List Jsonschema.Regex.Pattern) (r : RegularExpression Char),
        sizeOf ps ≤ n → patternListToRegularExpression? ps = some r →
        ∀ {i j : Nat}, i ≤ j → j ≤ chars.size →
          (Jsonschema.Regex.RegexMatches chars (.seq ps) i j ↔
            PureRegexMatches (.seq ps) (charSlice chars i j))) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro p _ hle; cases p <;> simp at hle
      · intro ps _ hle; cases ps <;> simp at hle
    | succ m ih =>
      constructor
      · intro p r hle hc i j hij hj
        cases p with
        | empty =>
          constructor
          · intro hm; cases hm; rw [charSlice_self]; exact .empty
          · intro hp
            have hnil : charSlice chars i j = [] :=
              (show ∀ w, PureRegexMatches .empty w → w = [] from fun _ h => by cases h; rfl) _ hp
            have hji := (charSlice_eq_nil_iff hij hj).mp hnil
            subst hji; exact .empty hj
        | char c =>
          constructor
          · intro hm; cases hm with
            | char hi hch =>
              rw [charSlice_succ (by rw [Array.getElem?_eq_getElem hi, hch])]
              exact .char c
          · intro hp
            have heq : charSlice chars i j = [c] :=
              (show ∀ w, PureRegexMatches (.char c) w → w = [c] from fun _ h => by cases h; rfl) _ hp
            rcases (charSlice_eq_singleton_iff hij hj).mp heq with ⟨rfl, hget⟩
            have hi : i < chars.size := by omega
            rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hget
            exact .char hi hget
        | charClass neg atoms =>
          cases neg with
          | true => simp [patternToRegularExpression?] at hc
          | false =>
            constructor
            · intro hm; cases hm with
              | charClass hi hmc =>
                rw [charSlice_succ (Array.getElem?_eq_getElem hi)]
                exact .charClass (by simpa [Jsonschema.Regex.matchCharClass] using hmc)
            · intro hp
              have ⟨c, heq, hmc⟩ : ∃ c, charSlice chars i j = [c] ∧
                  atoms.any (Jsonschema.Regex.matchAtom · c) = true :=
                (show ∀ w, PureRegexMatches (.charClass false atoms) w →
                  ∃ c, w = [c] ∧ atoms.any (Jsonschema.Regex.matchAtom · c) = true from
                  fun _ h => by cases h with | charClass hm => exact ⟨_, rfl, hm⟩) _ hp
              rcases (charSlice_eq_singleton_iff hij hj).mp heq with ⟨rfl, hget⟩
              have hi : i < chars.size := by omega
              rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hget
              subst hget
              exact .charClass hi (by simpa [Jsonschema.Regex.matchCharClass] using hmc)
        | group idx body =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.group.sizeOf_spec] at hle
          have hb := ih.1 body r (by omega) hc hij hj
          constructor
          · intro hm; cases hm with | group h => exact .group (hb.mp h)
          · intro hp; cases hp with | group h => exact .group (hb.mpr h)
        | alt l rPat =>
          simp only [patternToRegularExpression?] at hc
          cases hrl : patternToRegularExpression? l with
          | none => simp [hrl] at hc
          | some rl =>
            cases hrr : patternToRegularExpression? rPat with
            | none => simp [hrl, hrr] at hc
            | some rr =>
              simp only [Jsonschema.Regex.Pattern.alt.sizeOf_spec] at hle
              have hl := ih.1 l rl (by omega) hrl hij hj
              have hr := ih.1 rPat rr (by omega) hrr hij hj
              constructor
              · intro hm; cases hm with
                | alt_left h => exact .alt_left (hl.mp h)
                | alt_right h => exact .alt_right (hr.mp h)
              · intro hp; cases hp with
                | alt_left h => exact .alt_left (hl.mpr h)
                | alt_right h => exact .alt_right (hr.mpr h)
        | seq ps =>
          simp only [patternToRegularExpression?] at hc
          simp only [Jsonschema.Regex.Pattern.seq.sizeOf_spec] at hle
          exact ih.2 ps r (by omega) hc hij hj
        | «repeat» body min max g =>
          simp only [patternToRegularExpression?] at hc
          cases hrb : patternToRegularExpression? body with
          | none => simp [hrb] at hc
          | some rb =>
            simp only [Jsonschema.Regex.Pattern.repeat.sizeOf_spec] at hle
            have hbody : ∀ {a b : Nat}, a ≤ b → b ≤ chars.size →
                (Jsonschema.Regex.RegexMatches chars body a b ↔
                  PureRegexMatches body (charSlice chars a b)) :=
              fun hab hb => ih.1 body rb (by omega) hrb hab hb
            have hrep : ∀ (k a b : Nat), a ≤ b → b ≤ chars.size →
                (Jsonschema.Regex.RepeatMatches chars body k a b ↔
                  repeatLang (PureRegexMatches body) k (charSlice chars a b)) := by
              intro k
              induction k with
              | zero =>
                intro a b hab hb
                constructor
                · intro h; cases h; rw [charSlice_self]; rfl
                · intro h
                  have hba := (charSlice_eq_nil_iff hab hb).mp h
                  subst hba; exact .zero hb
              | succ k ihk =>
                intro a b hab hb
                constructor
                · intro h; cases h with
                  | succ h1 h2 =>
                    have hb1 := Jsonschema.Regex.regexMatches_bounds h1
                    have hb2 := Jsonschema.Regex.repeatMatches_bounds h2
                    exact ⟨charSlice chars a _, charSlice chars _ b,
                      (hbody hb1.1 hb1.2).mp h1,
                      (ihk _ b hb2.1 hb2.2).mp h2,
                      charSlice_append hb1.1 hb2.1⟩
                · rintro ⟨u, v, hu, hv, huv⟩
                  rcases (charSlice_eq_append_iff hab hb).mp huv.symm with ⟨mid, ham, hmb, rfl, rfl⟩
                  exact .succ ((hbody ham (le_trans hmb hb)).mpr hu) ((ihk mid b hmb hb).mpr hv)
            rw [pureRegexMatches_repeat_iff]
            constructor
            · intro hm; cases hm with
              | «repeat» hmin hmax hr =>
                exact ⟨_, hmin, hmax, (hrep _ i j hij hj).mp hr⟩
            · rintro ⟨k, hmin, hmax, hk⟩
              exact .repeat hmin hmax ((hrep k i j hij hj).mpr hk)
        | any | anchorStart | anchorEnd | wordBoundary _ | backref _ | lookahead _ _ | lookbehind _ _ =>
          simp [patternToRegularExpression?] at hc
      · intro ps r hle hc i j hij hj
        cases ps with
        | nil =>
          constructor
          · intro hm; cases hm; rw [charSlice_self]; exact .seq_nil
          · intro hp
            have hnil : charSlice chars i j = [] :=
              (show ∀ w, PureRegexMatches (.seq []) w → w = [] from fun _ h => by cases h; rfl) _ hp
            have hji := (charSlice_eq_nil_iff hij hj).mp hnil
            subst hji; exact .seq_nil hj
        | cons p rest =>
          simp only [patternListToRegularExpression?] at hc
          cases hrp : patternToRegularExpression? p with
          | none => simp [hrp] at hc
          | some rp =>
            cases hrps : patternListToRegularExpression? rest with
            | none => simp [hrp, hrps] at hc
            | some rps =>
              simp only [List.cons.sizeOf_spec] at hle
              constructor
              · intro hm; cases hm with
                | seq_cons h1 h2 =>
                  have hb1 := Jsonschema.Regex.regexMatches_bounds h1
                  have hb2 := Jsonschema.Regex.regexMatches_bounds h2
                  rw [← charSlice_append hb1.1 hb2.1]
                  exact .seq_cons
                    ((ih.1 p rp (by omega) hrp hb1.1 hb1.2).mp h1)
                    ((ih.2 rest rps (by omega) hrps hb2.1 hb2.2).mp h2)
              · intro hp
                have hsp : ∃ u v, charSlice chars i j = u ++ v ∧
                    PureRegexMatches p u ∧ PureRegexMatches (.seq rest) v :=
                  (show ∀ w, PureRegexMatches (.seq (p :: rest)) w →
                    ∃ u v, w = u ++ v ∧ PureRegexMatches p u ∧ PureRegexMatches (.seq rest) v from
                    fun _ h => by cases h with | seq_cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩) _ hp
                rcases hsp with ⟨u, v, huv, hu, hv⟩
                rcases (charSlice_eq_append_iff hij hj).mp huv with ⟨mid, him, hmj, rfl, rfl⟩
                exact .seq_cons
                  ((ih.1 p rp (by omega) hrp him (le_trans hmj hj)).mpr hu)
                  ((ih.2 rest rps (by omega) hrps hmj hj).mpr hv)
  exact (hstrong (sizeOf p)).1 p r (Nat.le_refl _) hc hij hj

/-- **End-to-End Production Thompson NFA ↔ Cslib `εNA.FinAcc` Equivalence (Unbounded String Length!)**:
For EVERY pure-regular `p` accepted by `patternToRegularExpression? p = some r`, whenever our
production compiler builds a Thompson NFA `compileNfa p (mustStartAtZero p) = some nfa`, the
zero-allocation lockstep engine `Jsonschema.Regex.runNfa nfa s` (both `runNfaSmall` and
`runNfaLarge`) accepts `s : String` **if and only if** `s.toList` belongs to the unanchored
regular language `⊤ * Acceptor.language r.toEpsilonNA * ⊤` of Cslib's finite-state Thompson
automaton `r.toEpsilonNA` — with ZERO string-length or fuel restrictions! -/
theorem runNfa_iff_mem_unanchored_epsilonNA
    {p : Jsonschema.Regex.Pattern} {nfa : Jsonschema.Regex.Nfa} {r : RegularExpression Char}
    (hnfa : Jsonschema.Regex.compileNfa p (Jsonschema.Regex.mustStartAtZero p) = some nfa)
    (hc : patternToRegularExpression? p = some r)
    (s : String) :
    Jsonschema.Regex.runNfa nfa s = true ↔
      s.toList ∈ (⊤ : Language Char) * Acceptor.language r.toEpsilonNA * (⊤ : Language Char) := by
  let chars := s.toList.toArray
  have hcharsSize : chars.size = s.toList.length := by simp [chars]
  have hcharsList : chars.toList = s.toList := by simp [chars]
  have hfull : charSlice chars 0 chars.size = s.toList := by
    simp [charSlice, hcharsList, hcharsSize]
  rw [Jsonschema.Regex.runNfa_iff_regexMatches hnfa s, patternToEpsilonNA_language hc]
  constructor
  · rintro ⟨i, j, hij, hj, hrm⟩
    have hpm : PureRegexMatches p (charSlice chars i j) :=
      (regexMatches_iff_pureRegexMatches hc chars hij (by omega)).mp hrm
    rw [← hfull, ← charSlice_append (Nat.zero_le i) (le_trans hij (by omega : j ≤ chars.size)),
        ← charSlice_append hij (by omega : j ≤ chars.size), ← List.append_assoc]
    exact Language.mem_mul.mpr ⟨charSlice chars 0 i ++ charSlice chars i j,
      Language.mem_mul.mpr ⟨charSlice chars 0 i, trivial, charSlice chars i j, hpm, rfl⟩,
      charSlice chars j chars.size, trivial, rfl⟩
  · intro hmem
    rcases Language.mem_mul.mp hmem with ⟨prefMid, hpm1, suf, _, heq1⟩
    rcases Language.mem_mul.mp hpm1 with ⟨pref, _, mid, hmid, rfl⟩
    have hfullEq : charSlice chars 0 chars.size = (pref ++ mid) ++ suf := hfull.trans heq1.symm
    rcases (charSlice_eq_append_iff (Nat.zero_le _) (Nat.le_refl _)).mp hfullEq with
      ⟨k2, _, hk2, hslice1, _⟩
    rcases (charSlice_eq_append_iff (Nat.zero_le k2) hk2).mp hslice1 with
      ⟨k1, _, hk12, _, hsliceMid⟩
    rw [← hsliceMid] at hmid
    exact ⟨k1, k2, hk12, by omega,
      (regexMatches_iff_pureRegexMatches hc chars hk12 hk2).mpr hmid⟩

/-- **End-to-End Production `Regex.isMatch` ↔ Cslib `εNA.FinAcc` Equivalence**:
Whenever `Regex.compile src = .ok c` produces a Thompson NFA (`c.nfa? = some nfa`) and
`patternToRegularExpression? c.pattern = some r`, the production `Regex.isMatch c s` agrees
identically with Cslib's Thompson `εNA` on EVERY string `s`. -/
theorem isMatch_nfa_iff_mem_unanchored_epsilonNA
    {src : String} {c : Jsonschema.Regex.Compiled} {nfa : Jsonschema.Regex.Nfa}
    {r : RegularExpression Char}
    (hcomp : Jsonschema.Regex.compile src = .ok c)
    (hnfa : c.nfa? = some nfa)
    (hc : patternToRegularExpression? c.pattern = some r)
    (s : String) :
    Jsonschema.Regex.isMatch c s = true ↔
      s.toList ∈ (⊤ : Language Char) * Acceptor.language r.toEpsilonNA * (⊤ : Language Char) := by
  have hrm := Jsonschema.Regex.isMatch_nfa_iff_regexMatches hcomp hnfa s
  let chars := s.toList.toArray
  have hcharsSize : chars.size = s.toList.length := by simp [chars]
  have hcharsList : chars.toList = s.toList := by simp [chars]
  have hfull : charSlice chars 0 chars.size = s.toList := by
    simp [charSlice, hcharsList, hcharsSize]
  rw [hrm, patternToEpsilonNA_language hc]
  constructor
  · rintro ⟨i, j, hij, hj, hm⟩
    have hpm : PureRegexMatches c.pattern (charSlice chars i j) :=
      (regexMatches_iff_pureRegexMatches hc chars hij (by omega)).mp hm
    rw [← hfull, ← charSlice_append (Nat.zero_le i) (le_trans hij (by omega : j ≤ chars.size)),
        ← charSlice_append hij (by omega : j ≤ chars.size), ← List.append_assoc]
    exact Language.mem_mul.mpr ⟨charSlice chars 0 i ++ charSlice chars i j,
      Language.mem_mul.mpr ⟨charSlice chars 0 i, trivial, charSlice chars i j, hpm, rfl⟩,
      charSlice chars j chars.size, trivial, rfl⟩
  · intro hmem
    rcases Language.mem_mul.mp hmem with ⟨prefMid, hpm1, suf, _, heq1⟩
    rcases Language.mem_mul.mp hpm1 with ⟨pref, _, mid, hmid, rfl⟩
    have hfullEq : charSlice chars 0 chars.size = (pref ++ mid) ++ suf := hfull.trans heq1.symm
    rcases (charSlice_eq_append_iff (Nat.zero_le _) (Nat.le_refl _)).mp hfullEq with
      ⟨k2, _, hk2, hslice1, _⟩
    rcases (charSlice_eq_append_iff (Nat.zero_le k2) hk2).mp hslice1 with
      ⟨k1, _, hk12, _, hsliceMid⟩
    rw [← hsliceMid] at hmid
    exact ⟨k1, k2, hk12, by omega,
      (regexMatches_iff_pureRegexMatches hc chars hk12 hk2).mpr hmid⟩

/-- **Literal Cslib `Language Char` Equality Between Production NFA `Acceptor` and Cslib's `εNA`**:
`Acceptor.language c = ⊤ * Acceptor.language r.toEpsilonNA * ⊤`, establishing `IsRegular`
directly for the compiled production regex engine! -/
theorem compiled_nfa_acceptor_language_eq
    {src : String} {c : Jsonschema.Regex.Compiled} {nfa : Jsonschema.Regex.Nfa}
    {r : RegularExpression Char}
    (hcomp : Jsonschema.Regex.compile src = .ok c)
    (hnfa : c.nfa? = some nfa)
    (hc : patternToRegularExpression? c.pattern = some r) :
    Acceptor.language c =
      (⊤ : Language Char) * Acceptor.language r.toEpsilonNA * (⊤ : Language Char) := by
  ext cs
  rw [mem_compiledRegex_language, isMatch_nfa_iff_mem_unanchored_epsilonNA hcomp hnfa hc]
  simp [String.toList_ofList]

/-- Corollary: `Acceptor.language c` is `Cslib.Language.IsRegular` for every NFA-compiled
pure-regular pattern `c`. -/
theorem isRegular_compiled_nfa_acceptor
    {src : String} {c : Jsonschema.Regex.Compiled} {nfa : Jsonschema.Regex.Nfa}
    {r : RegularExpression Char}
    (hcomp : Jsonschema.Regex.compile src = .ok c)
    (hnfa : c.nfa? = some nfa)
    (hc : patternToRegularExpression? c.pattern = some r) :
    (Acceptor.language c).IsRegular := by
  rw [compiled_nfa_acceptor_language_eq hcomp hnfa hc, patternToEpsilonNA_language hc]
  exact isRegular_pureRegexMatches_unanchored hc

end JsonschemaInterop.CslibBridge
