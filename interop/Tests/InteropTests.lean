module

meta import Lean
public import JsonschemaInterop
public import Mathlib.Tactic.NormNum
import all JsonschemaInterop
import all JsonschemaInterop.Theory.DialectAgree
import all JsonschemaInterop.Theory.AnnotEquiv
import all JsonschemaInterop.Theory.FullAbstraction
import all JsonschemaInterop.Theory.MetaTheorems
import all JsonschemaInterop.Theory.MetaAdequacy
import all JsonschemaInterop.Theory.Theorems
import all JsonschemaInterop.Theory.Quotient
import all JsonschemaInterop.Theory.Sat
import all JsonschemaInterop.Mathlib
import all JsonschemaInterop.Cslib
import all JsonschemaInterop.Plausible
import all JsonschemaInterop.Plausible.Data
import all JsonschemaInterop.Plausible.FromSchema
import all JsonschemaInterop.Plausible.Schemas

/-!
# Interop Proof Tests & Axiom Audit (`Mathlib` + `Cslib` + `Plausible`)

Verifies at compile time that:
1. `JsonschemaInterop.Mathlib` provides diamond-free `BooleanAlgebra` (on `TotalSchemaQuot`,
   `Draft202012TotalQuot`, and `V1TotalQuot`), unconditional `BoundedOrder`, `OrderEmbedding`,
   `BoundedLatticeHom`, `@[simp]` bridge lemmas, `Decimal.toRat` + `Preorder Decimal`,
   `Fintype SimpleType`, `Finset` bridges, `Countable Schema`, and Cantor's incompleteness theorem
   (`not_exists_all_lub_totalSchemaQuot`, `not_completeLattice_extending_order`).
2. `JsonschemaInterop.CslibBridge` provides `HasWellFormed Value`, positive `LawfulCongruence`
   for BOTH `TotalSchema.Equiv` (Boolean contexts) AND `SchemaAnnotEquiv` (full 17-keyword
   dialect-preserving contexts including `unevaluatedProperties`), negative `LawfulCongruence` for
   raw `SchemaEquiv` under the exact same contexts, non-tautological unindexed operational
   `inPlaceOpLTS` / `guardedInPlaceLTS` (`Bounded`, `Terminating`, `Acyclic`, linked to `evalFuel`
   and finite-state converse), `Acceptor`, complete `Language.IsRegular` (including `type: "string"`,
   `oneOf`, `if`/`then`/`else`), and pure-regular `Regex.Pattern` compiled via Cslib's Thompson
   construction `RegularExpression.toEpsilonNA`.
3. `JsonschemaInterop.Plausible` (`PlausibleBridge`) provides diamond-free `Arbitrary`,
   `ArbitraryFueled`, `Shrinkable`, and `SampleableExt` instances across core types, recursive
   schemas, and guarded `Draft202012.ValidatesClosed` / `V1.ValidatesClosed` subtypes, plus formal
   soundness theorems for numeric grid bounds, regex synthesis, `fromSchema`, `fromV1Schema`,
   `fromCoreSchema`, and `fromSchemaJson`.
4. `#guard_msgs` pins `#print axioms` output on headline interop theorems, and a compile-time
   `Lean.collectAxioms` environment audit verifies **100%** of declarations across all
   `JsonschemaInterop.*` modules (including private declarations via `import all`) and
   `InteropTests` depend ONLY on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace InteropTests

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems
open JsonschemaInterop.Mathlib JsonschemaInterop.CslibBridge JsonschemaInterop.PlausibleBridge
open scoped JsonschemaInterop.CslibBridge
open Cslib Cslib.Automata Cslib.Logic Plausible

/-! ### 1. Mathlib `BooleanAlgebra`, `Draft202012TotalQuot`, `V1TotalQuot`, `Decimal.toRat`, `Fintype`, & Cantor Tests -/

def qInt : TotalSchemaQuot Registry.empty Draft202012.defaultCtx :=
  TotalSchemaQuot.ofGuarded (mkType .integer)

def qNum : TotalSchemaQuot Registry.empty Draft202012.defaultCtx :=
  TotalSchemaQuot.ofGuarded (mkType .number)

def qStr : TotalSchemaQuot Registry.empty Draft202012.defaultCtx :=
  TotalSchemaQuot.ofGuarded (mkType .string)

/-- Standard Mathlib `BooleanAlgebra` rewriting on `TotalSchemaQuot`:
`(qInt ⊓ qStr)ᶜ = qIntᶜ ⊔ qStrᶜ` using Mathlib's `compl_inf`. -/
theorem mathlib_compl_inf_example :
    (qInt ⊓ qStr)ᶜ = qIntᶜ ⊔ qStrᶜ :=
  compl_inf

/-- Standard Mathlib `symmDiff` (`∆`) equals JSON Schema binary `oneOf`. -/
theorem mathlib_symmDiff_example :
    symmDiff qInt qStr = TotalSchemaQuot.xor rfl qInt qStr :=
  symmDiff_eq_xor qInt qStr

/-- Standard Mathlib Heyting implication (`⇨`) equals JSON Schema `if`/`then`. -/
theorem mathlib_himp_example :
    qInt ⇨ qNum = TotalSchemaQuot.ite rfl qInt qNum ⊤ :=
  himp_eq_ite_top qInt qNum

/-- Strictly typed `Draft202012TotalQuot` supports Mathlib `BooleanAlgebra` directly! -/
def d2020Int : Draft202012TotalQuot :=
  Draft202012TotalQuot.mk (Draft202012TotalSchema.ofGuarded (draft202012% integer)
    (by simp [Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj, Schema.noRootId]))

def d2020Str : Draft202012TotalQuot :=
  Draft202012TotalQuot.mk (Draft202012TotalSchema.ofGuarded (draft202012% string)
    (by simp [Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj, Schema.noRootId]))

theorem mathlib_draft202012_deMorgan :
    (d2020Int ⊔ d2020Str)ᶜ = d2020Intᶜ ⊓ d2020Strᶜ :=
  compl_sup

/-- Strictly typed `V1TotalQuot` supports Mathlib `BooleanAlgebra` directly! -/
def v1Int : V1TotalQuot :=
  V1TotalQuot.mk (V1TotalSchema.ofGuarded (v1% integer)
    (by simp [V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj, Schema.noRootId]))

theorem mathlib_v1_double_compl :
    v1Intᶜᶜ = v1Int :=
  compl_compl v1Int

/-- `OrderEmbedding` preserves order: `⊥ < ⊤` on `Draft202012.SchemaQuot`. -/
theorem mathlib_dialect_boundedOrder :
    (⊥ : Draft202012.SchemaQuot) < (⊤ : Draft202012.SchemaQuot) :=
  bot_lt_top

/-- `Decimal.toRat` + `norm_num`: `1.00` and `1` have the same rational value, so they validate
identically under ANY JSON Schema `s`. -/
theorem mathlib_decimal_toRat_eq (s : Schema) :
    ValidatesClosed Specification.draft202012 s (.num (Decimal.mk 100 2)) ↔
    ValidatesClosed Specification.draft202012 s (.num (Decimal.ofInt 1)) :=
  validatesClosed_of_toRat_eq Specification.draft202012 s (by
    simp only [Decimal.toRat, Decimal.ofInt]
    norm_num)

/-- `Decimal.isMultipleOf_iff_toRat`: `6` is a multiple of `1.5` proved directly via `ℚ` + `norm_num`. -/
theorem mathlib_multipleOf_6_1_5 :
    (Decimal.ofInt 6).isMultipleOf (Decimal.mk 15 1) :=
  (Decimal.isMultipleOf_iff_toRat _ _).mpr ⟨4, by
    simp only [Decimal.toRat, Decimal.ofInt]
    norm_num⟩

/-- `Preorder Decimal` + `Decimal.toRat_normalize` smoke check. -/
theorem mathlib_decimal_preorder_example :
    Decimal.mk 15 1 < Decimal.ofNat 2 := by
  change (Decimal.mk 15 1).lt (Decimal.ofNat 2)
  rw [Decimal.lt_iff_toRat_lt]
  simp only [Decimal.toRat, Decimal.ofNat]
  norm_num

/-- `Fintype SimpleType` cardinality = 7. -/
theorem mathlib_simpleType_card : Fintype.card SimpleType = 7 :=
  card_simpleType

/-- `Finset` quotient equality: duplicate/reordered `type` arrays are literally equal in `SchemaQuot`. -/
theorem mathlib_type_finset_eq :
    SchemaQuot.mk (spec := Specification.draft202012) (mkTypes [.string, .integer]) =
    SchemaQuot.mk (mkTypes [.integer, .string, .string]) :=
  mkTypes_quot_eq_of_toFinset_eq Specification.draft202012 (by decide)

/-- Cantor incompleteness instantiated on Draft 2020-12: no `CompleteLattice` extends the semantic
subsumption order on `TotalSchemaQuot`. -/
theorem mathlib_draft202012_no_completeLattice
    (cl : CompleteLattice (TotalSchemaQuot Registry.empty (closedCtx Specification.draft202012))) :
    cl.toPartialOrder ≠ (inferInstance : PartialOrder _) :=
  not_completeLattice_extending_order Specification.draft202012 rfl cl

/-! ### 1b. Computable Mathlib `BooleanAlgebra` (`DecidableLE` & `DecidableEq`) on `DecidableSchemaQuot` & SAT Decider Tests -/

section DecidableSublatticeTests

open Jsonschema.Decide

private def qDecMult6Int : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (.obj { «type» := some [.integer], multipleOf := some (Decimal.ofInt 6) })

private def qDecMult3Num : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (.obj { «type» := some [.number], multipleOf := some (Decimal.ofInt 3) })

private def qDecInt : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (mkType .integer)

private def qDecStr : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (mkType .string)

private def qDecIfThenElse : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (.obj {
    «if» := some (.obj { «type» := some [.integer] })
    «then» := some (.obj { minimum := some (Decimal.ofInt 0) })
    «else» := some (.obj { «type» := some [.string] })
  })

private def qDecEquivRhs : DecidableSchemaQuot Specification.draft202012 :=
  DecidableSchemaQuot.ofSchema (.obj {
    anyOf := some [
      .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 0) },
      .obj { «type» := some [.string] }
    ]
  })

-- Live computable `DecidableLE` & `DecidableEq` directly on the Mathlib `BooleanAlgebra` quotient!
#guard decide (qDecMult6Int ≤ qDecMult3Num) == true
#guard decide (qDecMult3Num ≤ qDecMult6Int) == false
#guard decide (qDecIfThenElse = qDecEquivRhs) == true
#guard decide ((qDecInt ⊓ qDecStr)ᶜ = qDecIntᶜ ⊔ qDecStrᶜ) == true
#guard decide (qDecMult6Int ⇨ qDecMult3Num = ⊤) == true

-- Executable SAT, witness generation, and counterexample checks across the 28-keyword fragment
private def satWitnessValid (s : Schema) : Bool :=
  match decideSat s with
  | .sat w => (lowerSchema s).eval w
  | .unsat => false

private def isUnsat (s : Schema) : Bool :=
  match decideSat s with
  | .unsat => true
  | .sat _ => false

private def counterexampleValid (s1 s2 : Schema) : Bool :=
  match findSubsumptionCounterexample s1 s2 with
  | some w => (lowerSchema s1).eval w && !(lowerSchema s2).eval w
  | none => false

#guard satWitnessValid (.obj {
  «type» := some [.number], exclusiveMinimum := some (Decimal.ofInt 1),
  exclusiveMaximum := some (Decimal.ofInt 2), multipleOf := some ⟨5, 1⟩ })
#guard isUnsat (.obj {
  «type» := some [.integer], exclusiveMinimum := some (Decimal.ofInt 1),
  exclusiveMaximum := some (Decimal.ofInt 2) })
#guard satWitnessValid (.obj {
  «type» := some [.string], minLength := some 2, maxLength := some 2,
  «not» := some (.obj { «const» := some (.str "aa") }) })
#guard isUnsat (.obj { «type» := some [.string], minLength := some 5, maxLength := some 3 })
#guard satWitnessValid (.obj {
  «type» := some [.array],
  prefixItems := some [.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 10) }],
  items := some (.obj { «type» := some [.boolean] }), minItems := some 3, maxItems := some 4 })
#guard isUnsat (.obj {
  «type» := some [.array],
  prefixItems := some [.obj { «type» := some [.string] }],
  items := some (.bool false), minItems := some 2 })
#guard satWitnessValid (.obj {
  «type» := some [.object],
  properties := some [
    ("a", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }),
    ("b", .obj { «type» := some [.string], minLength := some 1 })],
  required := some ["a"], dependentRequired := some [("a", ["b"])],
  additionalProperties := some (.bool false) })
#guard isUnsat (.obj {
  «type» := some [.object],
  properties := some [("a", .obj { «type» := some [.integer] })], required := some ["a"],
  dependentSchemas := some [("a", .obj { properties := some [("a", .obj { «type» := some [.string] })] })] })
#guard satWitnessValid (.obj {
  oneOf := some [
    .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 10) },
    .obj { «type» := some [.integer], maximum := some (Decimal.ofInt 20) }] })
#guard counterexampleValid
  (.obj { «type» := some [.number], multipleOf := some (Decimal.ofInt 3) })
  (.obj { «type» := some [.integer], multipleOf := some (Decimal.ofInt 6) })

end DecidableSublatticeTests

/-! ### 1c. Official Meta-Schema Adequacy, Self-Validation & Dialect Separation (`Set Value`) -/

theorem mathlib_d2020_meta_self :
    Referencing.Metaschemas.draft202012SchemaTyped.toValue ∈
      validatesSetIn Registry.standardMetaschemas draft202012MetaCtx
        Referencing.Metaschemas.draft202012SchemaTyped.toCore :=
  draft202012_metaschema_self_mem_validatesSetIn

theorem mathlib_v1_meta_self :
    Referencing.Metaschemas.v1SchemaTyped.toValue ∈
      validatesSetIn Registry.standardMetaschemas v1MetaCtx
        Referencing.Metaschemas.v1SchemaTyped.toCore :=
  v1_metaschema_self_mem_validatesSetIn

/-! ### 2. Cslib `HasWellFormed`, Positive & Negative `LawfulCongruence`, Operational `LTS`, & `IsRegular` Tests -/

/-- Cslib `v✓` notation for well-formed JSON values. -/
theorem cslib_value_wf_example :
    (Value.obj [("a", .num (Decimal.ofInt 1))])✓ := by
  change (Value.obj [("a", .num (Decimal.ofInt 1))]).WellFormed
  rw [Value.wellFormed_obj_iff]
  refine ⟨by simp [Value.UniqueKeys], fun kv hk => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  subst hk; simp [Value.WellFormed]

/-- Positive `LawfulCongruence` & `LogicalEquivalence` for Boolean contexts on `TotalSchema`. -/
example : LawfulCongruence (TotalSchema.Equiv (reg := Registry.empty) (ctx := Draft202012.defaultCtx)) :=
  inferInstance

example : LogicalEquivalence (Judgement := SchemaJudgement Registry.empty Draft202012.defaultCtx)
    (SchemaValidationTag Registry.empty Draft202012.defaultCtx)
    (TotalSchema.Equiv (reg := Registry.empty) (ctx := Draft202012.defaultCtx)) :=
  inferInstance

/-- **Positive** `LawfulCongruence` for `SchemaAnnotEquiv` under full 17-keyword contexts
(including `unevaluatedProperties` and `unevaluatedItems`)! -/
example : LawfulCongruence (SchemaAnnotEquiv Specification.draft202012) :=
  inferInstance

/-- **Negative** `LawfulCongruence` for raw `SchemaEquiv` under the EXACT same full 17-keyword
contexts! -/
theorem cslib_non_congruence_check :
    IsEmpty (LawfulCongruence (SchemaEquiv Specification.draft202012)) :=
  not_lawfulCongruence_schemaEquiv

/-- **Positive** `LawfulCongruence` for `LocalExactObsEquiv` — strictly coarser than
`SchemaAnnotEquiv`, and provably the **unique coarsest** `LawfulCongruence` refining validity! -/
example : LawfulCongruence (LocalExactObsEquiv Specification.draft202012) :=
  inferInstance

/-- Concrete `GuardedInvariant` gives an unindexed operational `guardedInPlaceLTS` that is
automatically `Bounded`, `Terminating`, and `Acyclic`! -/
def trivialInvariant : GuardedInvariant Registry.empty 1 where
  inv _ s := s = mkType .integer
  closed _ s hs := by
    subst hs
    simp [InPlaceStep, mkType]

example : (guardedInPlaceLTS Registry.empty 1 trivialInvariant).Bounded := inferInstance
example : (guardedInPlaceLTS Registry.empty 1 trivialInvariant).Terminating := inferInstance
example : (guardedInPlaceLTS Registry.empty 1 trivialInvariant).Acyclic := inferInstance

/-- Both official JSON Schema meta-schemas (Draft 2020-12 & v1) are automatically Cslib
`LTS.Bounded`, `LTS.Terminating`, and `LTS.Acyclic`! -/
example : draft202012MetaOpLTS.Bounded := inferInstance
example : draft202012MetaOpLTS.Terminating := inferInstance
example : draft202012MetaOpLTS.Acyclic := inferInstance
example : v1MetaOpLTS.Bounded := inferInstance
example : v1MetaOpLTS.Terminating := inferInstance
example : v1MetaOpLTS.Acyclic := inferInstance

/-- **Cslib Regular Language Theorem on a Composite JSON Schema** using `type: "string"`,
`minLength`, `maxLength`, `oneOf`, `if`/`then`/`else`, and `not`! -/
theorem cslib_username_constraints_regular :
    (stringLanguage Specification.draft202012
      (mkAllOf [mkType .string, mkMinLength 3, mkMaxLength 10, mkNot (mkConst (.str "admin"))])).IsRegular := by
  have h0 : ∀ cs : List Char,
      Terminates Registry.empty (closedCtx Specification.draft202012) (mkType .string) (.str (String.ofList cs)) :=
    fun _ => Terminates.of_guarded (by jsonschema_wf)
  have h1 : ∀ cs : List Char,
      Terminates Registry.empty (closedCtx Specification.draft202012) (mkMinLength 3) (.str (String.ofList cs)) :=
    fun _ => Terminates.of_guarded (by jsonschema_wf)
  have h2 : ∀ cs : List Char,
      Terminates Registry.empty (closedCtx Specification.draft202012) (mkMaxLength 10) (.str (String.ofList cs)) :=
    fun _ => Terminates.of_guarded (by jsonschema_wf)
  have h3c : ∀ cs : List Char,
      Terminates Registry.empty (closedCtx Specification.draft202012) (mkConst (.str "admin")) (.str (String.ofList cs)) :=
    fun _ => Terminates.of_guarded (by jsonschema_wf)
  have h3 : ∀ cs : List Char,
      Terminates Registry.empty (closedCtx Specification.draft202012) (mkNot (mkConst (.str "admin"))) (.str (String.ofList cs)) :=
    fun cs => terminates_mkNot Registry.empty (closedCtx Specification.draft202012) rfl rfl (h3c cs)
  apply isRegular_stringLanguage_allOf rfl
  · intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> rfl
  · intro s hs cs; simp at hs; rcases hs with rfl | rfl | rfl | rfl
    · exact h0 cs
    · exact h1 cs
    · exact h2 cs
    · exact h3 cs
  · intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl
    · exact isRegular_stringLanguage_type_string Specification.draft202012
    · exact isRegular_stringLanguage_minLength Specification.draft202012 3
    · exact isRegular_stringLanguage_maxLength Specification.draft202012 10
    · exact isRegular_stringLanguage_not rfl rfl h3c
        (isRegular_stringLanguage_const_str Specification.draft202012 "admin")

/-- `oneOf` & `if`/`then`/`else` regular-language closure smoke tests! -/
theorem cslib_oneOf_regular :
    (stringLanguage Specification.draft202012
      (mkOneOf [mkMinLength 5, mkConst (.str "hi")])).IsRegular := by
  apply isRegular_stringLanguage_oneOf rfl
  · intro s hs; simp at hs; rcases hs with rfl | rfl <;> rfl
  · intro s hs _; simp at hs; rcases hs with rfl | rfl <;> exact Terminates.of_guarded (by jsonschema_wf)
  · intro s hs; simp at hs; rcases hs with rfl | rfl
    · exact isRegular_stringLanguage_minLength Specification.draft202012 5
    · exact isRegular_stringLanguage_const_str Specification.draft202012 "hi"

theorem cslib_ifThenElse_regular :
    (stringLanguage Specification.draft202012
      (mkIfThenElse (mkMinLength 4) (mkMaxLength 8) (mkConst (.str "ok")))).IsRegular :=
  isRegular_stringLanguage_ifThenElse rfl rfl rfl rfl
    (fun _ => Terminates.of_guarded (by jsonschema_wf))
    (fun _ => Terminates.of_guarded (by jsonschema_wf))
    (fun _ => Terminates.of_guarded (by jsonschema_wf))
    (isRegular_stringLanguage_minLength Specification.draft202012 4)
    (isRegular_stringLanguage_maxLength Specification.draft202012 8)
    (isRegular_stringLanguage_const_str Specification.draft202012 "ok")

/-- **Pure-Regular `Jsonschema.Regex.Pattern` → Cslib `εNA.FinAcc` Thompson Construction Test**:
The pattern `(a|b)+c` compiles directly to a Mathlib/Cslib `RegularExpression Char`, whose
Cslib Thompson `εNA.FinAcc` accepts the exact `pureRegexLanguage` and proves `IsRegular` (both
anchored and ECMA-262 unanchored substring match)! -/
def samplePureRegex : Jsonschema.Regex.Pattern :=
  .seq [.repeat (.alt (.char 'a') (.char 'b')) 1 none true, .char 'c']

theorem cslib_pureRegex_isRegular :
    (pureRegexLanguage samplePureRegex).IsRegular :=
  isRegular_pureRegexMatches
    (r := ((RegularExpression.char 'a' + RegularExpression.char 'b') *
           (RegularExpression.char 'a' + RegularExpression.char 'b').star) *
          (RegularExpression.char 'c' * 1))
    (by simp [samplePureRegex, patternToRegularExpression?, patternListToRegularExpression?, repeatRegex])

theorem cslib_pureRegex_unanchored_isRegular :
    ((⊤ : Language Char) * pureRegexLanguage samplePureRegex * (⊤ : Language Char)).IsRegular :=
  isRegular_pureRegexMatches_unanchored
    (r := ((RegularExpression.char 'a' + RegularExpression.char 'b') *
           (RegularExpression.char 'a' + RegularExpression.char 'b').star) *
          (RegularExpression.char 'c' * 1))
    (by simp [samplePureRegex, patternToRegularExpression?, patternListToRegularExpression?, repeatRegex])

/-- Real-world character-class pattern `\d{1,3}` (`[0-9]{1,3}`) compiles directly to Mathlib
`RegularExpression Char` and Cslib `εNA.FinAcc`, agreeing identically with `Jsonschema.Regex.matchStep`! -/
def digits1to3Pattern : Jsonschema.Regex.Pattern :=
  .repeat (.charClass false [.digit false]) 1 (some 3) true

theorem cslib_digits1to3_matchStep_iff_epsilonNA (s : String)
    (hsize : s.toList.length < Jsonschema.Regex.maxBacktrackStates) :
    (∃ start ≤ s.toList.length,
      !(Jsonschema.Regex.matchStep s.toList.toArray
          (pureRegexFuel digits1to3Pattern s.toList.length)
          digits1to3Pattern { pos := start, captures := #[] }).isEmpty) ↔
      s.toList ∈ (⊤ : Language Char) *
        Acceptor.language (repeatRegex (charRangeRegex '0'.toNat 10 + 0) 1 (some 3)).toEpsilonNA *
        (⊤ : Language Char) :=
  matchStep_unanchored_iff_mem_unanchored_language
    (p := digits1to3Pattern)
    (r := repeatRegex (charRangeRegex '0'.toNat 10 + 0) 1 (some 3))
    (by simp [digits1to3Pattern, patternToRegularExpression?, charAtomsToRegularExpression?])
    s hsize _ (Nat.le_refl _)

/-- Production Thompson NFA (`runNfa`) on `\d{1,3}` agrees with Cslib's `εNA` on EVERY string `s`
(with zero string-length bound)! -/
theorem cslib_digits1to3_runNfa_iff_epsilonNA
    {nfa : Jsonschema.Regex.Nfa}
    (hnfa : Jsonschema.Regex.compileNfa digits1to3Pattern
      (Jsonschema.Regex.mustStartAtZero digits1to3Pattern) = some nfa)
    (s : String) :
    Jsonschema.Regex.runNfa nfa s = true ↔
      s.toList ∈ (⊤ : Language Char) *
        Acceptor.language (repeatRegex (charRangeRegex '0'.toNat 10 + 0) 1 (some 3)).toEpsilonNA *
        (⊤ : Language Char) :=
  runNfa_iff_mem_unanchored_epsilonNA hnfa
    (by simp [digits1to3Pattern, patternToRegularExpression?, charAtomsToRegularExpression?]) s

/-! ### 3. Plausible Bridge Typeclass Synthesis & Soundness Smoke Tests -/

/-- Check diamond-free `Arbitrary` / `Shrinkable` synthesis across all core data and schema types. -/
example : Arbitrary Decimal := inferInstance
example : Shrinkable Decimal := inferInstance
example : Arbitrary PosDecimal := inferInstance
example : Shrinkable PosDecimal := inferInstance
example : Arbitrary SimpleType := inferInstance
example : Shrinkable SimpleType := inferInstance
example : Arbitrary TypeConstraint := inferInstance
example : Shrinkable TypeConstraint := inferInstance
example : Arbitrary UniqueStrings := inferInstance
example : Shrinkable UniqueStrings := inferInstance
example : Arbitrary RegexPattern := inferInstance
example : Shrinkable RegexPattern := inferInstance
example : Arbitrary JsonPointer := inferInstance
example : Shrinkable JsonPointer := inferInstance
example : Arbitrary UriRef := inferInstance
example : Shrinkable UriRef := inferInstance
example : Arbitrary Url.RFC3986.Reference := inferInstance
example : Shrinkable Url.RFC3986.Reference := inferInstance
example : Arbitrary Draft202012Id := inferInstance
example : Arbitrary Draft202012Anchor := inferInstance
example : Arbitrary V1Id := inferInstance
example : Arbitrary V1SchemaUri := inferInstance
example : Arbitrary V1Anchor := inferInstance
example : Arbitrary V1DynamicRef := inferInstance
example : Arbitrary Value := inferInstance
example : Shrinkable Value := inferInstance
example : Arbitrary Draft202012.Schema := inferInstance
example : Shrinkable Draft202012.Schema := inferInstance
example : Arbitrary V1.Schema := inferInstance
example : Shrinkable V1.Schema := inferInstance
example : Arbitrary Schema := inferInstance
example : Shrinkable Schema := inferInstance

/-- Check `SampleableExt` & `Shrinkable` synthesis for guarded `Draft202012.ValidatesClosed` and
`V1.ValidatesClosed` subtypes (no manual cast needed!). -/
def sampleGuarded2020 : Draft202012.Schema := schema% integer { ≥ 0 }
instance : HasGuarded Registry.empty Draft202012.defaultCtx sampleGuarded2020.toCore := ⟨by jsonschema_wf⟩
example : SampleableExt { v : Value // Draft202012.ValidatesClosed sampleGuarded2020 v } := inferInstance
example : Shrinkable { v : Value // Draft202012.ValidatesClosed sampleGuarded2020 v } := inferInstance

def sampleGuardedV1 : V1.Schema := schema% string { minLength 1 }
instance : HasGuarded Registry.empty V1.defaultCtx sampleGuardedV1.toCore := ⟨by jsonschema_wf⟩
example : SampleableExt { v : Value // V1.ValidatesClosed sampleGuardedV1 v } := inferInstance
example : Shrinkable { v : Value // V1.ValidatesClosed sampleGuardedV1 v } := inferInstance

/-- Soundness instantiation: every `Value` in the support of `fromSchema` satisfies `Spec.Validates`. -/
theorem plausible_fromSchema_sound_example (s : Draft202012.Schema) (v : Value)
    (h : GenProduces (fromSchema s) v) :
    let val := Draft202012.validator s
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  fromSchema_sound s Draft202012.defaultRegistry 16 v h

/-- Soundness instantiation on `V1.Schema`: every `Value` in the support of `fromV1Schema` satisfies `Spec.Validates`. -/
theorem plausible_fromV1Schema_sound_example (s : V1.Schema) (v : Value)
    (h : GenProduces (fromV1Schema s) v) :
    let val := V1.validator s
    Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  fromV1Schema_sound s V1.defaultRegistry 16 v h

/-- Unfiltered constructive soundness instantiation on `genForSimpleType`. -/
theorem plausible_genForSimpleType_int_example (v : Value)
    (h : GenProduces (genForSimpleType .integer) v) :
    SimpleType.integer.matchesProp v :=
  genForSimpleType_sound .integer v h

/-! ### 4. Headline `#guard_msgs` Axiom Pins & Whole-Library Interop Environment Audit -/

/--
info: 'JsonschemaInterop.Mathlib.totalSchemaQuotExtensionHom_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.Mathlib.totalSchemaQuotExtensionHom_injective

/--
info: 'JsonschemaInterop.Mathlib.not_completeLattice_extending_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.Mathlib.not_completeLattice_extending_order

/--
info: 'JsonschemaInterop.Mathlib.validatesClosed_of_toRat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.Mathlib.validatesClosed_of_toRat_eq

/--
info: 'JsonschemaInterop.CslibBridge.instLawfulCongruenceSchemaAnnotEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.instLawfulCongruenceSchemaAnnotEquiv

/--
info: 'JsonschemaInterop.CslibBridge.not_lawfulCongruence_schemaEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.not_lawfulCongruence_schemaEquiv

/--
info: 'JsonschemaInterop.CslibBridge.guardedInvariant_evalFuel_and_opLTS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.guardedInvariant_evalFuel_and_opLTS

/--
info: 'JsonschemaInterop.CslibBridge.matchStep_unanchored_iff_mem_unanchored_language' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.matchStep_unanchored_iff_mem_unanchored_language

/--
info: 'JsonschemaInterop.PlausibleBridge.fromSchema_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.PlausibleBridge.fromSchema_sound

/--
info: 'JsonschemaInterop.PlausibleBridge.fromV1Schema_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.PlausibleBridge.fromV1Schema_sound

/--
info: 'JsonschemaInterop.PlausibleBridge.genForSimpleType_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.PlausibleBridge.genForSimpleType_sound

/--
info: 'JsonschemaInterop.Mathlib.instDecidableLEDecidableSchemaQuot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.Mathlib.instDecidableLEDecidableSchemaQuot

/--
info: 'JsonschemaInterop.Mathlib.decidableSchemaQuotExtensionHom_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.Mathlib.decidableSchemaQuotExtensionHom_injective

/--
info: 'JsonschemaInterop.CslibBridge.compiled_nfa_acceptor_language_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.compiled_nfa_acceptor_language_eq

/--
info: 'JsonschemaInterop.CslibBridge.localExactObsEquiv_coarsest_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.localExactObsEquiv_coarsest_congruence

/--
info: 'JsonschemaInterop.CslibBridge.draft202012_cslib_strictness_hierarchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.draft202012_cslib_strictness_hierarchy

/--
info: 'JsonschemaInterop.CslibBridge.draft202012_metaschema_opLTS_bounded_le_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.draft202012_metaschema_opLTS_bounded_le_5

/--
info: 'JsonschemaInterop.CslibBridge.v1_metaschema_opLTS_bounded_le_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JsonschemaInterop.CslibBridge.v1_metaschema_opLTS_bounded_le_4

/--
info: 'Jsonschema.Theorems.TotalSchemaQuot.compl_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Theorems.TotalSchemaQuot.compl_inf

/--
info: 'Jsonschema.Theorems.AnnotSchemaQuot.congr_ctx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Theorems.AnnotSchemaQuot.congr_ctx

/--
info: 'Jsonschema.Spec.draft202012_iff_v1_recursive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_iff_v1_recursive

/--
info: 'Jsonschema.Spec.localExactObsEquiv_iff_unrestrictedCtxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.localExactObsEquiv_iff_unrestrictedCtxEquiv

/--
info: 'Jsonschema.Spec.localObsEquiv_iff_stdCtxEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.localObsEquiv_iff_stdCtxEquiv

/--
info: 'Jsonschema.Decide.decideSat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Decide.decideSat_iff

/--
info: 'Jsonschema.Decide.decideSubsumes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Decide.decideSubsumes_iff

/--
info: 'Jsonschema.Decide.decideEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Decide.decideEquiv_iff

/--
info: 'Jsonschema.Spec.draft202012_typed_ast_adequate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_typed_ast_adequate

/--
info: 'Jsonschema.Spec.draft202012_metaschema_self_validates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_metaschema_self_validates

/--
info: 'Jsonschema.Spec.draft202012_all_vocab_metaschemas_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_all_vocab_metaschemas_validate

/--
info: 'Jsonschema.Spec.v1_typed_ast_adequate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.v1_typed_ast_adequate

/--
info: 'Jsonschema.Spec.v1_metaschema_self_validates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.v1_metaschema_self_validates

/--
info: 'Jsonschema.Spec.draft202012_vs_v1_ref_dynamicAnchor_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_vs_v1_ref_dynamicAnchor_separation

/--
info: 'Jsonschema.Spec.draft202012_vs_v1_dynamicRef_bookend_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_vs_v1_dynamicRef_bookend_separation

/--
info: 'Jsonschema.Spec.draft202012_vs_v1_vocabulary_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Jsonschema.Spec.draft202012_vs_v1_vocabulary_separation

-- Exhaustive compile-time environment audit: inspects EVERY declaration (public and private)
-- across ALL `JsonschemaInterop.*` modules AND `InteropTests` itself using
-- `Lean.CollectAxioms.collect`, verifying only standard Lean axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) are ever used and zero custom axioms, `unsafe`, `@[extern]`, or
-- `@[implemented_by]` escapes exist.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isAutoCtorIdx (n : Name) : Bool :=
    match n with
    | .str (.str ind "ctorIdx") "_impl" =>
        match env.find? ind with | some (.inductInfo _) => true | _ => false
    | .str ind "ctorIdx" =>
        match env.find? ind with | some (.inductInfo _) => true | _ => false
    | _ => false
  let mut auditedMods : Nat := 0
  let mut auditedDecls : Nat := 0
  let mut allDecls : Array Name := #[]
  let mut failures : Array String := #[]
  let checkDeclMeta (declName : Name) (cinfo : ConstantInfo) : Array String :=
    let errs : Array String := #[]
    let errs := if cinfo matches .axiomInfo _ then errs.push s!"custom declaration of axiom kind: {declName}" else errs
    let errs := if cinfo.isUnsafe && !isAutoCtorIdx declName then errs.push s!"unexpected non-safe declaration: {declName}" else errs
    let errs := if Lean.isExtern env declName then errs.push s!"unexpected external FFI declaration: {declName}" else errs
    match Lean.Compiler.getImplementedBy? env declName with
    | some impl =>
      if !(isAutoCtorIdx declName && isAutoCtorIdx impl) then
        errs.push s!"unexpected implementation override: {declName} -> {impl}"
      else errs
    | none => errs
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if modName == `JsonschemaInterop || (`JsonschemaInterop).isPrefixOf modName then
      auditedMods := auditedMods + 1
      for declName in env.header.moduleData[i]!.constNames do
        if let some cinfo := env.find? declName then
          auditedDecls := auditedDecls + 1
          allDecls := allDecls.push declName
          failures := failures ++ checkDeclMeta declName cinfo
  for (declName, cinfo) in env.constants.map₂ do
    auditedDecls := auditedDecls + 1
    allDecls := allDecls.push declName
    failures := failures ++ checkDeclMeta declName cinfo
  -- Shared-visited transitive axiom traversal over 100% of audited declarations (O(V+E))
  let envAll := env.setExporting false
  let mut visited : NameSet := {}
  let mut usedAxioms : NameSet := {}
  let mut work : Array Name := allDecls
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if !visited.contains n then
      visited := visited.insert n
      let pushConsts (e : Expr) (w : Array Name) : Array Name :=
        e.getUsedConstants.foldl (fun acc c => if visited.contains c then acc else acc.push c) w
      match envAll.find? n with
      | some (.axiomInfo _) =>
        let r ← Lean.collectAxiomsCore n (localOnly := true)
        for ax in r.axioms do
          usedAxioms := usedAxioms.insert ax
      | some (.defnInfo v) =>
        work := pushConsts v.type (pushConsts v.value work)
      | some (.thmInfo v) =>
        work := pushConsts v.type (pushConsts v.value work)
      | some (.opaqueInfo v) =>
        work := pushConsts v.type (pushConsts v.value work)
      | some (.quotInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.inductInfo _) =>
        pure ()
      | none => pure ()
  let extraAll := usedAxioms.toArray.filter (!allowed.contains ·)
  if !extraAll.isEmpty then
    for declName in allDecls do
      let axs := (← Lean.collectAxiomsCore declName).axioms
      let extra := axs.filter (!allowed.contains ·)
      if !extra.isEmpty then
        failures := failures.push s!"{declName} uses non-standard axioms: {extra.toList}"
  if auditedMods < 15 || auditedDecls < 6000 then
    throwError m!"whole-library interop audit covered unexpectedly few targets: {auditedMods} modules, {auditedDecls} declarations"
  if !failures.isEmpty then
    throwError m!"whole-library interop audit failed with {failures.size} issue(s):\n{"\n".intercalate (failures[:25].toArray.toList)}"

end InteropTests
