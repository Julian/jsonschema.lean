import Jsonschema

/-!
# Formal Proof Tests, Guardedness Tactic, Recursive Fallback & Axiom Audit

This file is compiled as a Lean 4 library target (`lake build ProofTests`) so CI verifies
at compile time that:
1. The `jsonschema_wf` tactic automatically discharges termination (`Guarded`) for realistic
   self-contained schemas, powering `decValidates`, `validateCertified`, and `parseValidated`.
2. For recursive schemas (both automatic singleton `#` / mutually-recursive `#/$defs` via
   `jsonschema_wf` and custom registries via manual `GuardedInvariant` proofs), users obtain
   total, proof-carrying validation via `evalGuarded` / `validateCertified`!
3. Users can state and prove concrete schema equivalence & optimization theorems
   (`"instance valid under schema A iff valid under simplified schema B"`), including
   algebraic laws (De Morgan, double negation) and invariances (numeric representation
   `1 == 1.00`, JSON object key-order permutation).
4. `#print axioms` confirms all core master theorems depend ONLY on standard Lean 4 axioms
   (`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx` or extra axioms.
-/

namespace ProofTests

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems

/-! ### 1. Automatic Guardedness (`jsonschema_wf`) & Proof-Carrying Validation -/

def userProfileSchema : Schema :=
  .obj {
    «type» := some [.object]
    properties := some [
      ("name", .obj { «type» := some [.string], minLength := some 1 }),
      ("age", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 0), maximum := some (Decimal.ofInt 150) }),
      ("tags", .obj { «type» := some [.array], uniqueItems := some true, items := some (.obj { «type» := some [.string] }) })
    ]
    required := some ["name", "age"]
    additionalProperties := some (.bool false)
  }

def draft202012Ctx : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := ""
    schemaPointer := JsonPointer.empty
    spec := Specification.draft202012
    dynamicScope := DynamicScope.singleton "" Specification.draft202012 }

/-- `jsonschema_wf` automatically proves `userProfileSchema` has no unguarded cycles. -/
def userProfileGuarded : Guarded Registry.empty draft202012Ctx userProfileSchema := by
  jsonschema_wf

def aliceVal : Value :=
  .obj [
    ("name", .str "Alice"),
    ("age", .num (Decimal.ofInt 30)),
    ("tags", .arr [.str "lean", .str "verified"])
  ]

def badAgeVal : Value :=
  .obj [
    ("name", .str "Bob"),
    ("age", .num (Decimal.ofInt (-5)))
  ]

private theorem userProfileSchema_noSub : noSubVocabSwitch userProfileSchema = true := by
  simp only [userProfileSchema, noSubVocabSwitch, noVocabSwitch_obj_unfold, noVocabSwitch_bool, optBool,
    List.all_cons, List.all_nil, Bool.and_true]
  rfl

private theorem evalFastNoAnnot_bool (vocabs : Vocabularies) (b : Bool) (v : Value) :
    evalFastNoAnnot vocabs (.bool b) v = b := by
  rw [evalFastNoAnnot.eq_def]

/-- Formal kernel-checked proof that `aliceVal` satisfies `userProfileSchema` under Draft 2020-12. -/
theorem alice_valid : ValidatesClosed Specification.draft202012 userProfileSchema aliceVal := by
  rw [← evalFastNoAnnot_iff_validatesClosed Specification.draft202012 userProfileSchema aliceVal
        (by decide) userProfileSchema_noSub]
  have hneq : (Value.str "lean").eqvB (Value.str "verified") = false := by
    rw [Value.eqvB]; decide
  simp [userProfileSchema, aliceVal, evalFastNoAnnot_obj_unfold, evalFastNoAnnot_bool,
    evalValidationFast, optBool, checkTypeB, SimpleType.matchesB, Value.lookupField,
    Value.allUnique, hneq, Specification.draft202012,
    Decimal.bleFast, Decimal.isIntegerB, Decimal.ofInt]
  decide

/-- Formal kernel-checked refutation that `badAgeVal` (age = -5) fails `userProfileSchema`. -/
theorem badAge_invalid : ¬ValidatesClosed Specification.draft202012 userProfileSchema badAgeVal := by
  rw [← evalFastNoAnnot_iff_validatesClosed Specification.draft202012 userProfileSchema badAgeVal
        (by decide) userProfileSchema_noSub]
  simp only [userProfileSchema, badAgeVal, evalFastNoAnnot_obj_unfold, evalFastNoAnnot_bool,
    evalValidationFast, optBool, checkTypeB, SimpleType.matchesB, Value.lookupField,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil]
  decide

/-- Runtime `Decidable` instance backed by `jsonschema_wf` (`decValidatesClosed`). -/
def decUserProfile (v : Value) : Decidable (ValidatesClosed Specification.draft202012 userProfileSchema v) :=
  decValidatesClosed Specification.draft202012 userProfileSchema v

/-- Refined dependent subtype `{ v : Value // Validates ... }` produced by `parseValidated`
using the `jsonschema_wf` default tactic. -/
def certifiedAlice : Except (List ValidationError) (ValidatedInstance Registry.empty draft202012Ctx userProfileSchema) :=
  parseValidated Registry.empty draft202012Ctx userProfileSchema aliceVal

#guard (match decUserProfile aliceVal with | isTrue _ => true | isFalse _ => false)
#guard (match decUserProfile badAgeVal with | isTrue _ => false | isFalse _ => true)
#guard (match certifiedAlice with | .ok vi => vi.val == aliceVal | .error _ => false)
#guard (match parseValidated Registry.empty draft202012Ctx userProfileSchema badAgeVal with
        | .error errs => !errs.isEmpty
        | .ok _ => false)

/-! ### 2. Manual `GuardedInvariant` Proof Fallback for a Recursive `$ref` Schema -/

/--
A genuinely recursive JSON Schema for non-empty linked lists of integers:
```json
{
  "type": "object",
  "properties": {
    "head": { "type": "integer" },
    "tail": { "$ref": "#" }
  },
  "required": ["head"],
  "additionalProperties": false
}
```
Notice `tail` contains a cyclic `$ref: "#"`, so `isSelfContained = false`. Although `jsonschema_wf`
can now discharge singleton `#` recursion automatically (see `autoLinkedListGuarded` below), this
section demonstrates the manual `GuardedInvariant` proof fallback for arbitrary custom registries
and invariants, proving every cycle passes through the child-descending applicator `properties`,
so `evalGuarded` is 100% total on ALL finite JSON!
-/
def headSchema : Schema := .obj { «type» := some [.integer] }
def tailRefSchema : Schema := .obj { ref := some "#" }
def linkedListSchema : Schema :=
  .obj {
    «type» := some [.object]
    properties := some [("head", headSchema), ("tail", tailRefSchema)]
    required := some ["head"]
    additionalProperties := some (.bool false)
  }

def listUri : String := "https://example.com/list"

def listResource : Resource :=
  { baseUri := listUri
    spec := Specification.draft202012
    contents := .bool true  -- unused when resolving `#` (empty fragment returns `targetRes.schema`)
    schema := linkedListSchema }

def listRegistry : Registry :=
  { Registry.empty with
    resources := Std.HashMap.emptyWithCapacity.insert listUri listResource }

def listRootCtx : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := listUri
    schemaPointer := JsonPointer.empty
    spec := Specification.draft202012
    dynamicScope := DynamicScope.singleton listUri Specification.draft202012 }

private theorem listRegistry_resolve_self (scope : DynamicScope)
    (hcur : scope.currentBaseUri = listUri) :
    listRegistry.resolveRef scope Specification.draft202012.dialect "#" =
      some {
        schema := linkedListSchema
        raw := listResource.contents
        baseUri := listUri
        pointer := JsonPointer.empty
        spec := Specification.draft202012
        dynamicScope := scope.push listUri Specification.draft202012
      } := by
  unfold Registry.resolveRef
  rw [hcur]
  simp only [beq_self_eq_true, ↓reduceIte, listRegistry,
    Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
  rfl

private theorem enterSubschema_preserves_scope_of_noId (ctx : EvalCtx) (segs : List String)
    (sub : Schema)
    (hnoId : match sub with | .obj o => o.id = none | .bool _ => True) :
    (ctx.enterSubschema listRegistry segs sub).spec = ctx.spec ∧
    (ctx.enterSubschema listRegistry segs sub).dynamicScope = ctx.dynamicScope := by
  cases sub with
  | bool _ => simp [EvalCtx.enterSubschema]
  | obj o =>
    simp only at hnoId
    simp [EvalCtx.enterSubschema, hnoId]

/-- Manual `GuardedInvariant` proof for the recursive linked-list schema (in-place bound `D = 2`). -/
def linkedListInvariant : GuardedInvariant listRegistry 2 where
  inv ctx s :=
    ctx.spec = Specification.draft202012 ∧
    ctx.dynamicScope.currentBaseUri = listUri ∧
    (s = linkedListSchema ∨ s = headSchema ∨ s = tailRefSchema ∨ s = .bool false)
  closed ctx s hinv := by
    rcases hinv with ⟨hspec, hcur, hs⟩
    rcases hs with rfl | rfl | rfl | rfl
    · -- `linkedListSchema`: no in-place refs/applicators; child properties stay in `inv`
      simp only [InPlaceStep, linkedListSchema, hspec]
      refine ⟨fun _ => trivial, fun _ => trivial, fun _ => ?_, fun _ => ⟨trivial, trivial⟩⟩
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial, ?_, trivial⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx ["properties", "head"] headSchema rfl
          exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec],
                 by simp [EvalCtx.withInstanceLoc, hd', hcur],
                 Or.inr (Or.inl rfl)⟩
        · have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx ["properties", "tail"] tailRefSchema rfl
          exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec],
                 by simp [EvalCtx.withInstanceLoc, hd', hcur],
                 Or.inr (Or.inr (Or.inl rfl))⟩
      · intro k
        have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx ["additionalProperties"] (.bool false) trivial
        exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec],
               by simp [EvalCtx.withInstanceLoc, hd', hcur],
               Or.inr (Or.inr (Or.inr trivial))⟩
    · -- `headSchema`: pure type check, zero subschemas
      simp [InPlaceStep, headSchema, hspec]
    · -- `tailRefSchema`: `$ref: "#"` resolves in 1 in-place step to `linkedListSchema` (which needs depth 1)
      simp only [InPlaceStep, tailRefSchema, hspec]
      refine ⟨fun _ => ?_, fun _ => trivial, fun _ => ?_, fun _ => ⟨trivial, trivial⟩⟩
      · refine ⟨_, listRegistry_resolve_self ctx.dynamicScope hcur, ?_⟩
        -- Target is `linkedListSchema` at depth 1 (child applicators still stay in `inv`!)
        let ctx' : EvalCtx := ctx.fromResolved {
          schema := linkedListSchema
          raw := listResource.contents
          baseUri := listUri
          pointer := JsonPointer.empty
          spec := Specification.draft202012
          dynamicScope := ctx.dynamicScope.push listUri Specification.draft202012
        }
        change InPlaceStep listRegistry 2 _ 1 ctx' linkedListSchema
        have hspec' : ctx'.spec = Specification.draft202012 := rfl
        have hcur' : ctx'.dynamicScope.currentBaseUri = listUri := by
          simp only [ctx', EvalCtx.fromResolved, DynamicScope.currentBaseUri, DynamicScope.push]
          cases hlast : ctx.dynamicScope.frames.getLast? with
          | none => rfl
          | some last =>
            simp only [DynamicScope.currentBaseUri, hlast] at hcur
            simp only [hcur, beq_self_eq_true, ↓reduceIte, hlast]
        simp only [InPlaceStep, linkedListSchema, hspec']
        refine ⟨fun _ => trivial, fun _ => trivial, fun _ => ?_, fun _ => ⟨trivial, trivial⟩⟩
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial, ?_, trivial⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx' ["properties", "head"] headSchema rfl
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec'],
                   by simp [EvalCtx.withInstanceLoc, hd', hcur'],
                   Or.inr (Or.inl rfl)⟩
          · have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx' ["properties", "tail"] tailRefSchema rfl
            exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec'],
                   by simp [EvalCtx.withInstanceLoc, hd', hcur'],
                   Or.inr (Or.inr (Or.inl rfl))⟩
        · intro k
          have ⟨hs', hd'⟩ := enterSubschema_preserves_scope_of_noId ctx' ["additionalProperties"] (.bool false) trivial
          exact ⟨by simp [EvalCtx.withInstanceLoc, hs', hspec'],
                 by simp [EvalCtx.withInstanceLoc, hd', hcur'],
                 Or.inr (Or.inr (Or.inr trivial))⟩
      · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · -- `Schema.bool false`: trivially guarded
      trivial

/-- Manual `Guarded` proof for the recursive linked-list schema! -/
def linkedListGuarded : Guarded listRegistry listRootCtx linkedListSchema :=
  Guarded.of_invariant linkedListInvariant ⟨rfl, rfl, Or.inl rfl⟩

/-- A 3-node recursive JSON linked list: `{"head": 1, "tail": {"head": 2, "tail": {"head": 3}}}`. -/
def sampleList : Value :=
  .obj [
    ("head", .num (Decimal.ofInt 1)),
    ("tail", .obj [
      ("head", .num (Decimal.ofInt 2)),
      ("tail", .obj [
        ("head", .num (Decimal.ofInt 3))
      ])
    ])
  ]

/-- Total, proof-carrying evaluation of the recursive linked-list schema using the manual proof! -/
def certifiedSampleList : CertifiedResult listRegistry listRootCtx linkedListSchema sampleList :=
  validateCertified listRegistry listRootCtx linkedListSchema sampleList linkedListGuarded

#guard certifiedSampleList.isValid == true
#guard (validateCertified listRegistry listRootCtx linkedListSchema
          (.obj [("head", .str "not-int")]) linkedListGuarded).isValid == false

/-! ### 3. User-Facing Optimization & Simplification Equivalence Theorems -/

/--
A redundant schema A with:
- Redundant numeric bounds (`minimum: 0, exclusiveMinimum: 5, maximum: 100, exclusiveMaximum: 50`)
- Dead string/array/object keywords under `type: "integer"` (`minLength: 3, maxItems: 5, properties: ...`)
- Redundant boolean wrappers (`allOf: [true]`, `not: false`)
-/
def verboseSchemaA : Schema :=
  .obj {
    «type» := some [.integer]
    minimum := some (Decimal.ofInt 0)
    exclusiveMinimum := some (Decimal.ofInt 5)
    maximum := some (Decimal.ofInt 100)
    exclusiveMaximum := some (Decimal.ofInt 50)
    minLength := some 3
    maxItems := some 5
    properties := some [("ignored", .obj { «type» := some [.string] })]
    allOf := some [.bool true]
    «not» := some (.bool false)
  }

/-- Automatically simplified schema B produced by the verified optimizer. -/
def simplifiedSchemaB : Schema := simplify verboseSchemaA

/-- Confirm at compile time that `simplify` actually dropped the dead keywords, redundant bounds,
and boolean wrappers (`allOf: [true]`, `not: false`)! -/
theorem simplifiedSchemaB_clean :
    simplifiedSchemaB = .obj {
      «type» := some [.integer]
      exclusiveMinimum := some (Decimal.ofInt 5)
      exclusiveMaximum := some (Decimal.ofInt 50)
    } := by
  simp only [simplifiedSchemaB, verboseSchemaA, simplify, bottomUp_obj_unfold, bottomUp_bool,
    simplifyLocal, simplifyBoolLocal, pruneDeadKeywordsLocal, tightenBoundsLocal,
    Option.map, List.map]
  rfl

private theorem verboseSchemaA_noSub : noSubVocabSwitch verboseSchemaA = true := by
  simp only [verboseSchemaA, noSubVocabSwitch, noVocabSwitch_obj_unfold, noVocabSwitch_bool, optBool,
    List.all_cons, List.all_nil, Bool.and_true]
  rfl

/-- **"Instance valid under schema A iff valid under simplified schema B"** (Draft 2020-12)! -/
theorem verboseA_iff_simplifiedB_202012 (v : Value) :
    ValidatesClosed Specification.draft202012 verboseSchemaA v ↔
    ValidatesClosed Specification.draft202012 simplifiedSchemaB v :=
  (simplify_equiv Specification.draft202012 verboseSchemaA rfl rfl (by decide) verboseSchemaA_noSub v).symm

/-- Same theorem for JSON Schema **v1**! -/
theorem verboseA_iff_simplifiedB_v1 (v : Value) :
    ValidatesClosed Specification.v1 verboseSchemaA v ↔
    ValidatesClosed Specification.v1 simplifiedSchemaB v :=
  (simplify_equiv Specification.v1 verboseSchemaA rfl rfl (by decide) verboseSchemaA_noSub v).symm

/-- Unsatisfiable numeric bounds (`type: "number", minimum: 10, maximum: 5`) collapse to `false`. -/
def unsatRangeSchema : Schema :=
  .obj {
    «type» := some [.number]
    minimum := some (Decimal.ofInt 10)
    maximum := some (Decimal.ofInt 5)
  }

theorem unsatRange_simplifies_to_false : simplify unsatRangeSchema = .bool false := by
  simp only [unsatRangeSchema, simplify, bottomUp_obj_unfold,
    simplifyLocal, simplifyBoolLocal, pruneDeadKeywordsLocal, tightenBoundsLocal, Option.map]
  rfl

theorem unsatRange_never_valid (v : Value) :
    ¬ValidatesClosed Specification.draft202012 unsatRangeSchema v := by
  intro hv
  have h := (simplify_equiv Specification.draft202012 unsatRangeSchema rfl rfl (by decide) (by rfl) v).mpr hv
  rw [unsatRange_simplifies_to_false] at h
  exact not_validates_bool_false _ _ v h

/-- Compiled IR equivalence for `verboseSchemaA`: the pre-compiled validator agrees 100% with the spec. -/
theorem compiled_verboseA_iff (v : Value) :
    evalCompiled (compilePure Specification.draft202012.vocabularies verboseSchemaA) v = true ↔
    ValidatesClosed Specification.draft202012 verboseSchemaA v :=
  compiled_validates_iff Specification.draft202012 verboseSchemaA v (by decide) verboseSchemaA_noSub

/-! ### 4. Algebraic Laws & Representation Invariances -/

/-- De Morgan's Law on concrete schemas (now completely unconditional — ZERO `mayNeedAnnotations` / `noVocabSwitch`!). -/
theorem deMorgan_example :
    SchemaEquiv Specification.draft202012
      (mkNot (mkAllOf [mkType .string, mkType .number]))
      (mkAnyOf [mkNot (mkType .string), mkNot (mkType .number)]) :=
  deMorgan_allOf rfl (mkType .string) (mkType .number)

/-- JSON numeric equivalence invariance: `1` and `1.00` validate identically under `verboseSchemaA`
(now unconditional — ZERO `mayNeedAnnotations` or `noSubVocabSwitch` restrictions!). -/
theorem one_equiv_one_point_zero_zero :
    ValidatesClosed Specification.draft202012 verboseSchemaA (.num (Decimal.ofInt 1)) ↔
    ValidatesClosed Specification.draft202012 verboseSchemaA (.num (Decimal.mk 100 2)) :=
  validatesClosed_of_decimal_eqv Specification.draft202012 verboseSchemaA (by decide)

/-- JSON object key-order invariance: `{"name": "Alice", "age": 30}` and `{"age": 30, "name": "Alice"}`
validate identically under `userProfileSchema` (now unconditional on the schema, with key uniqueness
of the permuted object derived automatically!). -/
theorem key_order_invariance_example :
    ValidatesClosed Specification.draft202012 userProfileSchema
      (.obj [("name", .str "Alice"), ("age", .num (Decimal.ofInt 30))]) ↔
    ValidatesClosed Specification.draft202012 userProfileSchema
      (.obj [("age", .num (Decimal.ofInt 30)), ("name", .str "Alice")]) := by
  apply validatesClosed_of_obj_perm Specification.draft202012 userProfileSchema
  · rw [Value.wellFormed_obj_iff]
    refine ⟨by simp [Value.UniqueKeys], fun kv hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [Value.WellFormed]
  · exact List.Perm.swap _ _ []

/-- **Double Negation Elimination (concrete)**: `{"not": {"not": {"type": "integer"}}} ≡ {"type": "integer"}`. -/
theorem not_not_integer_equiv :
    SchemaEquiv Specification.draft202012
      (mkNot (mkNot (mkType .integer)))
      (mkType .integer) :=
  not_not_equiv rfl rfl

/-- **Full-Spec Double Negation on a Recursive `$ref: "#"` Schema**:
even for the cyclic `linkedListSchema`, `{"not": {"not": linkedListSchema}}` validates
the exact same JSON instances as `linkedListSchema` (NO termination proof needed!). -/
theorem not_not_linkedList_validates_iff (v : Value) :
    Validates listRegistry listRootCtx (mkNot (mkNot linkedListSchema)) v ↔
    Validates listRegistry listRootCtx linkedListSchema v :=
  validates_not_not_iff listRegistry listRootCtx rfl rfl v

/-- The verified optimizer now actively collapses `{"not": {"not": {"type": "integer"}}}` to `{"type": "integer"}`! -/
theorem simplify_not_not_integer_eq :
    simplify (mkNot (mkNot (mkType .integer))) = mkType .integer := by
  simp only [simplify, mkNot, mkType, bottomUp_obj_unfold,
    simplifyLocal, simplifyBoolLocal, pruneDeadKeywordsLocal, tightenBoundsLocal,
    Option.map]
  rfl

/-- Duplicate `oneOf` unsatisfiability: `{"oneOf": [{"type": "integer"}, {"type": "integer"}]} ≡ false`
(now completely unconditional!). -/
theorem oneOf_dup_integer_unsat :
    SchemaEquiv Specification.draft202012
      (mkOneOf [mkType .integer, mkType .integer])
      (.bool false) :=
  oneOf_dup_unsat rfl (mkType .integer)

/-- Completeness of JSON's 6 primitive types: all 6 types together are equivalent to `true`. -/
theorem all_six_types_true :
    SchemaEquiv Specification.draft202012
      (mkTypes [.null, .boolean, .object, .array, .number, .string])
      (.bool true) :=
  type_all_six_equiv_true Specification.draft202012

/-- Divisibility subsumption: `{"multipleOf": 6}` subsumes `{"multipleOf": 3}` (without redundant `hp1`!). -/
theorem multipleOf_6_subsumes_3 :
    SchemaSubsumes Specification.draft202012
      (mkMultipleOf (Decimal.ofInt 6))
      (mkMultipleOf (Decimal.ofInt 3)) :=
  multipleOf_div_subsumes Specification.draft202012 (by decide) ⟨2, rfl⟩

/-- Implication equivalence: `{"if": {"type": "integer"}, "then": {"minimum": 0}}`
is equivalent to `{"anyOf": [{"not": {"type": "integer"}}, {"minimum": 0}]}` under full-spec `Validates`. -/
theorem ifThen_implies_anyOf_example (v : Value) :
    Validates Registry.empty draft202012Ctx
      (mkIfThenElse (mkType .integer) (some (mkMin (Decimal.ofInt 0))) none) v ↔
    Validates Registry.empty draft202012Ctx
      (mkAnyOf [mkNot (mkType .integer), mkMin (Decimal.ofInt 0)]) v :=
  validates_ifThen_iff_anyOf Registry.empty draft202012Ctx rfl rfl
    (Terminates.of_guarded (by jsonschema_wf)) rfl
    (Terminates.of_guarded (by jsonschema_wf))

/-- Schema using `unevaluatedProperties: false` (impossible for the old `evalFastNoAnnot`-based
invariance theorems, now handled unconditionally by full-spec `validatesClosed_of_value_eqv`
and `draft202012_iff_v1_of_selfContained`!). -/
def unevalNestedSchema : Schema :=
  .obj {
    «type» := some [.object]
    properties := some [
      ("items", .obj {
        «type» := some [.array]
        items := some (.obj {
          allOf := some [
            .obj { properties := some [("a", .obj { «type» := some [.integer] })] },
            .obj { properties := some [("b", .obj { «type» := some [.integer] })] }
          ]
          unevaluatedProperties := some (.bool false)
        })
      })
    ]
    unevaluatedProperties := some (.bool false)
  }

/-- **Full-Spec Nested JSON Equivalence Invariance (with `unevaluatedProperties`)**:
`{"items": [{"a": 1, "b": 2}]}` and `{"items": [{"b": 2.0, "a": 1.00}]}` validate identically
even under a schema with `unevaluatedProperties: false`! -/
theorem nested_value_eqv_uneval_example :
    ValidatesClosed Specification.draft202012 unevalNestedSchema
      (.obj [("items", .arr [.obj [("a", .num (Decimal.ofInt 1)), ("b", .num (Decimal.ofInt 2))]])]) ↔
    ValidatesClosed Specification.draft202012 unevalNestedSchema
      (.obj [("items", .arr [.obj [("b", .num (Decimal.mk 20 1)), ("a", .num (Decimal.mk 100 2))]])]) := by
  apply validatesClosed_of_value_eqv Specification.draft202012 unevalNestedSchema
  · rw [Value.wellFormed_obj_iff]
    refine ⟨by simp [Value.UniqueKeys], fun kv hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk
    rw [Value.wellFormed_arr_iff]
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    rw [Value.wellFormed_obj_iff]
    refine ⟨by simp [Value.UniqueKeys], fun kv' hk' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl <;> simp [Value.WellFormed]
  · rw [Value.wellFormed_obj_iff]
    refine ⟨by simp [Value.UniqueKeys], fun kv hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk
    rw [Value.wellFormed_arr_iff]
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    rw [Value.wellFormed_obj_iff]
    refine ⟨by simp [Value.UniqueKeys], fun kv' hk' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl <;> simp [Value.WellFormed]
  · apply (Value.eqvB_iff_eqv _ _).mp
    have h1 : (Value.num (Decimal.ofInt 1)).eqvB (Value.num (Decimal.mk 100 2)) = true := by
      rw [Value.eqvB]; decide
    have h2 : (Value.num (Decimal.ofInt 2)).eqvB (Value.num (Decimal.mk 20 1)) = true := by
      rw [Value.eqvB]; decide
    have hobj : (Value.obj [("a", .num (Decimal.ofInt 1)), ("b", .num (Decimal.ofInt 2))]).eqvB
                (.obj [("b", .num (Decimal.mk 20 1)), ("a", .num (Decimal.mk 100 2))]) = true := by
      rw [Value.eqvB]
      simp [Value.objSubB, Value.lookupField, h1, h2]
    have harr : (Value.arr [.obj [("a", .num (Decimal.ofInt 1)), ("b", .num (Decimal.ofInt 2))]]).eqvB
                (.arr [.obj [("b", .num (Decimal.mk 20 1)), ("a", .num (Decimal.mk 100 2))]]) = true := by
      rw [Value.eqvB]
      simp [Value.arrEqvB, hobj]
    rw [Value.eqvB]
    simp [Value.objSubB, Value.lookupField, harr]

/-- **Draft 2020-12 / v1 Dialect Agreement (with `unevaluatedProperties`)**:
`unevalNestedSchema` validates identically under Draft 2020-12 and v1 on ALL JSON values! -/
theorem dialect_agreement_uneval_example (v : Value) :
    ValidatesClosed Specification.draft202012 unevalNestedSchema v ↔
    ValidatesClosed Specification.v1 unevalNestedSchema v :=
  draft202012_iff_v1_of_selfContained unevalNestedSchema v (by decide) (by decide)

/-- **Non-Congruence Counterexample**: double negation breaks `unevaluatedProperties`! -/
theorem non_congruence_not_not_confirmed :
    ValidatesClosed Specification.draft202012
      (.obj {
        allOf := some [.obj { properties := some [("a", .bool true)] }]
        unevaluatedProperties := some (.bool false)
      })
      (.obj [("a", .num (Decimal.ofInt 1))]) ∧
    ¬ValidatesClosed Specification.draft202012
      (.obj {
        allOf := some [mkNot (mkNot (.obj { properties := some [("a", .bool true)] }))]
        unevaluatedProperties := some (.bool false)
      })
      (.obj [("a", .num (Decimal.ofInt 1))]) :=
  not_not_breaks_unevaluatedProperties

/-! ### 5. Dialect-Specific Typed Schemas, Strict Deserialization, Round-Trips & Typed Decoding -/

/-- A typed Draft 2020-12 schema using refined keyword types (`PosDecimal`, `TypeConstraint`,
`UniqueStrings`, `NonEmptyList`, `Draft202012Id`, `Draft202012Anchor`). -/
def typedDraft202012Schema : Draft202012.Schema :=
  .obj {
    id := some ⟨"https://example.com/person#", by simp [isValidDraft202012Id, noNonEmptyFragmentChars]⟩
    anchor := some ⟨"root_person", by simp [isValidDraft202012Anchor, isDraft202012AnchorFirst, isDraft202012AnchorRest]⟩
    «type» := some (.single .object)
    properties := some [
      ("name", .obj { «type» := some (.single .string), minLength := some 1 }),
      ("age", .obj {
        «type» := some (.single .integer)
        minimum := some (Decimal.ofInt 0)
        multipleOf := some (PosDecimal.ofNat 1)
      })
    ]
    required := some ⟨["name", "age"], by decide⟩
    additionalProperties := some .bot
  }

/-- A typed JSON Schema v1 schema (note: `$vocabulary` is unrepresentable in `V1.Schema`,
`$id`/`$schema` forbid `#`, and `$dynamicRef` is a typed anchor). -/
def typedV1Schema : V1.Schema :=
  .obj {
    id := some ⟨"https://example.com/item", by simp [isValidNoFragment]⟩
    schemaUri := some ⟨"https://json-schema.org/v1", by simp [isValidNoFragment]⟩
    «type» := some (.many ⟨.integer, [.string]⟩ (by decide))
    minimum := some (Decimal.ofInt 0)
    exclusiveMinimum := some (Decimal.ofInt 5)
    allOf := some (NonEmptyList.singleton .top)
  }

/-- Unconditional serialization round-trip for `typedDraft202012Schema`. -/
theorem typedDraft202012_roundtrip :
    Draft202012.fromValue typedDraft202012Schema.toValue = .ok typedDraft202012Schema :=
  Draft202012.Schema.fromValue_toValue typedDraft202012Schema

/-- Unconditional serialization round-trip for `typedV1Schema`. -/
theorem typedV1_roundtrip :
    V1.fromValue typedV1Schema.toValue = .ok typedV1Schema :=
  V1.Schema.fromValue_toValue typedV1Schema

private theorem typedV1Schema_mayNeed : typedV1Schema.toCore.mayNeedAnnotations = false := by
  rw [typedV1Schema, V1.Schema.toCore.eq_def]
  simp only [V1.Schema.top, V1.Schema.toCore_bool, optMapSize, listMapSize,
    NonEmptyList.singleton, NonEmptyList.toList, Option.isSome, Option.map,
    Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, Schema.optMayNeed,
    Schema.optListMayNeed, Schema.listMayNeed, Schema.optAssocMayNeed, Bool.or_self]

private theorem typedV1Schema_noSub : noSubVocabSwitch typedV1Schema.toCore = true := by
  rw [typedV1Schema, V1.Schema.toCore.eq_def]
  simp only [V1.Schema.top, V1.Schema.toCore_bool, optMapSize, listMapSize,
    NonEmptyList.singleton, NonEmptyList.toList, List.all_cons, List.all_nil,
    noSubVocabSwitch, noVocabSwitch_bool, optBool, Bool.and_self]

/-- Lifted compiled-validator equivalence directly on `V1.Schema`! -/
theorem typedV1_compiled_iff (v : Value) :
    evalCompiled (compilePure V1.specification.vocabularies typedV1Schema.toCore) v = true ↔
    V1.ValidatesClosed typedV1Schema v :=
  V1.compiled_validates_iff typedV1Schema v typedV1Schema_mayNeed typedV1Schema_noSub

/-- Lifted numeric invariance directly on `V1.Schema`: `10` and `10.00` validate identically
(now completely unconditional on `typedV1Schema`!). -/
theorem typedV1_decimal_eqv :
    V1.ValidatesClosed typedV1Schema (.num (Decimal.ofInt 10)) ↔
    V1.ValidatesClosed typedV1Schema (.num (Decimal.mk 1000 2)) :=
  v1_of_decimal_eqv typedV1Schema (by decide)

/-- Strict deserialization rejects `multipleOf: 0` (`PosDecimal` enforces `> 0`). -/
theorem reject_zero_multipleOf :
    (PosDecimal.ofValue JsonPointer.empty (.num (Decimal.ofInt 0))).isOk = false := by
  decide

/-- Strict deserialization rejects empty `type: []` and duplicate `type: ["string", "string"]`. -/
theorem reject_empty_type :
    (TypeConstraint.ofValue JsonPointer.empty (.arr [])).isOk = false := by
  decide

theorem reject_duplicate_type :
    (TypeConstraint.ofValue JsonPointer.empty (.arr [.str "string", .str "string"])).isOk = false := by
  decide

/-- Strict deserialization rejects trailing `#` in v1 `$id` (allowed in Draft 2020-12!). -/
theorem draft202012_allows_trailing_hash_id :
    (Draft202012Id.ofValue JsonPointer.empty (.str "https://example.com/a#")).isOk = true := by
  simp [Draft202012Id.ofValue, Draft202012Id.parse, isValidDraft202012Id, noNonEmptyFragmentChars,
    Except.isOk, Except.toBool]

theorem v1_rejects_trailing_hash_id :
    (V1Id.ofValue JsonPointer.empty (.str "https://example.com/a#")).isOk = false := by
  simp [V1Id.ofValue, V1Id.parse, isValidNoFragment, Except.isOk, Except.toBool]

/-- Strict deserialization rejects URI-based `$dynamicRef` in v1 (allowed in Draft 2020-12!). -/
theorem v1_rejects_uri_dynamicRef :
    (V1DynamicRef.ofValue JsonPointer.empty (.str "https://example.com/a#meta")).isOk = false := by
  simp [V1DynamicRef.ofValue, V1DynamicRef.parse, isValidV1Anchor, isV1AnchorFirst, isV1AnchorRest,
    Except.isOk, Except.toBool]

/-- Typed Lean domain model integrated with `Draft202012.Schema` and `Lean.FromJson`. -/
structure Person where
  name : String
  age : Nat
  deriving Repr, DecidableEq, Lean.FromJson

instance : HasDraft202012Schema Person where
  schema := typedDraft202012Schema

/-- Proof-carrying validation + `Lean.FromJson` decoding into `ValidatedJson` —
now discharged **automatically** by `by jsonschema_wf` with no manual `h := ...`! -/
def certifiedAlicePerson :
    Except DecodeError (ValidatedJson Registry.empty Draft202012.defaultCtx typedDraft202012Schema.toCore Person) :=
  Draft202012.decodeValidated typedDraft202012Schema Person
    (.obj [("name", .str "Alice"), ("age", .num (Decimal.ofInt 30))])

#guard (match certifiedAlicePerson with
        | .ok vj => vj.value == { name := "Alice", age := 30 }
        | .error _ => false)
#guard (match Draft202012.decodeValidated typedDraft202012Schema Person
          (.obj [("name", .str "Alice"), ("age", .num (Decimal.ofInt (-1)))]) with
        | .error (.validationErrors errs) => !errs.isEmpty
        | _ => false)

/-! ### 6. Compile-Time `draft202012%` / `v1%` Literals, Recursive `jsonschema_wf`, Dialect Simplifiers & Verified `$ref` Inlining -/

/-- Compile-time-validated Draft 2020-12 schema literal with regex, `multipleOf`, and `required`. -/
def literalUserSchema : Draft202012.Schema := draft202012% r#"{
  "type": "object",
  "properties": {
    "username": { "type": "string", "minLength": 3, "pattern": "^[a-z][a-z0-9_]*$" },
    "score": { "type": "number", "multipleOf": 0.5, "minimum": 0, "maximum": 100 }
  },
  "required": ["username", "score"],
  "additionalProperties": false
}"#

/-- Compile-time-validated JSON Schema v1 literal with `$id`, `$anchor`, and union `type`. -/
def literalV1EventSchema : V1.Schema := v1% r#"{
  "$id": "https://example.com/v1/event",
  "$anchor": "eventRoot",
  "type": ["object", "null"],
  "if": { "type": "object" },
  "then": { "required": ["id"] },
  "else": true
}"#

/-- Automatic `jsonschema_wf` works directly on `draft202012%` and `v1%` literal schemas! -/
def literalUserCertified (v : Value) :
    CertifiedResult Registry.empty Draft202012.defaultCtx literalUserSchema.toCore v :=
  Draft202012.validateCertified literalUserSchema v

def literalV1Certified (v : Value) :
    CertifiedResult Registry.empty V1.defaultCtx literalV1EventSchema.toCore v :=
  V1.validateCertified literalV1EventSchema v

#guard (literalUserCertified (.obj [("username", .str "ada_1"), ("score", .num (Decimal.mk 95 1))])).isValid == true
#guard (literalUserCertified (.obj [("username", .str "1bad"), ("score", .num (Decimal.mk 95 1))])).isValid == false
#guard (literalV1Certified .null).isValid == true
#guard (literalV1Certified (.obj [("id", .num (Decimal.ofNat 1))])).isValid == true
#guard (literalV1Certified (.obj [])).isValid == false

/-- Automatic `jsonschema_wf` now discharges guarded **recursive** `#` linked-list schemas
with ZERO manual `GuardedInvariant` proof (via `Guarded.of_singleton`)! -/
def autoLinkedListGuarded :
    Guarded (singletonRegistry listUri Specification.draft202012 linkedListSchema)
            (singletonCtx listUri Specification.draft202012)
            linkedListSchema := by
  jsonschema_wf

/-- Automatic `jsonschema_wf` also discharges **mutually-recursive** `#/$defs/...` binary-tree schemas! -/
def binaryTreeSchema : Schema :=
  .obj {
    defs := [
      ("node", .obj {
        «type» := some [.object]
        properties := some [
          ("value", .obj { «type» := some [.integer] }),
          ("left", .obj { ref := some "#/$defs/branch" }),
          ("right", .obj { ref := some "#/$defs/branch" })
        ]
        required := some ["value"]
      }),
      ("branch", .obj {
        anyOf := some [.obj { «type» := some [.null] }, .obj { ref := some "#/$defs/node" }]
      })
    ]
    ref := some "#/$defs/node"
  }

def autoBinaryTreeGuarded :
    Guarded (singletonRegistry "https://example.com/tree" Specification.draft202012 binaryTreeSchema)
            (singletonCtx "https://example.com/tree" Specification.draft202012)
            binaryTreeSchema := by
  jsonschema_wf

/-- Even a recursive `draft202012%` literal schema is automatically discharged by `jsonschema_wf`! -/
def literalRecList : Draft202012.Schema := draft202012% r##"{
  "type": "object",
  "properties": {
    "head": { "type": "integer" },
    "tail": { "$ref": "#" }
  },
  "required": ["head"]
}"##

def autoLiteralRecListGuarded :
    Guarded (singletonRegistry "https://example.com/reclist" Specification.draft202012 literalRecList.toCore)
            (singletonCtx "https://example.com/reclist" Specification.draft202012)
            literalRecList.toCore := by
  jsonschema_wf

#guard (validateCertified (singletonRegistry listUri Specification.draft202012 linkedListSchema)
          (singletonCtx listUri Specification.draft202012) linkedListSchema sampleList
          autoLinkedListGuarded).isValid == true
#guard (validateCertified (singletonRegistry "https://example.com/tree" Specification.draft202012 binaryTreeSchema)
          (singletonCtx "https://example.com/tree" Specification.draft202012) binaryTreeSchema
          (.obj [("value", .num (Decimal.ofNat 1)), ("left", .null),
                 ("right", .obj [("value", .num (Decimal.ofNat 2)), ("left", .null), ("right", .null)])])
          autoBinaryTreeGuarded).isValid == true
#guard (validateCertified (singletonRegistry "https://example.com/reclist" Specification.draft202012 literalRecList.toCore)
          (singletonCtx "https://example.com/reclist" Specification.draft202012) literalRecList.toCore
          sampleList autoLiteralRecListGuarded).isValid == true

/-- Type-preserving `Draft202012.simplify` returns a strictly typed `Draft202012.Schema`! -/
def redundantDraftSchema : Draft202012.Schema := draft202012% r#"{
  "type": "integer",
  "minimum": 0,
  "exclusiveMinimum": 5,
  "maximum": 100,
  "exclusiveMaximum": 50,
  "minLength": 3,
  "allOf": [true],
  "not": false
}"#

def simplifiedDraftSchema : Draft202012.Schema := Draft202012.simplify redundantDraftSchema

theorem simplifiedDraftSchema_clean :
    simplifiedDraftSchema = .obj {
      «type» := some (.single .integer)
      exclusiveMinimum := some (Decimal.ofInt 5)
      exclusiveMaximum := some (Decimal.ofInt 50)
    } := by
  have hno : redundantDraftSchema.toCore.mayNeedAnnotations = false := by
    simp [redundantDraftSchema, Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
      Draft202012.Schema.toCore_bool, NonEmptyList.toList, Schema.mayNeedAnnotations,
      Schema.objMayNeedAnnotations, Schema.optMayNeed, Schema.optListMayNeed,
      Schema.listMayNeed, Schema.optAssocMayNeed]
  have hns : noSubVocabSwitch redundantDraftSchema.toCore = true := by
    simp [redundantDraftSchema, Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
      Draft202012.Schema.toCore_bool, NonEmptyList.toList, noSubVocabSwitch,
      noVocabSwitch_bool, optBool]
  have hstd : rootSchemaIsStandard redundantDraftSchema.toCore = true := by
    simp [redundantDraftSchema, Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
      rootSchemaIsStandard]
  have hbool : ∀ b, Draft202012.bottomUp Draft202012.simplifyLocal (.bool b) = .bool b := fun b => by
    rw [Draft202012.bottomUp.eq_def]; rfl
  unfold simplifiedDraftSchema Draft202012.simplify
  dsimp only
  rw [hno, hns, hstd]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold redundantDraftSchema
  rw [Draft202012.bottomUp.eq_def]
  simp only [optMapSize, listMapSize, Jsonschema.nelMapSize, hbool]
  rfl

theorem redundantDraft_equiv_simplified :
    Draft202012.SchemaEquiv simplifiedDraftSchema redundantDraftSchema :=
  Draft202012.simplify_equiv redundantDraftSchema

/-- Type-preserving `V1.simplify` returns a strictly typed `V1.Schema` with unconditional `V1.SchemaEquiv`! -/
def redundantV1Literal : V1.Schema := v1% r#"{
  "type": "string",
  "minLength": 2,
  "minimum": 10,
  "maxItems": 4,
  "allOf": [true]
}"#

def simplifiedV1Literal : V1.Schema := V1.simplify redundantV1Literal

theorem simplifiedV1Literal_clean :
    simplifiedV1Literal = .obj {
      «type» := some (.single .string)
      minLength := some 2
    } := by
  have hno : redundantV1Literal.toCore.mayNeedAnnotations = false := by
    simp [redundantV1Literal, V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj,
      V1.Schema.toCore_bool, NonEmptyList.toList, Schema.mayNeedAnnotations,
      Schema.objMayNeedAnnotations, Schema.optMayNeed, Schema.optListMayNeed,
      Schema.listMayNeed, Schema.optAssocMayNeed]
  have hns : noSubVocabSwitch redundantV1Literal.toCore = true := by
    simp [redundantV1Literal, V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj,
      V1.Schema.toCore_bool, NonEmptyList.toList, noSubVocabSwitch,
      noVocabSwitch_bool, optBool]
  have hstd : rootSchemaIsStandard redundantV1Literal.toCore = true := by
    simp [redundantV1Literal, V1.Schema.toCore_obj_unfold, V1.Schema.toCoreObj,
      rootSchemaIsStandard]
  have hbool : ∀ b, V1.bottomUp V1.simplifyLocal (.bool b) = .bool b := fun b => by
    rw [V1.bottomUp.eq_def]; rfl
  unfold simplifiedV1Literal V1.simplify
  dsimp only
  rw [hno, hns, hstd]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  unfold redundantV1Literal
  rw [V1.bottomUp.eq_def]
  simp only [optMapSize, listMapSize, Jsonschema.nelMapSize, hbool]
  rfl

theorem redundantV1Literal_equiv_simplified :
    V1.SchemaEquiv simplifiedV1Literal redundantV1Literal :=
  V1.simplify_equiv redundantV1Literal

/-- Acyclic `$defs`/`$ref` schema compiled via verified local `$ref` inlining (`inlineLocalDefs`). -/
def modularOrderSchema : Schema :=
  .obj {
    defs := [
      ("posInt", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) })
    ]
    «type» := some [.object]
    properties := some [
      ("qty", .obj { ref := some "#/$defs/posInt" }),
      ("limit", .obj { ref := some "#/$defs/posInt" })
    ]
    required := some ["qty"]
  }

def inlinedOrderSchema : Schema :=
  match inlineLocalDefs modularOrderSchema with
  | some s => s
  | none => .bool false

private theorem inlineLocalDefs_modularOrder_val :
    inlineLocalDefs modularOrderSchema = some (.obj {
      «type» := some [.object]
      properties := some [
        ("qty", .obj { allOf := some [.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }] }),
        ("limit", .obj { allOf := some [.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }] })
      ]
      required := some ["qty"]
    }) := by
  have hno : hasNoSubId modularOrderSchema = true := by decide
  have hposInt : inlineRefs false (Registry.localRefLookup modularOrderSchema) 15
      (.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }) =
      some (.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }) := by
    rw [inlineRefs.eq_def]; rfl
  have href : inlineRefs false (Registry.localRefLookup modularOrderSchema) 16
      (.obj { ref := some "#/$defs/posInt" }) =
      some (.obj { allOf := some [.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }] }) := by
    rw [inlineRefs.eq_def]
    have hlk : Registry.localRefLookup modularOrderSchema "#/$defs/posInt" =
        some (.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }) := by
      simp [modularOrderSchema, Registry.localRefLookup, Registry.parseSimpleDefRef]
    simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      hlk, hposInt, optMapOptH, Option.map]
    rfl
  have hbud : (checkInlineBudget (Registry.localRefLookup modularOrderSchema) 16 maxInlineBudget modularOrderSchema).isSome = true := by
    have hlk : Registry.localRefLookup modularOrderSchema "#/$defs/posInt" =
        some (.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }) := by
      simp [modularOrderSchema, Registry.localRefLookup, Registry.parseSimpleDefRef]
    have hposB : ∀ b, checkInlineBudget (Registry.localRefLookup modularOrderSchema) 15 (b + 1)
        (.obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }) = some b := by
      intro b; rw [checkInlineBudget.eq_def]; rfl
    have hrefB : ∀ b, checkInlineBudget (Registry.localRefLookup modularOrderSchema) 16 (b + 2)
        (.obj { ref := some "#/$defs/posInt" }) = some b := by
      intro b; rw [checkInlineBudget.eq_def]; simp [hlk, hposB, foldBudgetOpt]
    have hroot : checkInlineBudget (Registry.localRefLookup modularOrderSchema) 16 maxInlineBudget modularOrderSchema = some 4091 := by
      change checkInlineBudget (Registry.localRefLookup modularOrderSchema) 16 (4095 + 1)
        (.obj {
          defs := [("posInt", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) })]
          «type» := some [.object]
          properties := some [
            ("qty", .obj { ref := some "#/$defs/posInt" }),
            ("limit", .obj { ref := some "#/$defs/posInt" })
          ]
          required := some ["qty"]
        }) = some 4091
      rw [checkInlineBudget.eq_def]
      simp only [foldBudgetOpt, foldBudgetAssoc]
      have h1 : 4095 = 4093 + 2 := rfl
      have h2 : 4093 = 4091 + 2 := rfl
      rw [h1, hrefB, h2]
      simp only [foldBudgetAssoc]
      rw [hrefB]
      rfl
    rw [hroot]; rfl
  rw [inlineLocalDefs, hno, hbud]
  simp only [Bool.and_self, ↓reduceIte]
  change inlineRefs true (Registry.localRefLookup modularOrderSchema) 16
    (.obj {
      defs := [("posInt", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) })]
      «type» := some [.object]
      properties := some [
        ("qty", .obj { ref := some "#/$defs/posInt" }),
        ("limit", .obj { ref := some "#/$defs/posInt" })
      ]
      required := some ["qty"]
    }) = _
  rw [inlineRefs.eq_def]
  simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    optMapOptH, assocMapOptH, href, Option.map]

theorem inlineLocalDefs_modularOrder_eq :
    inlineLocalDefs modularOrderSchema = some inlinedOrderSchema := by
  unfold inlinedOrderSchema
  rw [inlineLocalDefs_modularOrder_val]

/-- **Verified `$defs`/`$ref` Inlining Equivalence**: compiling the inlined schema agrees 100%
with the full declarative specification on the original `$defs`/`$ref` schema! -/
theorem compiled_inlinedOrder_iff (v : Value) :
    evalCompiled (compilePure Specification.draft202012.vocabularies inlinedOrderSchema) v = true ↔
      Validates (singletonRegistry "https://example.com/order" Specification.draft202012 modularOrderSchema)
                (singletonCtx "https://example.com/order" Specification.draft202012)
                modularOrderSchema v :=
  evalCompiled_inlineLocalDefs_iff_validates
    (reg := singletonRegistry "https://example.com/order" Specification.draft202012 modularOrderSchema)
    (ctx := singletonCtx "https://example.com/order" Specification.draft202012)
    (baseUri := "https://example.com/order")
    (res := { baseUri := "https://example.com/order"
              spec := Specification.draft202012
              contents := .bool true
              schema := modularOrderSchema })
    (by simp [singletonRegistry, Std.HashMap.get?_eq_getElem?])
    rfl rfl rfl rfl rfl rfl
    inlineLocalDefs_modularOrder_eq v

/-- `simplify` now collapses the singleton `{"allOf": [posInt]}` wrappers emitted by
`inlineLocalDefs` directly into `posInt`! -/
theorem simplify_inlinedOrder_collapses_allOf :
    simplify inlinedOrderSchema = .obj {
      «type» := some [.object]
      properties := some [
        ("qty", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) }),
        ("limit", .obj { «type» := some [.integer], minimum := some (Decimal.ofInt 1) })
      ]
      required := some ["qty"]
    } := by
  unfold inlinedOrderSchema
  rw [inlineLocalDefs_modularOrder_val]
  simp only [simplify, bottomUp_obj_unfold, simplifyLocal, simplifyBoolLocal,
    pruneDeadKeywordsLocal, tightenBoundsLocal, Option.map, List.map]
  rfl

/-! ### 7. Semantic Equivalence Quotients (`SchemaQuot`, `SchemaQuotIn`, `TotalSchemaQuot`, Dialect Quotients) -/

/-- Literal equality in `SchemaQuot`: `⟦{"not": {"not": {"type": "integer"}}}⟧ = ⟦{"type": "integer"}⟧`. -/
theorem quot_not_not_integer_eq :
    SchemaQuot.mk (spec := Specification.draft202012) (mkNot (mkNot (mkType .integer))) =
    SchemaQuot.mk (mkType .integer) :=
  SchemaQuot.mk_not_not_eq rfl rfl

/-- Literal equality in `SchemaQuotIn` even for the **recursive `$ref: "#"` linked-list schema**! -/
theorem quotIn_not_not_linkedList_eq :
    SchemaQuotIn.mk (reg := listRegistry) (ctx := listRootCtx) (mkNot (mkNot linkedListSchema)) =
    SchemaQuotIn.mk linkedListSchema :=
  SchemaQuotIn.mk_not_not_eq rfl rfl

/-- Literal equality in `SchemaQuot` for the verified simplifier: `⟦simplifiedSchemaB⟧ = ⟦verboseSchemaA⟧`. -/
theorem quot_simplify_verboseA_eq :
    SchemaQuot.mk (spec := Specification.draft202012) simplifiedSchemaB =
    SchemaQuot.mk verboseSchemaA :=
  SchemaQuot.mk_simplify_eq verboseSchemaA rfl rfl (by decide) verboseSchemaA_noSub

/-- Literal equality in `SchemaQuotIn` for verified `$defs`/`$ref` inlining: `⟦inlinedOrderSchema⟧ = ⟦modularOrderSchema⟧`. -/
theorem quotIn_inlinedOrder_eq :
    SchemaQuotIn.mk (reg := singletonRegistry "https://example.com/order" Specification.draft202012 modularOrderSchema)
                    (ctx := singletonCtx "https://example.com/order" Specification.draft202012)
                    inlinedOrderSchema =
    SchemaQuotIn.mk modularOrderSchema :=
  SchemaQuotIn.mk_inlineLocalDefs_eq
    (baseUri := "https://example.com/order")
    (res := { baseUri := "https://example.com/order"
              spec := Specification.draft202012
              contents := .bool true
              schema := modularOrderSchema })
    (by simp [singletonRegistry, Std.HashMap.get?_eq_getElem?])
    rfl rfl rfl rfl rfl rfl
    inlineLocalDefs_modularOrder_eq

/-- Partial-order subsumption in `SchemaQuot`: `⟦integer⟧ ≤ ⟦number⟧` and `⟦multipleOf 6⟧ ≤ ⟦multipleOf 3⟧`. -/
theorem quot_integer_le_number :
    SchemaQuot.mk (spec := Specification.draft202012) (mkType .integer) ≤
    SchemaQuot.mk (mkType .number) :=
  integer_subsumes_number Specification.draft202012

theorem quot_multipleOf_6_le_3 :
    SchemaQuot.mk (spec := Specification.draft202012) (mkMultipleOf (Decimal.ofInt 6)) ≤
    SchemaQuot.mk (mkMultipleOf (Decimal.ofInt 3)) :=
  multipleOf_6_subsumes_3

/-- Literal equalities directly in the typed dialect quotients `Draft202012.SchemaQuot` and `V1.SchemaQuot`! -/
theorem draft202012_quot_simplify_eq :
    Draft202012.SchemaQuot.mk simplifiedDraftSchema =
    Draft202012.SchemaQuot.mk redundantDraftSchema :=
  Draft202012.SchemaQuot.mk_eq_mk redundantDraft_equiv_simplified

theorem v1_quot_simplify_eq :
    V1.SchemaQuot.mk simplifiedV1Literal =
    V1.SchemaQuot.mk redundantV1Literal :=
  V1.SchemaQuot.mk_eq_mk redundantV1Literal_equiv_simplified

/-- Boolean algebra operations on `TotalSchemaQuot` (even on a recursive `$ref: "#"` schema!). -/
def qLinkedList : TotalSchemaQuot listRegistry listRootCtx :=
  TotalSchemaQuot.ofGuarded linkedListSchema rfl linkedListGuarded

theorem qLinkedList_compl_compl :
    TotalSchemaQuot.compl rfl (TotalSchemaQuot.compl rfl qLinkedList) = qLinkedList :=
  TotalSchemaQuot.compl_compl rfl qLinkedList

/-- Algebraic rewriting via `rw` inside the `TotalSchemaQuot` Boolean algebra:
`¬(integer ∧ string) = (¬integer ∨ ¬string)`. -/
theorem totalQuot_deMorgan_example :
    let qInt : TotalSchemaQuot Registry.empty draft202012Ctx :=
      TotalSchemaQuot.ofGuarded (mkType .integer)
    let qStr : TotalSchemaQuot Registry.empty draft202012Ctx :=
      TotalSchemaQuot.ofGuarded (mkType .string)
    TotalSchemaQuot.compl rfl (TotalSchemaQuot.inf rfl qInt qStr) =
    TotalSchemaQuot.sup rfl (TotalSchemaQuot.compl rfl qInt) (TotalSchemaQuot.compl rfl qStr) :=
  TotalSchemaQuot.compl_inf rfl _ _

/-- Non-congruence directly on `SchemaQuot`: equal elements can diverge inside `unevaluatedProperties`. -/
theorem quot_non_congruence_check :
    let s1 : Schema := .obj { properties := some [("a", .bool true)] }
    let s2 : Schema := mkNot (mkNot s1)
    let ctxWrap (s : Schema) : Schema :=
      .obj { allOf := some [s], unevaluatedProperties := some (.bool false) }
    SchemaQuot.mk (spec := Specification.draft202012) s1 = SchemaQuot.mk s2 ∧
    SchemaQuot.mk (spec := Specification.draft202012) (ctxWrap s1) ≠ SchemaQuot.mk (ctxWrap s2) :=
  SchemaQuot.not_congruence_unevaluatedProperties

/-! ### 7b. Tier-3 Node-Table IR & Adversarial Safety Regression Guards -/

-- Single-node self-recursive `"$ref": "#"` must compile to Tier-3 `CompiledProgram`!
#guard (compileProgram Specification.draft202012.vocabularies linkedListSchema).isSome == true
#guard (CompiledValidator.fromValidator
  { registry := listRegistry, rootResource := listResource, rootCtx := listRootCtx }).isUsingTablePath == true

-- Mutually-recursive `$defs` binary tree must compile to Tier-3 `CompiledProgram`!
#guard (compileProgram Specification.draft202012.vocabularies binaryTreeSchema).isSome == true

-- Local `unevaluatedProperties` schema must compile to Tier-3 `CompiledProgram`!
#guard (compileProgram Specification.draft202012.vocabularies unevalNestedSchema).isSome == true

-- Tier-3 `evalProgram` returns exact results on recursive linked list instances!
#guard (CompiledValidator.fromValidator
  { registry := listRegistry, rootResource := listResource, rootCtx := listRootCtx }).isValidFast
  (.obj [("head", .num 1), ("tail", .obj [("head", .num 2)])]) == true
#guard (CompiledValidator.fromValidator
  { registry := listRegistry, rootResource := listResource, rootCtx := listRootCtx }).isValidFast
  (.obj [("head", .num 1), ("tail", .obj [("head", .str "bad")])]) == false

-- DoS-safe `Decimal.isMultipleOfB` (`3e-100000000`) & `Schema.parseNonNegNat?` (`0e-1000000000`)!
#guard (Decimal.ofInt 3).isMultipleOfB (Decimal.mk 3 100000000) == true
#guard (Decimal.ofInt 1).isMultipleOfB (Decimal.mk 3 100000000) == false
#guard Schema.parseNonNegNat? (.num (Decimal.mk 0 1000000000)) == some 0

-- Regex lone-surrogate & zero-state huge-quantifier safety!
#guard Regex.test "\\uD800" "\x00" == false
#guard Regex.test "[\\uD800-\\uDFFF]" "\x00" == false
#guard Regex.test "[^\\uD800-\\uDFFF]" "a" == true
#guard Regex.test "(){100000000}" "abc" == true
#guard Regex.test "(?:){100000000,}" "abc" == true
#guard Regex.test "(?=a)(a+)+b" "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac" == false

-- Decidable `checkJsonWF` agrees on `Lean.Json.parse` output!
#guard (match Lean.Json.parse "{\"a\": [1, true, {\"b\": \"ok\"}]}" with
  | .ok j => checkJsonWF j
  | .error _ => false) == true

/-! ### 7c. P2a: Spec-to-Fast-Path Bridge, CertifiedCompiledValidator & Standard Instances -/

-- Tier-1 direct `CertifiedCompiledValidator`
def ccvUser : CertifiedCompiledValidator Registry.empty Draft202012.defaultCtx literalUserSchema.toCore :=
  Draft202012.compileCertified literalUserSchema

#guard ccvUser.usingFastPath == true
#guard (match ccvUser.decide (.obj [("username", .str "ada_1"), ("score", .num (Decimal.mk 95 1))]) with
  | isTrue _ => true | isFalse _ => false) == true
#guard (match ccvUser.decide (.obj [("username", .str "1bad"), ("score", .num (Decimal.ofInt (-1)))]) with
  | isFalse _ => true | isTrue _ => false) == true
#guard (match Lean.Json.parse "{\"username\": \"ada_1\", \"score\": 9.5}" with
  | .ok j => match ccvUser.decodeValidatedJson Value j with
    | .ok vd => vd.rawJson == j
    | .error _ => false
  | .error _ => false) == true

-- Tier-3 Node-Table `CertifiedCompiledValidator` on recursive linkedListSchema!
def ccvLinkedList : CertifiedCompiledValidator listRegistry listRootCtx linkedListSchema :=
  CertifiedCompiledValidator.compile listRegistry listRootCtx linkedListSchema linkedListGuarded

#guard ccvLinkedList.usingFastPath == true
#guard (match ccvLinkedList.parseValidated (.obj [("head", .num 1), ("tail", .obj [("head", .num 2)])]) with
  | .ok _ => true | .error _ => false) == true
#guard (match ccvLinkedList.parseValidated (.obj [("head", .str "bad")]) with
  | .error errs => !errs.isEmpty | .ok _ => false) == true

-- Direct zero-copy `Draft202012.decodeValidatedJson` & `V1.decodeValidatedJson`
#guard (match Lean.Json.parse "42" with
  | .ok j => match Draft202012.decodeValidatedJson (draft202012% r#"{"type": "integer", "minimum": 0}"#) Nat j with
    | .ok vd => vd.value == 42
    | .error _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "\"hello\"" with
  | .ok j => match V1.decodeValidatedJson (v1% r#"{"type": "string", "minLength": 1}"#) String j with
    | .ok vd => vd.value == "hello"
    | .error _ => false
  | .error _ => false) == true

-- Built-in `HasDraft202012Schema` & `HasV1Schema` instances (primitive + container)
#guard (match Lean.Json.parse "{}" with
  | .ok j => match Draft202012.decodeChecked Unit j with | .ok () => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "null" with
  | .ok j => match Draft202012.decodeChecked Unit j with | .error (.validationErrors _) => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "[1, 2, 3]" with
  | .ok j => match Draft202012.decodeChecked (List Nat) j with | .ok [1, 2, 3] => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "[-1]" with
  | .ok j => match Draft202012.decodeChecked (List Nat) j with | .error (.validationErrors _) => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "[\"a\", \"b\"]" with
  | .ok j => match V1.decodeChecked (Array String) j with | .ok #["a", "b"] => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "null" with
  | .ok j => match V1.decodeChecked (Option Int) j with | .ok none => true | _ => false
  | .error _ => false) == true
#guard (match Lean.Json.parse "-7" with
  | .ok j => match V1.decodeChecked (Option Int) j with | .ok (some (-7)) => true | _ => false
  | .error _ => false) == true

-- Standard `ToJson` / `FromJson` / `DecidableEq` instances across core types
#guard (match Lean.fromJson? (α := Decimal) (Lean.toJson (Decimal.mk 314 2)) with
  | .ok d => d == Decimal.mk 314 2 | .error _ => false)
#guard (match Lean.fromJson? (α := JsonPointer) (Lean.toJson (JsonPointer.mk ["a", "b/c", "d~e"])) with
  | .ok p => p == JsonPointer.mk ["a", "b/c", "d~e"] | .error _ => false)
#guard (match Lean.fromJson? (α := SimpleType) (Lean.toJson SimpleType.integer) with
  | .ok t => t == SimpleType.integer | .error _ => false)
#guard (match Lean.fromJson? (α := Value) (Lean.toJson (Value.arr [.bool true, .num 5])) with
  | .ok v => v == Value.arr [.bool true, .num 5] | .error _ => false)
#guard (match Lean.fromJson? (α := Schema) (.bool true) with
  | .ok s => decide (s = Schema.bool true) | .error _ => false)
#guard (match Lean.fromJson? (α := Draft202012.Schema) (Lean.toJson literalUserSchema) with
  | .ok s => decide (s = literalUserSchema) | .error _ => false)
#guard (match Lean.fromJson? (α := V1.Schema) (Lean.toJson literalV1EventSchema) with
  | .ok s => decide (s = literalV1EventSchema) | .error _ => false)
#guard (decide (literalUserSchema = literalUserSchema) == true)
#guard (decide (literalV1EventSchema = literalV1EventSchema) == true)
#guard (decide (DialectSchema.draft202012 literalUserSchema = DialectSchema.draft202012 literalUserSchema) == true)
#guard (decide ((DecodeError.runtimeError "x") = (DecodeError.runtimeError "x")) == true)

/-! ### 7d. P2b: Generalized Theorems, Recursive Dialect Agreement, Annotation Congruence & Hardened `Guarded` -/

-- All 14 Unicode general-category range tables are KERNEL-PROVED `RangesSorted` in `Unicode.lean`
-- (`letterRanges_sorted` .. `otherRanges_sorted`), proving `inRanges` binary search exact!
theorem unicode_letter_exact (c : Char) :
    Unicode.inRanges Unicode.letterRanges c = true ↔
      ∃ (i : Nat) (hi : i < Unicode.letterRanges.size),
        Unicode.letterRanges[i].1 ≤ c.val ∧ c.val ≤ Unicode.letterRanges[i].2 :=
  Unicode.inRanges_iff Unicode.letterRanges Unicode.letterRanges_sorted c

/-- **Recursive Draft 2020-12 ↔ v1 Dialect Agreement** on the self-recursive `"$ref": "#"` linked-list
schema — discharged by `by decide` (pure structural `noDialectSwitch`), unified with `singletonRegistry`! -/
theorem linkedList_draft202012_iff_v1 (v : Value) :
    Validates (singletonRegistry listUri Specification.draft202012 linkedListSchema)
              (singletonCtx listUri Specification.draft202012) linkedListSchema v ↔
    Validates (singletonRegistry listUri Specification.v1 linkedListSchema)
              (singletonCtx listUri Specification.v1) linkedListSchema v :=
  recursive_draft202012_iff_v1 listUri linkedListSchema v (by decide) (by decide) (by decide)

/-- **Recursive Draft 2020-12 ↔ v1 Dialect Agreement** on the mutually-recursive `#/$defs/...`
binary-tree schema — all 3 hypotheses discharged directly by `by decide`! -/
theorem binaryTree_draft202012_iff_v1 (v : Value) :
    Validates (singletonRegistry "https://example.com/tree" Specification.draft202012 binaryTreeSchema)
              (singletonCtx "https://example.com/tree" Specification.draft202012) binaryTreeSchema v ↔
    Validates (singletonRegistry "https://example.com/tree" Specification.v1 binaryTreeSchema)
              (singletonCtx "https://example.com/tree" Specification.v1) binaryTreeSchema v :=
  recursive_draft202012_iff_v1 "https://example.com/tree" binaryTreeSchema v
    (by decide) (by decide) (by decide)

/-- **Positive Annotation-Aware Congruence inside `unevaluatedProperties: false` AND an embedded `$id`
frame** (enabled by weakening `C.noId` to `C.noDialectSwitch`!): replacing
`{"not": {"not": {"type": "integer"}}}` with `{"type": "integer"}` is a **literal `=`** in `AnnotSchemaQuot`! -/
theorem annotQuot_not_not_int_in_unevalProps :
    let ctx : SchemaCtx :=
      .frame (ObjFrame.allOf
        { id := some "https://example.com/sub", unevaluatedProperties := some (.bool false) }
        []
        [.obj { properties := some [("a", .bool true)] }]) .hole
    AnnotSchemaQuot.mk (spec := Specification.draft202012) (ctx.plug (mkNot (mkNot (mkType .integer)))) =
    AnnotSchemaQuot.mk (ctx.plug (mkType .integer)) :=
  AnnotSchemaQuot.congr_ctx _ rfl (AnnotSchemaQuot.mk_not_not_eq_of_emitsNoEvalAnnots rfl (by decide))

/-- Strict separation between `SchemaQuot` and `AnnotSchemaQuot`: `{"properties": {"a": true}}` and
its double negation are equal in `SchemaQuot`, yet **strictly distinct** in `AnnotSchemaQuot`. -/
theorem annotQuot_strict_refinement :
    let propA : Schema := .obj { properties := some [("a", .bool true)] }
    AnnotSchemaQuot.mk (spec := Specification.draft202012) propA ≠
    AnnotSchemaQuot.mk (mkNot (mkNot propA)) :=
  AnnotSchemaQuot.properties_ne_not_not

/-- **Generalized `enum_eqv_subset_subsumes`**: `{"enum": [1.0]}` is subsumed by `{"enum": [1, "a"]}`! -/
theorem enum_eqv_subset_example :
    SchemaSubsumes Specification.draft202012
      (mkEnum [.num (Decimal.mk 10 1)])
      (mkEnum [.num (Decimal.ofInt 1), .str "a"]) :=
  enum_eqv_subset_subsumes Specification.draft202012 fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact ⟨.num (Decimal.ofInt 1), List.mem_cons_self, by rw [Value.eqv.eq_def]; decide⟩

/-- **Multi-level nested `Draft202012.Schema` helper definitions** (with `minLength := some 1` and
multiple properties) discharged automatically by hardened `jsonschema_wf`! -/
def nestedDraftLeaf : Draft202012.Schema :=
  .obj { «type» := some (.single .string), minLength := some 1 }
def nestedDraftMid : Draft202012.Schema :=
  .obj { «type» := some (.single .array), items := some nestedDraftLeaf }
def nestedDraftTop : Draft202012.Schema :=
  .obj {
    «type» := some (.single .object)
    properties := some [("id", .obj { «type» := some (.single .integer) }), ("tags", nestedDraftMid)]
  }

def autoNestedGuarded : Guarded Registry.empty draft202012Ctx nestedDraftTop.toCore := by
  jsonschema_wf

/-- **Multi-goal `jsonschema_wf` test**: isolating the main goal via `focus` allows `jsonschema_wf`
to succeed even when multiple goals are open simultaneously! -/
def multiGoalGuarded :
    Guarded Registry.empty draft202012Ctx nestedDraftLeaf.toCore ×
    Guarded Registry.empty draft202012Ctx nestedDraftTop.toCore := by
  constructor
  · jsonschema_wf
  · jsonschema_wf

/-- **Root-`$id` schema inside `TotalSchema` & `TotalSchemaQuot`** in 2 lines via
`sameSemCtx_enterSubschema_of_matching_id`! -/
def rootIdSchema : Schema :=
  .obj { id := some "https://example.com/root", «type» := some [.integer] }

def rootIdCtx : EvalCtx :=
  singletonCtx "https://example.com/root" Specification.draft202012

def totalRootIdSchema : TotalSchema Registry.empty rootIdCtx :=
  TotalSchema.ofGuardedSameCtx rootIdSchema
    (sameSemCtx_enterSubschema_of_matching_id Registry.empty rootIdCtx [] rfl (by decide) rfl
      (by simp [rootIdCtx, singletonCtx, DynamicScope.singleton, DynamicScope.push]))
    (by jsonschema_wf)

/-- **One-line Multi-Resource Guarded Recursion** via `Guarded.of_multiRegistry`:
resource A references resource B, and resource B references resource A! -/
def multiUriA : String := "https://example.com/a"
def multiUriB : String := "https://example.com/b"
def multiSchemaA : Schema := .obj { «type» := some [.object], properties := some [("b", .obj { ref := some multiUriB })] }
def multiSchemaB : Schema := .obj { «type» := some [.object], properties := some [("a", .obj { ref := some multiUriA })] }
def multiEntries : List (String × Schema) := [(multiUriA, multiSchemaA), (multiUriB, multiSchemaB)]

def multiResourceGuarded :
    Guarded (multiRegistry Specification.draft202012 multiEntries)
            (singletonCtx multiUriA Specification.draft202012) multiSchemaA :=
  Guarded.of_multiRegistry Specification.draft202012 multiEntries multiUriA multiSchemaA 4
    (by decide) List.mem_cons_self (by decide)

#guard (validateCertified (multiRegistry Specification.draft202012 multiEntries)
  (singletonCtx multiUriA Specification.draft202012) multiSchemaA
  (.obj [("b", .obj [("a", .obj [])])]) multiResourceGuarded).isValid == true
#guard (validateCertified (multiRegistry Specification.draft202012 multiEntries)
  (singletonCtx multiUriA Specification.draft202012) multiSchemaA
  (.obj [("b", .obj [("a", .num 42)])]) multiResourceGuarded).isValid == false

/-! ### 7e. P2 Audit Regression & End-to-End Instantiation Tests -/

structure AuditPerson where
  name : String
  age : Nat
  deriving Repr, DecidableEq, Lean.FromJson

def auditPersonSchema : Draft202012.Schema := draft202012% r#"{
  "type": "object",
  "properties": {
    "name": { "type": "string", "minLength": 1 },
    "age": { "type": "integer", "minimum": 0, "maximum": 100 }
  },
  "required": ["name", "age"],
  "additionalProperties": false
}"#

-- C1: `Value.toJson` is first-wins (matching `Value.lookupField`), AND `decodeAs`/`decodeValidated`
-- cleanly reject duplicate-key `Value.obj` inputs so validation and decoding can never disagree!
def dupAgeVal : Value :=
  .obj [("name", .str "Ada"), ("age", .num (Decimal.ofNat 30)), ("age", .num (Decimal.ofNat 999))]
#guard (match dupAgeVal.toJson.getObjVal? "age" with | .ok (.num n) => n == ⟨30, 0⟩ | _ => false)
#guard (match Draft202012.decodeAs auditPersonSchema AuditPerson dupAgeVal with
  | .error (.runtimeError _) => true | _ => false)
#guard (match Draft202012.decodeValidated auditPersonSchema AuditPerson dupAgeVal with
  | .error (.runtimeError _) => true | _ => false)

-- H1: Self-contained `unevaluatedProperties` schema activates Tier 3 fast path in
-- `CertifiedCompiledValidator.compile` EVEN under `Registry.empty`!
#guard (CertifiedCompiledValidator.compile Registry.empty draft202012Ctx unevalNestedSchema (by jsonschema_wf)).usingFastPath == true

theorem unevalNested_certified_uses_fastPath {p : CompiledProgram}
    (hp : compileProgram draft202012Ctx.spec.vocabularies unevalNestedSchema = some p) :
    (CertifiedCompiledValidator.compile Registry.empty draft202012Ctx unevalNestedSchema (by jsonschema_wf)).usingFastPath = true :=
  CertifiedCompiledValidator.compile_usingFastPath_of_selfContained_table
    Registry.empty draft202012Ctx unevalNestedSchema (by jsonschema_wf) (by decide) (by decide) hp

-- H2: End-to-end instantiation of `Draft202012.compile_isValidFast_iff_validates` on BOTH a pure
-- schema AND a recursive Tier-3 schema on `defaultRegistry` (zero `standardMetaschemas` unfolding)!
theorem literalUser_compile_isValidFast_iff (v : Value) :
    (Draft202012.compile literalUserSchema).isValidFast v = true ↔
      let val := Draft202012.validator literalUserSchema
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  Draft202012.compile_isValidFast_iff_validates literalUserSchema v _ _
    (Draft202012.compile_isUsingFastPath_of_pure literalUserSchema _ _
      (by simp [literalUserSchema, Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
                Draft202012.Schema.toCore_bool,
                Schema.mayNeedAnnotations, Schema.objMayNeedAnnotations, Schema.optMayNeed,
                Schema.optListMayNeed, Schema.optAssocMayNeed, Schema.assocMayNeed])
      (by simp [literalUserSchema, Draft202012.Schema.toCore_obj_unfold, Draft202012.Schema.toCoreObj,
                Draft202012.Schema.toCore_bool,
                noSubVocabSwitch, noVocabSwitch_bool, noVocabSwitch_obj_unfold, optBool]))

#guard (compileProgram Draft202012.specification.vocabularies literalRecList.toCore).isSome == true

theorem literalRecList_compile_isValidFast_iff {p : CompiledProgram}
    (hp : compileProgram Draft202012.specification.vocabularies literalRecList.toCore = some p)
    (v : Value) :
    (Draft202012.compile literalRecList).isValidFast v = true ↔
      let val := Draft202012.validator literalRecList
      Spec.Validates val.registry val.rootCtx val.rootResource.schema v :=
  Draft202012.compile_isValidFast_iff_validates literalRecList v _ _
    (Draft202012.compile_isUsingFastPath_of_table literalRecList _ _
      (by simp [literalRecList, DialectSchema.toValue, Draft202012.Schema.toValue, Resource.getSchemaUri?,
                emitOptFields, optMapSize, Value.lookupField])
      hp)

-- H3: `normalizeIntegralJson` converts `1.0` to `1` so `Lean.FromJson Nat` succeeds cleanly!
#guard (match Draft202012.decodeChecked Nat (normalizeIntegralJson (.num ⟨10, 1⟩)) with
  | .ok n => n == 1 | .error _ => false)

-- H4 + M2: `decodeValidatedJsonWF` (direct `JsonWF` proof) AND rejecting malformed `Lean.Json.obj`!
def unsortedJsonObj : Lean.Json :=
  .obj ⟨⟨.inner 2 "a" (.num ⟨1, 0⟩) (.inner 1 "z" (.num ⟨2, 0⟩) .leaf .leaf) .leaf⟩⟩
#guard checkJsonWF unsortedJsonObj == false
#guard (match (Draft202012.compileCertified auditPersonSchema).decodeValidatedJson AuditPerson unsortedJsonObj with
  | .error (.runtimeError _) => true | _ => false)
#guard (match (Draft202012.compileCertified auditPersonSchema).decodeValidatedJsonWF AuditPerson
    (Lean.Json.mkObj [("name", .str "Ada"), ("age", .num ⟨36, 0⟩)])
    (JsonWF_mkObj fun p hp => by
      simp at hp
      rcases hp with rfl | rfl
      · exact JsonWF_str _
      · exact JsonWF_num _) with
  | .ok vd => vd.value == { name := "Ada", age := 36 } | .error _ => false)

-- L3: Built-in `HasDraft202012Schema` & `HasV1Schema` for `Decimal`, `SimpleType`, `JsonPointer`!
#guard (match Draft202012.decodeChecked Decimal (.num ⟨314, 2⟩) with
  | .ok d => d == Decimal.mk 314 2 | .error _ => false)
#guard (match V1.decodeChecked SimpleType (.str "integer") with
  | .ok t => t == .integer | .error _ => false)
#guard (match Draft202012.decodeChecked JsonPointer (.str "/a/b~1c") with
  | .ok p => p == JsonPointer.mk ["a", "b/c"] | .error _ => false)

/-! ### 8. Formal Axiom Audit (Must show ONLY standard Lean axioms; ZERO `sorryAx` or `ofReduceBool`) -/

#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isUsingFastPath_of_pure
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isUsingFastPath_of_inlined
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isUsingFastPath_of_table
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isUsingFastPath_of_selfContained_table
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValid_total
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValidFast_iff_validates
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValidJson_total
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValidJsonFast_iff_validates
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.compile
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.compile_usingFastPath_of_pure
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.compile_usingFastPath_of_selfContained_table
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.decide
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.decideJson
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.parseValidated
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.parseValidated_err_nonempty
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.decodeValidated
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.decodeValidatedJsonWF
#print axioms Jsonschema.Eval.CertifiedCompiledValidator.decodeValidatedJson
#print axioms Jsonschema.Eval.decodeValidatedJson
#print axioms Jsonschema.Eval.Validator.decodeAs_sound
#print axioms Jsonschema.Eval.Validator.decodeJsonAs_sound
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_decodeAs_sound
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_decodeJsonAs_sound
#print axioms Jsonschema.Optimize.evalProgram_iff_validates_of_selfContained
#print axioms Jsonschema.Optimize.wellFormed_ofJson_of_jsonWF
#print axioms Jsonschema.Optimize.JsonWF_normalizeIntegralJson
#print axioms Jsonschema.Optimize.ofJson_normalizeIntegralJson_eqv
#print axioms Jsonschema.Draft202012.compile_isValid_sound
#print axioms Jsonschema.Draft202012.compile_isValidJson_sound
#print axioms Jsonschema.Draft202012.compile_isUsingFastPath_of_pure
#print axioms Jsonschema.Draft202012.compile_isUsingFastPath_of_inlined
#print axioms Jsonschema.Draft202012.compile_isUsingFastPath_of_table
#print axioms Jsonschema.Draft202012.compile_isValid_total
#print axioms Jsonschema.Draft202012.compile_isValidFast_iff_validates
#print axioms Jsonschema.Draft202012.compile_isValidJson_total
#print axioms Jsonschema.Draft202012.compile_isValidJsonFast_iff_validates
#print axioms Jsonschema.Draft202012.decodeAs_sound
#print axioms Jsonschema.Draft202012.decodeJsonAs_sound
#print axioms Jsonschema.Draft202012.decodeChecked_sound
#print axioms Jsonschema.Draft202012.decodeCheckedWithRegistry_sound
#print axioms Jsonschema.V1.compile_isValid_sound
#print axioms Jsonschema.V1.compile_isValidJson_sound
#print axioms Jsonschema.V1.compile_isUsingFastPath_of_pure
#print axioms Jsonschema.V1.compile_isUsingFastPath_of_inlined
#print axioms Jsonschema.V1.compile_isUsingFastPath_of_table
#print axioms Jsonschema.V1.compile_isValid_total
#print axioms Jsonschema.V1.compile_isValidFast_iff_validates
#print axioms Jsonschema.V1.compile_isValidJson_total
#print axioms Jsonschema.V1.compile_isValidJsonFast_iff_validates
#print axioms Jsonschema.V1.decodeAs_sound
#print axioms Jsonschema.V1.decodeJsonAs_sound
#print axioms Jsonschema.V1.decodeChecked_sound
#print axioms Jsonschema.V1.decodeCheckedWithRegistry_sound

#print axioms Jsonschema.Spec.evaluatesTo_det
#print axioms Jsonschema.Spec.evaluatesTo_invalid_no_annots
#print axioms Jsonschema.Spec.evaluatesTo_valid_no_errors
#print axioms Jsonschema.Spec.validates_schemaPointer_irrel
#print axioms Jsonschema.Spec.validates_of_value_eqv
#print axioms Jsonschema.Spec.draft202012_iff_v1_of_selfContained
#print axioms Jsonschema.Spec.inPlaceStep_terminates
#print axioms Jsonschema.Spec.Guarded.of_locallyGuarded
#print axioms Jsonschema.Spec.Guarded.of_singleton
#print axioms Jsonschema.Eval.evalGuarded_valid_iff
#print axioms Jsonschema.Eval.decodeValidated
#print axioms Jsonschema.Optimize.evalFastNoAnnot_iff_validates
#print axioms Jsonschema.Optimize.simplify_validates_iff
#print axioms Jsonschema.Optimize.inlineLocalDefs_iff_validates
#print axioms Jsonschema.Optimize.evalCompiled_iff_validates
#print axioms Jsonschema.Optimize.evalCompiledJson_iff_validates
#print axioms Jsonschema.Optimize.evalCompiled_inlineLocalDefs_iff_validates
#print axioms Jsonschema.Optimize.evalProgram_iff_validates
#print axioms Jsonschema.Optimize.simplifyForCompile_evalFast_eq
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_fast_iff_validates
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_inlined_iff_validates
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_table_iff_validates
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValid_sound
#print axioms Jsonschema.Optimize.CompiledValidator.fromValidator_isValidJson_sound
#print axioms Jsonschema.Optimize.evalCompiledJson_eq
#print axioms Jsonschema.Optimize.checkJsonWF_sound
#print axioms Jsonschema.Decimal.beqFast_iff_eqv
#print axioms Jsonschema.Decimal.bleFast_iff_le
#print axioms Jsonschema.Decimal.bltFast_iff_lt
#print axioms Jsonschema.Decimal.isIntegerB_iff
#print axioms Jsonschema.Decimal.isMultipleOfB_iff
#print axioms Jsonschema.Decimal.pow10Mod_eq
#print axioms Jsonschema.Value.allUniqueFast_eq_allUnique
#print axioms Jsonschema.Value.eqvB_iff_eqv
#print axioms Jsonschema.Theorems.validates_not_not_iff
#print axioms Jsonschema.Theorems.validates_deMorgan_allOf_iff
#print axioms Jsonschema.Theorems.validates_ifThenElse_iff
#print axioms Jsonschema.Theorems.not_not_breaks_unevaluatedProperties
#print axioms Jsonschema.Theorems.oneOf_dup_unsat
#print axioms Jsonschema.Theorems.type_all_six_equiv_true
#print axioms Jsonschema.Theorems.multipleOf_div_subsumes
#print axioms Jsonschema.Theorems.validatesClosed_of_decimal_eqv
#print axioms Jsonschema.Theorems.validatesClosed_of_obj_perm
#print axioms Jsonschema.Theorems.SchemaQuotIn.ext
#print axioms Jsonschema.Theorems.SchemaQuotIn.extension_injective
#print axioms Jsonschema.Theorems.SchemaQuotIn.le_antisymm
#print axioms Jsonschema.Theorems.SchemaQuotIn.mk_not_not_eq
#print axioms Jsonschema.Theorems.SchemaQuotIn.mk_inlineLocalDefs_eq
#print axioms Jsonschema.Theorems.SchemaQuot.not_congruence_unevaluatedProperties
#print axioms Jsonschema.Theorems.TotalSchemaQuot.compl_inf
#print axioms Jsonschema.Theorems.TotalSchemaQuot.inf_sup_left
#print axioms Jsonschema.Theorems.TotalSchemaQuot.ite_eq_inf_sup
#print axioms Jsonschema.Draft202012.SchemaQuot.mk_simplify_eq
#print axioms Jsonschema.V1.SchemaQuot.mk_simplify_eq
#print axioms Jsonschema.Draft202012.Schema.fromValue_toValue
#print axioms Jsonschema.V1.Schema.fromValue_toValue
#print axioms Jsonschema.DialectSchema.fromValue_toValue
#print axioms Jsonschema.Draft202012.simplify_equiv
#print axioms Jsonschema.V1.simplify_equiv
#print axioms ProofTests.linkedListGuarded
#print axioms ProofTests.autoLinkedListGuarded
#print axioms ProofTests.autoBinaryTreeGuarded
#print axioms ProofTests.autoLiteralRecListGuarded
#print axioms ProofTests.literalUserSchema
#print axioms ProofTests.literalV1EventSchema
#print axioms ProofTests.redundantDraft_equiv_simplified
#print axioms ProofTests.redundantV1Literal_equiv_simplified
#print axioms ProofTests.compiled_inlinedOrder_iff
#print axioms ProofTests.verboseA_iff_simplifiedB_202012
#print axioms ProofTests.typedDraft202012_roundtrip
#print axioms ProofTests.typedV1_compiled_iff
#print axioms ProofTests.not_not_integer_equiv
#print axioms ProofTests.not_not_linkedList_validates_iff
#print axioms ProofTests.nested_value_eqv_uneval_example
#print axioms ProofTests.dialect_agreement_uneval_example
#print axioms ProofTests.non_congruence_not_not_confirmed
#print axioms ProofTests.quot_not_not_integer_eq
#print axioms ProofTests.quotIn_not_not_linkedList_eq
#print axioms ProofTests.quotIn_inlinedOrder_eq
#print axioms ProofTests.qLinkedList_compl_compl
#print axioms ProofTests.totalQuot_deMorgan_example
#print axioms ProofTests.quot_non_congruence_check
#print axioms Jsonschema.Value.uniqueKeys_of_perm
#print axioms Jsonschema.Value.checkWellFormed_iff
#print axioms Jsonschema.Value.ofJson_toJson_eqv
#print axioms Jsonschema.JsonPointer.parse_toString
#print axioms Jsonschema.JsonPointer.toString_injective
#print axioms Jsonschema.JsonPointer.fromJson?_toJson
#print axioms Jsonschema.JsonPointer.resolve_eqv_of_eqv
#print axioms Jsonschema.JsonPointer.resolve_of_eqv
#print axioms Jsonschema.Uri.stripFragment_idempotent
#print axioms Jsonschema.Unicode.checkRangesSorted_sound
#print axioms Jsonschema.Unicode.letterRanges_sorted
#print axioms Jsonschema.Unicode.otherRanges_sorted
#print axioms Jsonschema.Unicode.inRanges_iff
#print axioms Jsonschema.Spec.evaluatesTo_invalid_nonempty_errors
#print axioms Jsonschema.Spec.evaluatesTo_errors_isEmpty_iff_valid
#print axioms Jsonschema.Spec.validates_dialect_irrel_of_refAgree
#print axioms Jsonschema.Spec.refDialectAgree_of_multi
#print axioms Jsonschema.Spec.refDialectAgree_of_single
#print axioms Jsonschema.Spec.refDialectAgree_mkRecursiveRegistry
#print axioms Jsonschema.Spec.draft202012_iff_v1_recursive
#print axioms Jsonschema.Spec.SchemaAnnotEquivIn.congr_obj
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.congr_obj
#print axioms Jsonschema.Spec.SchemaAnnotEquivAll.congr_obj
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.congr_ctx
#print axioms Jsonschema.Spec.SchemaAnnotEquivAll.congr_ctx
#print axioms Jsonschema.Spec.SchemaAnnotEquivAll.allOf_perm
#print axioms Jsonschema.Spec.SchemaAnnotEquivAll.anyOf_perm
#print axioms Jsonschema.Spec.SchemaAnnotEquivAll.oneOf_perm
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.allOf_true
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.anyOf_false
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.allOf_idem
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.anyOf_idem
#print axioms Jsonschema.Spec.SchemaAnnotEquivIn.not_not_of_noEvalAnnots
#print axioms Jsonschema.Spec.evalFuel_emitsNoEvalAnnots
#print axioms Jsonschema.Spec.SchemaAnnotEquiv.not_not_of_emitsNoEvalAnnots
#print axioms Jsonschema.Spec.Guarded.of_multiResource
#print axioms Jsonschema.Spec.Guarded.of_multiRegistry
#print axioms Jsonschema.Theorems.validates_allOf_perm_iff
#print axioms Jsonschema.Theorems.validates_anyOf_perm_iff
#print axioms Jsonschema.Theorems.validates_oneOf_perm_iff
#print axioms Jsonschema.Theorems.validates_deMorgan_allOf_uncond
#print axioms Jsonschema.Theorems.validates_deMorgan_anyOf_uncond
#print axioms Jsonschema.Theorems.validates_allOf_append_iff
#print axioms Jsonschema.Theorems.validates_anyOf_append_iff
#print axioms Jsonschema.Theorems.validates_allOf_anyOf_distrib_iff
#print axioms Jsonschema.Theorems.validates_anyOf_allOf_distrib_iff
#print axioms Jsonschema.Theorems.validates_allOf_false_iff
#print axioms Jsonschema.Theorems.validates_anyOf_true_iff
#print axioms Jsonschema.Theorems.validates_oneOf_false_iff
#print axioms Jsonschema.Theorems.validates_oneOf_true_iff_not
#print axioms Jsonschema.Theorems.enum_eqv_subset_subsumes
#print axioms Jsonschema.Theorems.AnnotSchemaQuot.congr_ctx
#print axioms Jsonschema.Theorems.AnnotSchemaQuot.properties_ne_not_not
#print axioms ProofTests.unicode_letter_exact
#print axioms ProofTests.linkedList_draft202012_iff_v1
#print axioms ProofTests.binaryTree_draft202012_iff_v1
#print axioms ProofTests.annotQuot_not_not_int_in_unevalProps
#print axioms ProofTests.annotQuot_strict_refinement
#print axioms ProofTests.enum_eqv_subset_example
#print axioms ProofTests.autoNestedGuarded
#print axioms ProofTests.multiGoalGuarded
#print axioms ProofTests.totalRootIdSchema
#print axioms ProofTests.multiResourceGuarded
#print axioms ProofTests.unevalNested_certified_uses_fastPath
#print axioms ProofTests.literalUser_compile_isValidFast_iff
-- Regression checks from final adversarial audit:
-- 1. Lone high surrogate immediately followed by braced `\u{...}` compiles cleanly (no hex parse error).
#guard (Regex.compile "\\uD800\\u{61}").isOk == true
#guard (Regex.compile "[\\uD800\\u{61}]").isOk == true
#guard Regex.test "[\\uD800\\u{61}]" "a" == true
-- 2. Raw AST `.repeat body min (some m) _` with `min > m` compiles to an unsatisfiable NFA (matching `matchStep`).
#guard (match Regex.compileNfa (.repeat (.char 'a') 3 (some 1) true) false with
        | some nfa => !Regex.runNfa nfa "" && !Regex.runNfa nfa "aaa"
        | none => false)
-- 3. `decodeJsonAs` rejects malformed (unsorted) `Lean.Json.obj` at runtime (closing the `JsonWF` TCB seam).
#guard (match Draft202012.decodeJsonAs (.bool true) Lean.Json unsortedJsonObj with
        | .error (.runtimeError _) => true
        | _ => false)
#guard (match (Draft202012.validator (.bool true)).decodeJsonAs Lean.Json unsortedJsonObj with
        | .error (.runtimeError _) => true
        | _ => false)

#print axioms Jsonschema.Optimize.JsonWF_toJson
#print axioms Jsonschema.Optimize.JsonWF_mkObj
#print axioms Jsonschema.Optimize.simplifyForCompile_validates_iff
#print axioms ProofTests.literalRecList_compile_isValidFast_iff

end ProofTests
