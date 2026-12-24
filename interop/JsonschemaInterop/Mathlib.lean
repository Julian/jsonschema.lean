module

public import Jsonschema
public import JsonschemaInterop.Theory.DialectAgree
public import JsonschemaInterop.Theory.Theorems
public import JsonschemaInterop.Theory.Quotient
public import JsonschemaInterop.Theory.Sat
public import JsonschemaInterop.Theory.MetaAdequacy
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.SymmDiff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Mathlib Interoperability Bridge for `Jsonschema`

Connects the zero-dependency `Jsonschema` library to Mathlib's standard algebraic, order-theoretic,
cardinality, and arithmetic abstractions:

1. **Order Theory & `OrderEmbedding`s**:
   - Diamond-free `PartialOrder`, `BoundedOrder`, and `Nontrivial` instances on
     `SchemaQuotIn reg ctx`, `SchemaQuot spec`, `Draft202012.SchemaQuot`, `V1.SchemaQuot`, and
     unconditionally on `TotalSchemaQuot reg ctx`.
   - Order embeddings `↪o` into `Set Value` and between quotient hierarchies.
2. **Mathlib `BooleanAlgebra` on `TotalSchemaQuot reg ctx`, `Draft202012TotalQuot`, & `V1TotalQuot`**:
   - Direct `BooleanAlgebra` instances (giving `⊤`, `⊥`, `⊓`, `⊔`, `ᶜ`, `\`, `⇨`, `∆` / `symmDiff`,
     `Finset.inf`, `Finset.sup`) with `@[simp]` bridge lemmas back to `.validates`.
   - Injective `BoundedLatticeHom` embeddings into `Set Value`, plus identities showing Mathlib's
     `symmDiff` (`a ∆ b`) is binary `oneOf` and Heyting implication (`a ⇨ b`) is `if a then b`.
   - **Cantor Impossibility Theorems** (`not_exists_all_lub_totalSchemaQuot` &
     `not_completeLattice_extending_order`): `TotalSchemaQuot` is a countable infinite atomic
     Boolean algebra and therefore provably admits NO `CompleteLattice` extending its semantic
     subsumption order!
3. **Exact Rational Arithmetic (`Decimal.toRat : Decimal → ℚ`) & `Preorder Decimal`**:
   - Proves `Decimal.eqv`, `Decimal.le`, `Decimal.lt`, `Decimal.isMultipleOf`, and
     `Decimal.isInteger` agree identically with `ℚ`, plus `@[simp]` `toRat_*` lemmas and
     `Preorder Decimal`.
4. **`Fintype SimpleType` & `Finset` Bridges**:
   - `Fintype SimpleType` (`Fintype.card SimpleType = 7`), `Set Value` views, and `Finset`
     subsumption lemmas for `type` and `required`.
-/

@[expose] public section

namespace JsonschemaInterop.Mathlib

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval
open Jsonschema.Optimize Jsonschema.Theorems

/-! ### 1. `Set Value` Views of JSON Schema Validation -/

/-- The set of JSON values accepted by `s` in `(reg, ctx)`. -/
def validatesSetIn (reg : Registry) (ctx : EvalCtx) (s : Schema) : Set Value :=
  { v | Validates reg ctx s v }

/-- The set of JSON values accepted by a closed schema `s` under `spec`. -/
def validatesSet (spec : Specification) (s : Schema) : Set Value :=
  { v | ValidatesClosed spec s v }

@[simp]
theorem mem_validatesSetIn {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value} :
    v ∈ validatesSetIn reg ctx s ↔ Validates reg ctx s v :=
  Iff.rfl

@[simp]
theorem mem_validatesSet {spec : Specification} {s : Schema} {v : Value} :
    v ∈ validatesSet spec s ↔ ValidatesClosed spec s v :=
  Iff.rfl

theorem schemaSubsumesIn_iff_subset {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema} :
    SchemaSubsumesIn reg ctx s1 s2 ↔ validatesSetIn reg ctx s1 ⊆ validatesSetIn reg ctx s2 :=
  Iff.rfl

theorem schemaEquivIn_iff_set_eq {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema} :
    SchemaEquivIn reg ctx s1 s2 ↔ validatesSetIn reg ctx s1 = validatesSetIn reg ctx s2 :=
  ⟨fun h => Set.ext h, fun h v => by rw [← mem_validatesSetIn, h, mem_validatesSetIn]⟩

theorem schemaSubsumes_iff_subset {spec : Specification} {s1 s2 : Schema} :
    SchemaSubsumes spec s1 s2 ↔ validatesSet spec s1 ⊆ validatesSet spec s2 :=
  Iff.rfl

theorem schemaEquiv_iff_set_eq {spec : Specification} {s1 s2 : Schema} :
    SchemaEquiv spec s1 s2 ↔ validatesSet spec s1 = validatesSet spec s2 :=
  ⟨fun h => Set.ext h, fun h v => by rw [← mem_validatesSet, h, mem_validatesSet]⟩

/-! ### 2. `PartialOrder`, `BoundedOrder`, `Nontrivial`, and `OrderEmbedding` on Schema Quotients -/

section SchemaQuotInOrder

variable (reg : Registry) (ctx : EvalCtx)

instance instPartialOrderSchemaQuotIn : PartialOrder (SchemaQuotIn reg ctx) where
  le := SchemaQuotIn.le
  le_refl := SchemaQuotIn.le_refl
  le_trans _ _ _ := SchemaQuotIn.le_trans
  le_antisymm _ _ := SchemaQuotIn.le_antisymm

instance instBoundedOrderSchemaQuotIn : BoundedOrder (SchemaQuotIn reg ctx) where
  top := SchemaQuotIn.top
  bot := SchemaQuotIn.bot
  le_top := SchemaQuotIn.le_top
  bot_le := SchemaQuotIn.bot_le

instance : Nontrivial (SchemaQuotIn reg ctx) :=
  ⟨⟨⊥, ⊤, SchemaQuotIn.bot_ne_top reg ctx⟩⟩

/-- Order-embedding of `SchemaQuotIn reg ctx` into the powerset `Set Value`. -/
def schemaQuotInExtensionEmb : SchemaQuotIn reg ctx ↪o Set Value :=
  OrderEmbedding.ofMapLEIff (fun q => { v | q.validates v }) fun q1 q2 => by
    rw [Set.ofPred_subset_ofPred]
    exact (SchemaQuotIn.le_iff_validates q1 q2).symm

end SchemaQuotInOrder

section SchemaQuotOrder

variable (spec : Specification)

instance instPartialOrderSchemaQuot : PartialOrder (SchemaQuot spec) where
  le := SchemaQuot.le
  le_refl := SchemaQuot.le_refl
  le_trans _ _ _ := SchemaQuot.le_trans
  le_antisymm _ _ := SchemaQuot.le_antisymm

instance instBoundedOrderSchemaQuot : BoundedOrder (SchemaQuot spec) where
  top := SchemaQuot.top
  bot := SchemaQuot.bot
  le_top := SchemaQuot.le_top
  bot_le := SchemaQuot.bot_le

instance : Nontrivial (SchemaQuot spec) :=
  ⟨⟨⊥, ⊤, SchemaQuot.bot_ne_top spec⟩⟩

/-- Order-embedding of `SchemaQuot spec` into `Set Value`. -/
def schemaQuotExtensionEmb : SchemaQuot spec ↪o Set Value :=
  OrderEmbedding.ofMapLEIff (fun q => { v | q.validates v }) fun q1 q2 => by
    rw [Set.ofPred_subset_ofPred]
    exact (SchemaQuot.le_iff_validates q1 q2).symm

/-- Order-isomorphism between `SchemaQuot spec` and `SchemaQuotIn Registry.empty (closedCtx spec)`. -/
def schemaQuotOrderIso : SchemaQuot spec ≃o SchemaQuotIn Registry.empty (closedCtx spec) where
  toFun := SchemaQuot.toQuotIn
  invFun := SchemaQuot.ofQuotIn
  left_inv := SchemaQuot.ofQuotIn_toQuotIn
  right_inv := SchemaQuot.toQuotIn_ofQuotIn
  map_rel_iff' := by
    intro q1 q2
    induction q1, q2 using SchemaQuot.ind₂ with
    | h _ _ => exact Iff.rfl

end SchemaQuotOrder

section DialectQuotOrder

instance instPartialOrderDraft202012SchemaQuot : PartialOrder Draft202012.SchemaQuot where
  le := Draft202012.SchemaQuot.le
  le_refl := Draft202012.SchemaQuot.le_refl
  le_trans _ _ _ := Draft202012.SchemaQuot.le_trans
  le_antisymm _ _ := Draft202012.SchemaQuot.le_antisymm

instance instBoundedOrderDraft202012SchemaQuot : BoundedOrder Draft202012.SchemaQuot where
  top := Draft202012.SchemaQuot.top
  bot := Draft202012.SchemaQuot.bot
  le_top := Draft202012.SchemaQuot.le_top
  bot_le := Draft202012.SchemaQuot.bot_le

instance instNontrivialDraft202012SchemaQuot : Nontrivial Draft202012.SchemaQuot :=
  ⟨⟨⊥, ⊤, Draft202012.SchemaQuot.bot_ne_top⟩⟩

/-- Order-embedding `Draft202012.SchemaQuot ↪o SchemaQuot Specification.draft202012`. -/
def draft202012ToCoreEmb : Draft202012.SchemaQuot ↪o SchemaQuot Specification.draft202012 where
  toFun := Draft202012.SchemaQuot.toCoreQuot
  inj' := Draft202012.SchemaQuot.toCoreQuot_injective
  map_rel_iff' := by
    intro q1 q2
    induction q1, q2 using Draft202012.SchemaQuot.ind₂ with
    | h _ _ => exact Iff.rfl

/-- Order-embedding `Draft202012.SchemaQuot ↪o Set Value`. -/
def draft202012ExtensionEmb : Draft202012.SchemaQuot ↪o Set Value :=
  OrderEmbedding.ofMapLEIff (fun q => { v | q.validates v }) fun q1 q2 => by
    rw [Set.ofPred_subset_ofPred]
    exact (Draft202012.SchemaQuot.le_iff_validates q1 q2).symm

instance instPartialOrderV1SchemaQuot : PartialOrder V1.SchemaQuot where
  le := V1.SchemaQuot.le
  le_refl := V1.SchemaQuot.le_refl
  le_trans _ _ _ := V1.SchemaQuot.le_trans
  le_antisymm _ _ := V1.SchemaQuot.le_antisymm

instance instBoundedOrderV1SchemaQuot : BoundedOrder V1.SchemaQuot where
  top := V1.SchemaQuot.top
  bot := V1.SchemaQuot.bot
  le_top := V1.SchemaQuot.le_top
  bot_le := V1.SchemaQuot.bot_le

instance instNontrivialV1SchemaQuot : Nontrivial V1.SchemaQuot :=
  ⟨⟨⊥, ⊤, V1.SchemaQuot.bot_ne_top⟩⟩

/-- Order-embedding `V1.SchemaQuot ↪o SchemaQuot Specification.v1`. -/
def v1ToCoreEmb : V1.SchemaQuot ↪o SchemaQuot Specification.v1 where
  toFun := V1.SchemaQuot.toCoreQuot
  inj' := V1.SchemaQuot.toCoreQuot_injective
  map_rel_iff' := by
    intro q1 q2
    induction q1, q2 using V1.SchemaQuot.ind₂ with
    | h _ _ => exact Iff.rfl

/-- Order-embedding `V1.SchemaQuot ↪o Set Value`. -/
def v1ExtensionEmb : V1.SchemaQuot ↪o Set Value :=
  OrderEmbedding.ofMapLEIff (fun q => { v | q.validates v }) fun q1 q2 => by
    rw [Set.ofPred_subset_ofPred]
    exact (V1.SchemaQuot.le_iff_validates q1 q2).symm

end DialectQuotOrder

/-! ### 3. Full Mathlib `BooleanAlgebra` on `TotalSchemaQuot reg ctx` -/

-- Automatic `Fact (ctx.spec.vocabularies.applicator = true)` instances for standard contexts!
instance : Fact (Draft202012.defaultCtx.spec.vocabularies.applicator = true) := ⟨rfl⟩
instance : Fact (V1.defaultCtx.spec.vocabularies.applicator = true) := ⟨rfl⟩
instance : Fact ((closedCtx Specification.draft202012).spec.vocabularies.applicator = true) := ⟨rfl⟩
instance : Fact ((closedCtx Specification.v1).spec.vocabularies.applicator = true) := ⟨rfl⟩
instance (uri : String) :
    Fact ((singletonCtx uri Specification.draft202012).spec.vocabularies.applicator = true) := ⟨rfl⟩
instance (uri : String) :
    Fact ((singletonCtx uri Specification.v1).spec.vocabularies.applicator = true) := ⟨rfl⟩

section TotalSchemaBooleanAlgebra

variable {reg : Registry} {ctx : EvalCtx}

instance instPartialOrderTotalSchemaQuot : PartialOrder (TotalSchemaQuot reg ctx) where
  le := TotalSchemaQuot.le
  le_refl := TotalSchemaQuot.le_refl
  le_trans _ _ _ := TotalSchemaQuot.le_trans
  le_antisymm _ _ := TotalSchemaQuot.le_antisymm

/-- Unconditional `BoundedOrder` on `TotalSchemaQuot reg ctx` (even when `applicator = false`). -/
instance instBoundedOrderTotalSchemaQuot : BoundedOrder (TotalSchemaQuot reg ctx) where
  top := TotalSchemaQuot.top
  bot := TotalSchemaQuot.bot
  le_top := TotalSchemaQuot.le_top
  bot_le := TotalSchemaQuot.bot_le

instance : Nontrivial (TotalSchemaQuot reg ctx) :=
  ⟨⟨⊥, ⊤, TotalSchemaQuot.bot_ne_top reg ctx⟩⟩

/--
**Headline Mathlib Bridge**:
For ANY `(reg, ctx)` with `applicator = true` (including Draft 2020-12, v1, and arbitrary
registries with recursive `$ref`s and `unevaluated*`!), `TotalSchemaQuot reg ctx` is a genuine
Mathlib **`BooleanAlgebra`** (reusing the unconditional `BoundedOrder` with zero `Top`/`Bot` diamond)!
-/
instance instBooleanAlgebraTotalSchemaQuot [h : Fact (ctx.spec.vocabularies.applicator = true)] :
    BooleanAlgebra (TotalSchemaQuot reg ctx) where
  sup := TotalSchemaQuot.sup h.out
  inf := TotalSchemaQuot.inf h.out
  compl := TotalSchemaQuot.compl h.out
  sdiff a b := TotalSchemaQuot.inf h.out a (TotalSchemaQuot.compl h.out b)
  himp a b := TotalSchemaQuot.sup h.out b (TotalSchemaQuot.compl h.out a)
  le_sup_left := TotalSchemaQuot.le_sup_left h.out
  le_sup_right := TotalSchemaQuot.le_sup_right h.out
  sup_le _ _ _ := TotalSchemaQuot.sup_le h.out
  inf_le_left := TotalSchemaQuot.inf_le_left h.out
  inf_le_right := TotalSchemaQuot.inf_le_right h.out
  le_inf _ _ _ := TotalSchemaQuot.le_inf h.out
  le_sup_inf a b c := by
    change TotalSchemaQuot.inf h.out (TotalSchemaQuot.sup h.out a b) (TotalSchemaQuot.sup h.out a c) ≤
      TotalSchemaQuot.sup h.out a (TotalSchemaQuot.inf h.out b c)
    rw [← TotalSchemaQuot.sup_inf_left h.out a b c]
  inf_compl_le_bot a := by
    change TotalSchemaQuot.inf h.out a (TotalSchemaQuot.compl h.out a) ≤ TotalSchemaQuot.bot
    rw [TotalSchemaQuot.inf_compl_self h.out a]
  top_le_sup_compl a := by
    change TotalSchemaQuot.top ≤ TotalSchemaQuot.sup h.out a (TotalSchemaQuot.compl h.out a)
    rw [TotalSchemaQuot.sup_compl_self h.out a]
  le_top := TotalSchemaQuot.le_top
  bot_le := TotalSchemaQuot.bot_le
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

-- `@[simp]` bridge lemmas connecting Mathlib's Boolean operations directly to `.validates`!
@[simp]
theorem totalSchemaQuot_validates_top (v : Value) :
    (⊤ : TotalSchemaQuot reg ctx).validates v ↔ True :=
  iff_true_intro (TotalSchemaQuot.validates_top v)

@[simp]
theorem totalSchemaQuot_validates_bot (v : Value) :
    (⊥ : TotalSchemaQuot reg ctx).validates v ↔ False :=
  iff_false_intro (TotalSchemaQuot.not_validates_bot v)

@[simp]
theorem totalSchemaQuot_validates_sup [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) (v : Value) :
    (a ⊔ b).validates v ↔ a.validates v ∨ b.validates v :=
  TotalSchemaQuot.validates_sup h.out a b v

@[simp]
theorem totalSchemaQuot_validates_inf [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) (v : Value) :
    (a ⊓ b).validates v ↔ a.validates v ∧ b.validates v :=
  TotalSchemaQuot.validates_inf h.out a b v

@[simp]
theorem totalSchemaQuot_validates_compl [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a : TotalSchemaQuot reg ctx) (v : Value) :
    (aᶜ).validates v ↔ ¬a.validates v :=
  TotalSchemaQuot.validates_compl h.out a v

@[simp]
theorem totalSchemaQuot_validates_sdiff [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) (v : Value) :
    (a \ b).validates v ↔ a.validates v ∧ ¬b.validates v := by
  change (a ⊓ bᶜ).validates v ↔ _
  simp

@[simp]
theorem totalSchemaQuot_validates_himp [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) (v : Value) :
    (a ⇨ b).validates v ↔ (a.validates v → b.validates v) := by
  change (b ⊔ aᶜ).validates v ↔ _
  simp [imp_iff_not_or, or_comm]

/-- Injective `BoundedLatticeHom` embedding `TotalSchemaQuot reg ctx` into `Set Value`. -/
def totalSchemaQuotExtensionHom [Fact (ctx.spec.vocabularies.applicator = true)] :
    BoundedLatticeHom (TotalSchemaQuot reg ctx) (Set Value) where
  toFun q := { v | q.validates v }
  map_sup' a b := Set.ext fun v => by simp
  map_inf' a b := Set.ext fun v => by simp
  map_top' := Set.ext fun v => by simp
  map_bot' := Set.ext fun v => by simp

theorem totalSchemaQuotExtensionHom_injective [Fact (ctx.spec.vocabularies.applicator = true)] :
    Function.Injective (totalSchemaQuotExtensionHom (reg := reg) (ctx := ctx)) := by
  intro q1 q2 h
  exact TotalSchemaQuot.ext fun v => by
    have hv := Set.ext_iff.mp h v
    simpa only [totalSchemaQuotExtensionHom, BoundedLatticeHom.coe_mk, LatticeHom.coe_mk,
      SupHom.coe_mk, Set.mem_ofPred_eq] using hv

/-- Unconditional order-embedding `TotalSchemaQuot reg ctx ↪o SchemaQuotIn reg ctx`. -/
def totalSchemaQuotToSchemaQuotInEmb :
    TotalSchemaQuot reg ctx ↪o SchemaQuotIn reg ctx where
  toFun := TotalSchemaQuot.toSchemaQuotIn
  inj' := TotalSchemaQuot.toSchemaQuotIn_injective reg ctx
  map_rel_iff' := by
    intro q1 q2
    induction q1, q2 using TotalSchemaQuot.ind₂ with
    | h _ _ => exact Iff.rfl

/-- **Mathlib `symmDiff` (`a ∆ b`) = JSON Schema Binary `oneOf`**! -/
theorem symmDiff_eq_xor [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) :
    symmDiff a b = TotalSchemaQuot.xor h.out a b := by
  apply TotalSchemaQuot.ext
  intro v
  rw [symmDiff_def, TotalSchemaQuot.validates_xor]
  simp only [totalSchemaQuot_validates_sup, totalSchemaQuot_validates_sdiff]
  tauto

@[simp]
theorem totalSchemaQuot_validates_symmDiff [Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) (v : Value) :
    (symmDiff a b).validates v ↔ (a.validates v ∧ ¬b.validates v) ∨ (b.validates v ∧ ¬a.validates v) := by
  rw [symmDiff_def]
  simp

/-- **Mathlib Heyting Implication (`a ⇨ b`) = JSON Schema `if a then b`**! -/
theorem himp_eq_ite_top [h : Fact (ctx.spec.vocabularies.applicator = true)]
    (a b : TotalSchemaQuot reg ctx) :
    a ⇨ b = TotalSchemaQuot.ite h.out a b ⊤ := by
  apply TotalSchemaQuot.ext
  intro v
  rw [TotalSchemaQuot.validates_ite]
  simp

/-- Finite `Finset.inf` on `TotalSchemaQuot` matches universal validity over the finite set. -/
theorem validates_finset_inf [Fact (ctx.spec.vocabularies.applicator = true)]
    {ι : Type*} (s : Finset ι) (f : ι → TotalSchemaQuot reg ctx) (v : Value) :
    (s.inf f).validates v ↔ ∀ i ∈ s, (f i).validates v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    simp [ih]

/-- Finite `Finset.sup` on `TotalSchemaQuot` matches existential validity over the finite set. -/
theorem validates_finset_sup [Fact (ctx.spec.vocabularies.applicator = true)]
    {ι : Type*} (s : Finset ι) (f : ι → TotalSchemaQuot reg ctx) (v : Value) :
    (s.sup f).validates v ↔ ∃ i ∈ s, (f i).validates v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    simp [ih]

end TotalSchemaBooleanAlgebra

/-! ### 4. Typed-Dialect `BooleanAlgebra`s (`Draft202012TotalQuot` & `V1TotalQuot`) -/

section DialectBooleanAlgebras

/-- A strictly typed `Draft202012.Schema` whose lowered core schema is total and preserves the
default Draft 2020-12 semantic context. -/
structure Draft202012TotalSchema where
  /-- Underlying typed Draft 2020-12 schema. -/
  schema : Draft202012.Schema
  /-- Semantic context invariance on entering the schema. -/
  sameSemCtx : SameSemCtx (Draft202012.defaultCtx.enterSubschema Registry.empty [] schema.toCore)
      Draft202012.defaultCtx
  /-- Evaluation terminates on every JSON value. -/
  terminates : ∀ v : Value, Terminates Registry.empty Draft202012.defaultCtx schema.toCore v

namespace Draft202012TotalSchema

/-- Embed a `Draft202012TotalSchema` into core `TotalSchema Registry.empty Draft202012.defaultCtx`. -/
def toCoreTotal (s : Draft202012TotalSchema) :
    TotalSchema Registry.empty Draft202012.defaultCtx :=
  ⟨s.schema.toCore, s.sameSemCtx, s.terminates⟩

/-- Build a `Draft202012TotalSchema` from any `noRootId` + `Guarded` Draft 2020-12 schema
(`jsonschema_wf` discharges termination automatically!). -/
def ofGuarded (s : Draft202012.Schema)
    (hn : s.toCore.noRootId = true := by decide)
    (hg : Guarded Registry.empty Draft202012.defaultCtx s.toCore := by jsonschema_wf) :
    Draft202012TotalSchema :=
  ⟨s, sameSemCtx_enterSubschema_of_noRootId Registry.empty Draft202012.defaultCtx [] hn,
   fun _ => Terminates.of_guarded hg⟩

/-- Semantic equivalence on `Draft202012TotalSchema`. -/
def Equiv (a b : Draft202012TotalSchema) : Prop :=
  Draft202012.SchemaEquiv a.schema b.schema

instance setoid : Setoid Draft202012TotalSchema where
  r := Equiv
  iseqv := ⟨fun _ _ => Iff.rfl, fun h v => (h v).symm, fun h1 h2 v => (h1 v).trans (h2 v)⟩

/-- Universal Draft 2020-12 total schema (`true`). -/
def top : Draft202012TotalSchema :=
  ⟨.bool true, by simp [Draft202012.Schema.toCore_bool, SameSemCtx, EvalCtx.enterSubschema],
   fun _ => by rw [Draft202012.Schema.toCore_bool]; exact Terminates.of_guarded (Guarded.of_bool _ _ true)⟩

/-- Unsatisfiable Draft 2020-12 total schema (`false`). -/
def bot : Draft202012TotalSchema :=
  ⟨.bool false, by simp [Draft202012.Schema.toCore_bool, SameSemCtx, EvalCtx.enterSubschema],
   fun _ => by rw [Draft202012.Schema.toCore_bool]; exact Terminates.of_guarded (Guarded.of_bool _ _ false)⟩

private theorem toCore_not (s : Draft202012.Schema) :
    (Draft202012.Schema.obj { «not» := some s }).toCore = mkNot s.toCore := by
  rw [Draft202012.Schema.toCore_obj_unfold]
  simp [Draft202012.Schema.toCoreObj, mkNot]

private theorem toCore_allOf2 (a b : Draft202012.Schema) :
    (Draft202012.Schema.obj { allOf := some ⟨a, [b]⟩ }).toCore = mkAllOf [a.toCore, b.toCore] := by
  rw [Draft202012.Schema.toCore_obj_unfold]
  simp [Draft202012.Schema.toCoreObj, mkAllOf, NonEmptyList.toList]

private theorem toCore_anyOf2 (a b : Draft202012.Schema) :
    (Draft202012.Schema.obj { anyOf := some ⟨a, [b]⟩ }).toCore = mkAnyOf [a.toCore, b.toCore] := by
  rw [Draft202012.Schema.toCore_obj_unfold]
  simp [Draft202012.Schema.toCoreObj, mkAnyOf, NonEmptyList.toList]

/-- Boolean negation (`not`) on `Draft202012TotalSchema`. -/
def not (a : Draft202012TotalSchema) : Draft202012TotalSchema :=
  ⟨.obj { «not» := some a.schema },
   by rw [toCore_not]; exact (TotalSchema.not rfl a.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_not]; exact (TotalSchema.not rfl a.toCoreTotal).terminates v⟩

/-- Binary conjunction (`allOf`) on `Draft202012TotalSchema`. -/
def and (a b : Draft202012TotalSchema) : Draft202012TotalSchema :=
  ⟨.obj { allOf := some ⟨a.schema, [b.schema]⟩ },
   by rw [toCore_allOf2]; exact (TotalSchema.and rfl a.toCoreTotal b.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_allOf2]; exact (TotalSchema.and rfl a.toCoreTotal b.toCoreTotal).terminates v⟩

/-- Binary disjunction (`anyOf`) on `Draft202012TotalSchema`. -/
def or (a b : Draft202012TotalSchema) : Draft202012TotalSchema :=
  ⟨.obj { anyOf := some ⟨a.schema, [b.schema]⟩ },
   by rw [toCore_anyOf2]; exact (TotalSchema.or rfl a.toCoreTotal b.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_anyOf2]; exact (TotalSchema.or rfl a.toCoreTotal b.toCoreTotal).terminates v⟩

end Draft202012TotalSchema

/-- Semantic quotient of strictly typed, terminating `Draft202012.Schema`s — a full Mathlib
`BooleanAlgebra`! -/
abbrev Draft202012TotalQuot : Type := Quotient Draft202012TotalSchema.setoid

namespace Draft202012TotalQuot

/-- Quotient projection into `Draft202012TotalQuot`. -/
def mk (s : Draft202012TotalSchema) : Draft202012TotalQuot := Quotient.mk _ s

/-- Well-defined validation predicate on `Draft202012TotalQuot`. -/
def validates (q : Draft202012TotalQuot) (v : Value) : Prop :=
  Quotient.lift (fun s : Draft202012TotalSchema => Draft202012.ValidatesClosed s.schema v)
    (fun _ _ (h : Draft202012TotalSchema.Equiv _ _) => propext (h v)) q

/-- Injective embedding into core `TotalSchemaQuot Registry.empty Draft202012.defaultCtx`. -/
def toCoreTotalQuot (q : Draft202012TotalQuot) :
    TotalSchemaQuot Registry.empty Draft202012.defaultCtx :=
  Quotient.lift (fun s => TotalSchemaQuot.mk s.toCoreTotal)
    (fun _ _ h => TotalSchemaQuot.mk_eq_mk h) q

theorem toCoreTotalQuot_validates (q : Draft202012TotalQuot) (v : Value) :
    q.toCoreTotalQuot.validates v ↔ q.validates v := by
  induction q using Quotient.ind with
  | _ _ => exact Iff.rfl

theorem toCoreTotalQuot_injective : Function.Injective toCoreTotalQuot := by
  intro q1 q2 h
  induction q1 using Quotient.ind with
  | _ a =>
    induction q2 using Quotient.ind with
    | _ b =>
      exact Quotient.sound fun v => by
        have hv := congrArg (fun x => x.validates v) h
        exact iff_of_eq hv

theorem ext {q1 q2 : Draft202012TotalQuot} (h : ∀ v, q1.validates v ↔ q2.validates v) : q1 = q2 :=
  toCoreTotalQuot_injective (TotalSchemaQuot.ext fun v => by
    rw [toCoreTotalQuot_validates, toCoreTotalQuot_validates]; exact h v)

theorem toCoreTotalQuot_le_iff (a b : Draft202012TotalQuot) :
    a.toCoreTotalQuot ≤ b.toCoreTotalQuot ↔ ∀ v, a.validates v → b.validates v := by
  rw [TotalSchemaQuot.le_iff_validates]
  simp only [toCoreTotalQuot_validates]

/-- Lifted binary disjunction (`anyOf`) on `Draft202012TotalQuot`. -/
def sup : Draft202012TotalQuot → Draft202012TotalQuot → Draft202012TotalQuot :=
  Quotient.lift₂ (fun a b => mk (Draft202012TotalSchema.or a b)) fun a1 b1 a2 b2 ha hb =>
    ext fun v => by
      change Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { anyOf := some ⟨a1.schema, [b1.schema]⟩ }).toCore v ↔
        Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { anyOf := some ⟨a2.schema, [b2.schema]⟩ }).toCore v
      rw [Draft202012TotalSchema.toCore_anyOf2, Draft202012TotalSchema.toCore_anyOf2]
      have h1 : Validates Registry.empty Draft202012.defaultCtx (mkAnyOf [a1.schema.toCore, b1.schema.toCore]) v ↔
          Validates Registry.empty Draft202012.defaultCtx a1.schema.toCore v ∨
          Validates Registry.empty Draft202012.defaultCtx b1.schema.toCore v :=
        TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a1.toCoreTotal) (TotalSchemaQuot.mk b1.toCoreTotal) v
      have h2 : Validates Registry.empty Draft202012.defaultCtx (mkAnyOf [a2.schema.toCore, b2.schema.toCore]) v ↔
          Validates Registry.empty Draft202012.defaultCtx a2.schema.toCore v ∨
          Validates Registry.empty Draft202012.defaultCtx b2.schema.toCore v :=
        TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a2.toCoreTotal) (TotalSchemaQuot.mk b2.toCoreTotal) v
      rw [h1, h2]
      exact or_congr (ha v) (hb v)

/-- Lifted binary conjunction (`allOf`) on `Draft202012TotalQuot`. -/
def inf : Draft202012TotalQuot → Draft202012TotalQuot → Draft202012TotalQuot :=
  Quotient.lift₂ (fun a b => mk (Draft202012TotalSchema.and a b)) fun a1 b1 a2 b2 ha hb =>
    ext fun v => by
      change Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { allOf := some ⟨a1.schema, [b1.schema]⟩ }).toCore v ↔
        Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { allOf := some ⟨a2.schema, [b2.schema]⟩ }).toCore v
      rw [Draft202012TotalSchema.toCore_allOf2, Draft202012TotalSchema.toCore_allOf2]
      have h1 : Validates Registry.empty Draft202012.defaultCtx (mkAllOf [a1.schema.toCore, b1.schema.toCore]) v ↔
          Validates Registry.empty Draft202012.defaultCtx a1.schema.toCore v ∧
          Validates Registry.empty Draft202012.defaultCtx b1.schema.toCore v :=
        TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a1.toCoreTotal) (TotalSchemaQuot.mk b1.toCoreTotal) v
      have h2 : Validates Registry.empty Draft202012.defaultCtx (mkAllOf [a2.schema.toCore, b2.schema.toCore]) v ↔
          Validates Registry.empty Draft202012.defaultCtx a2.schema.toCore v ∧
          Validates Registry.empty Draft202012.defaultCtx b2.schema.toCore v :=
        TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a2.toCoreTotal) (TotalSchemaQuot.mk b2.toCoreTotal) v
      rw [h1, h2]
      exact and_congr (ha v) (hb v)

/-- Lifted negation (`not`) on `Draft202012TotalQuot`. -/
def compl : Draft202012TotalQuot → Draft202012TotalQuot :=
  Quotient.lift (fun a => mk (Draft202012TotalSchema.not a)) fun a1 a2 ha =>
    ext fun v => by
      change Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { «not» := some a1.schema }).toCore v ↔
        Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { «not» := some a2.schema }).toCore v
      rw [Draft202012TotalSchema.toCore_not, Draft202012TotalSchema.toCore_not]
      have h1 : Validates Registry.empty Draft202012.defaultCtx (mkNot a1.schema.toCore) v ↔
          ¬Validates Registry.empty Draft202012.defaultCtx a1.schema.toCore v :=
        TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a1.toCoreTotal) v
      have h2 : Validates Registry.empty Draft202012.defaultCtx (mkNot a2.schema.toCore) v ↔
          ¬Validates Registry.empty Draft202012.defaultCtx a2.schema.toCore v :=
        TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a2.toCoreTotal) v
      rw [h1, h2]
      exact not_congr (ha v)

theorem toCoreTotalQuot_sup (a b : Draft202012TotalQuot) :
    (sup a b).toCoreTotalQuot = a.toCoreTotalQuot ⊔ b.toCoreTotalQuot := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply TotalSchemaQuot.ext; intro v
      rw [totalSchemaQuot_validates_sup]
      change Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { anyOf := some ⟨a.schema, [b.schema]⟩ }).toCore v ↔ _
      rw [Draft202012TotalSchema.toCore_anyOf2]
      exact TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a.toCoreTotal) (TotalSchemaQuot.mk b.toCoreTotal) v

theorem toCoreTotalQuot_inf (a b : Draft202012TotalQuot) :
    (inf a b).toCoreTotalQuot = a.toCoreTotalQuot ⊓ b.toCoreTotalQuot := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply TotalSchemaQuot.ext; intro v
      rw [totalSchemaQuot_validates_inf]
      change Validates Registry.empty Draft202012.defaultCtx
          (Draft202012.Schema.obj { allOf := some ⟨a.schema, [b.schema]⟩ }).toCore v ↔ _
      rw [Draft202012TotalSchema.toCore_allOf2]
      exact TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a.toCoreTotal) (TotalSchemaQuot.mk b.toCoreTotal) v

theorem toCoreTotalQuot_compl (a : Draft202012TotalQuot) :
    (compl a).toCoreTotalQuot = (a.toCoreTotalQuot)ᶜ := by
  induction a using Quotient.ind with
  | _ a =>
    apply TotalSchemaQuot.ext; intro v
    rw [totalSchemaQuot_validates_compl]
    change Validates Registry.empty Draft202012.defaultCtx
        (Draft202012.Schema.obj { «not» := some a.schema }).toCore v ↔ _
    rw [Draft202012TotalSchema.toCore_not]
    exact TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a.toCoreTotal) v

theorem toCoreTotalQuot_top : (mk Draft202012TotalSchema.top).toCoreTotalQuot = ⊤ := by
  apply TotalSchemaQuot.ext; intro v
  rw [totalSchemaQuot_validates_top]
  change Validates Registry.empty Draft202012.defaultCtx (Draft202012.Schema.bool true).toCore v ↔ True
  rw [Draft202012.Schema.toCore_bool]
  exact iff_true_intro (validates_bool_true _ _ v)

theorem toCoreTotalQuot_bot : (mk Draft202012TotalSchema.bot).toCoreTotalQuot = ⊥ := by
  apply TotalSchemaQuot.ext; intro v
  rw [totalSchemaQuot_validates_bot]
  change Validates Registry.empty Draft202012.defaultCtx (Draft202012.Schema.bool false).toCore v ↔ False
  rw [Draft202012.Schema.toCore_bool]
  exact iff_false_intro (not_validates_bool_false _ _ v)

/-- **Mathlib `BooleanAlgebra` directly on strictly typed `Draft202012TotalQuot`**! -/
instance : BooleanAlgebra Draft202012TotalQuot where
  le a b := a.toCoreTotalQuot ≤ b.toCoreTotalQuot
  sup := sup
  inf := inf
  top := mk Draft202012TotalSchema.top
  bot := mk Draft202012TotalSchema.bot
  compl := compl
  sdiff a b := inf a (compl b)
  himp a b := sup b (compl a)
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := toCoreTotalQuot_injective (le_antisymm h1 h2)
  le_sup_left a b := by show a.toCoreTotalQuot ≤ (sup a b).toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact le_sup_left
  le_sup_right a b := by show b.toCoreTotalQuot ≤ (sup a b).toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact le_sup_right
  sup_le a b c ha hb := by show (sup a b).toCoreTotalQuot ≤ c.toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact sup_le ha hb
  inf_le_left a b := by show (inf a b).toCoreTotalQuot ≤ a.toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact inf_le_left
  inf_le_right a b := by show (inf a b).toCoreTotalQuot ≤ b.toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact inf_le_right
  le_inf a b c ha hb := by show a.toCoreTotalQuot ≤ (inf b c).toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact le_inf ha hb
  le_sup_inf a b c := by
    show (inf (sup a b) (sup a c)).toCoreTotalQuot ≤ (sup a (inf b c)).toCoreTotalQuot
    rw [toCoreTotalQuot_inf, toCoreTotalQuot_sup, toCoreTotalQuot_sup, toCoreTotalQuot_sup, toCoreTotalQuot_inf]
    exact le_sup_inf
  inf_compl_le_bot a := by
    show (inf a (compl a)).toCoreTotalQuot ≤ (mk Draft202012TotalSchema.bot).toCoreTotalQuot
    rw [toCoreTotalQuot_inf, toCoreTotalQuot_compl, toCoreTotalQuot_bot]
    exact inf_compl_eq_bot.le
  top_le_sup_compl a := by
    show (mk Draft202012TotalSchema.top).toCoreTotalQuot ≤ (sup a (compl a)).toCoreTotalQuot
    rw [toCoreTotalQuot_top, toCoreTotalQuot_sup, toCoreTotalQuot_compl]
    exact sup_compl_eq_top.ge
  le_top a := by show a.toCoreTotalQuot ≤ (mk Draft202012TotalSchema.top).toCoreTotalQuot; rw [toCoreTotalQuot_top]; exact le_top
  bot_le a := by show (mk Draft202012TotalSchema.bot).toCoreTotalQuot ≤ a.toCoreTotalQuot; rw [toCoreTotalQuot_bot]; exact bot_le
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Injective `BoundedLatticeHom` embedding `Draft202012TotalQuot` into `TotalSchemaQuot`. -/
def toCoreTotalHom :
    BoundedLatticeHom Draft202012TotalQuot (TotalSchemaQuot Registry.empty Draft202012.defaultCtx) where
  toFun := toCoreTotalQuot
  map_sup' := toCoreTotalQuot_sup
  map_inf' := toCoreTotalQuot_inf
  map_top' := toCoreTotalQuot_top
  map_bot' := toCoreTotalQuot_bot

instance instNontrivialDraft202012TotalQuot : Nontrivial Draft202012TotalQuot :=
  ⟨⟨⊥, ⊤, fun h => by
    have hc : (mk Draft202012TotalSchema.bot).toCoreTotalQuot =
        (mk Draft202012TotalSchema.top).toCoreTotalQuot := congrArg toCoreTotalQuot h
    rw [toCoreTotalQuot_bot, toCoreTotalQuot_top] at hc
    exact TotalSchemaQuot.bot_ne_top _ _ hc⟩⟩

@[simp] theorem validates_top (v : Value) : (⊤ : Draft202012TotalQuot).validates v ↔ True := by
  rw [← toCoreTotalQuot_validates]
  change (mk Draft202012TotalSchema.top).toCoreTotalQuot.validates v ↔ True
  rw [toCoreTotalQuot_top, totalSchemaQuot_validates_top]

@[simp] theorem validates_bot (v : Value) : (⊥ : Draft202012TotalQuot).validates v ↔ False := by
  rw [← toCoreTotalQuot_validates]
  change (mk Draft202012TotalSchema.bot).toCoreTotalQuot.validates v ↔ False
  rw [toCoreTotalQuot_bot, totalSchemaQuot_validates_bot]

@[simp] theorem validates_sup (a b : Draft202012TotalQuot) (v : Value) :
    (a ⊔ b).validates v ↔ a.validates v ∨ b.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (sup a b).toCoreTotalQuot.validates v ↔ a.validates v ∨ b.validates v
  rw [toCoreTotalQuot_sup, totalSchemaQuot_validates_sup,
      toCoreTotalQuot_validates, toCoreTotalQuot_validates]

@[simp] theorem validates_inf (a b : Draft202012TotalQuot) (v : Value) :
    (a ⊓ b).validates v ↔ a.validates v ∧ b.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (inf a b).toCoreTotalQuot.validates v ↔ a.validates v ∧ b.validates v
  rw [toCoreTotalQuot_inf, totalSchemaQuot_validates_inf,
      toCoreTotalQuot_validates, toCoreTotalQuot_validates]

@[simp] theorem validates_compl (a : Draft202012TotalQuot) (v : Value) :
    (aᶜ).validates v ↔ ¬ a.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (compl a).toCoreTotalQuot.validates v ↔ ¬ a.validates v
  rw [toCoreTotalQuot_compl, totalSchemaQuot_validates_compl,
      toCoreTotalQuot_validates]

end Draft202012TotalQuot

/-- A strictly typed `V1.Schema` whose lowered core schema is total and preserves the default v1
semantic context. -/
structure V1TotalSchema where
  /-- Underlying typed JSON Schema v1 schema. -/
  schema : V1.Schema
  /-- Semantic context invariance on entering the schema. -/
  sameSemCtx : SameSemCtx (V1.defaultCtx.enterSubschema Registry.empty [] schema.toCore)
      V1.defaultCtx
  /-- Evaluation terminates on every JSON value. -/
  terminates : ∀ v : Value, Terminates Registry.empty V1.defaultCtx schema.toCore v

namespace V1TotalSchema

/-- Embed a `V1TotalSchema` into core `TotalSchema Registry.empty V1.defaultCtx`. -/
def toCoreTotal (s : V1TotalSchema) : TotalSchema Registry.empty V1.defaultCtx :=
  ⟨s.schema.toCore, s.sameSemCtx, s.terminates⟩

/-- Build a `V1TotalSchema` from any `noRootId` + `Guarded` JSON Schema v1 schema. -/
def ofGuarded (s : V1.Schema)
    (hn : s.toCore.noRootId = true := by decide)
    (hg : Guarded Registry.empty V1.defaultCtx s.toCore := by jsonschema_wf) :
    V1TotalSchema :=
  ⟨s, sameSemCtx_enterSubschema_of_noRootId Registry.empty V1.defaultCtx [] hn,
   fun _ => Terminates.of_guarded hg⟩

/-- Semantic equivalence on `V1TotalSchema`. -/
def Equiv (a b : V1TotalSchema) : Prop :=
  V1.SchemaEquiv a.schema b.schema

instance setoid : Setoid V1TotalSchema where
  r := Equiv
  iseqv := ⟨fun _ _ => Iff.rfl, fun h v => (h v).symm, fun h1 h2 v => (h1 v).trans (h2 v)⟩

/-- Universal JSON Schema v1 total schema (`true`). -/
def top : V1TotalSchema :=
  ⟨.bool true, by simp [V1.Schema.toCore_bool, SameSemCtx, EvalCtx.enterSubschema],
   fun _ => by rw [V1.Schema.toCore_bool]; exact Terminates.of_guarded (Guarded.of_bool _ _ true)⟩

/-- Unsatisfiable JSON Schema v1 total schema (`false`). -/
def bot : V1TotalSchema :=
  ⟨.bool false, by simp [V1.Schema.toCore_bool, SameSemCtx, EvalCtx.enterSubschema],
   fun _ => by rw [V1.Schema.toCore_bool]; exact Terminates.of_guarded (Guarded.of_bool _ _ false)⟩

private theorem toCore_not (s : V1.Schema) :
    (V1.Schema.obj { «not» := some s }).toCore = mkNot s.toCore := by
  rw [V1.Schema.toCore_obj_unfold]
  simp [V1.Schema.toCoreObj, mkNot]

private theorem toCore_allOf2 (a b : V1.Schema) :
    (V1.Schema.obj { allOf := some ⟨a, [b]⟩ }).toCore = mkAllOf [a.toCore, b.toCore] := by
  rw [V1.Schema.toCore_obj_unfold]
  simp [V1.Schema.toCoreObj, mkAllOf, NonEmptyList.toList]

private theorem toCore_anyOf2 (a b : V1.Schema) :
    (V1.Schema.obj { anyOf := some ⟨a, [b]⟩ }).toCore = mkAnyOf [a.toCore, b.toCore] := by
  rw [V1.Schema.toCore_obj_unfold]
  simp [V1.Schema.toCoreObj, mkAnyOf, NonEmptyList.toList]

/-- Boolean negation (`not`) on `V1TotalSchema`. -/
def not (a : V1TotalSchema) : V1TotalSchema :=
  ⟨.obj { «not» := some a.schema },
   by rw [toCore_not]; exact (TotalSchema.not rfl a.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_not]; exact (TotalSchema.not rfl a.toCoreTotal).terminates v⟩

/-- Binary conjunction (`allOf`) on `V1TotalSchema`. -/
def and (a b : V1TotalSchema) : V1TotalSchema :=
  ⟨.obj { allOf := some ⟨a.schema, [b.schema]⟩ },
   by rw [toCore_allOf2]; exact (TotalSchema.and rfl a.toCoreTotal b.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_allOf2]; exact (TotalSchema.and rfl a.toCoreTotal b.toCoreTotal).terminates v⟩

/-- Binary disjunction (`anyOf`) on `V1TotalSchema`. -/
def or (a b : V1TotalSchema) : V1TotalSchema :=
  ⟨.obj { anyOf := some ⟨a.schema, [b.schema]⟩ },
   by rw [toCore_anyOf2]; exact (TotalSchema.or rfl a.toCoreTotal b.toCoreTotal).sameSemCtx,
   fun v => by rw [toCore_anyOf2]; exact (TotalSchema.or rfl a.toCoreTotal b.toCoreTotal).terminates v⟩

end V1TotalSchema

/-- Semantic quotient of strictly typed, terminating `V1.Schema`s — a full Mathlib `BooleanAlgebra`! -/
abbrev V1TotalQuot : Type := Quotient V1TotalSchema.setoid

namespace V1TotalQuot

/-- Quotient projection into `V1TotalQuot`. -/
def mk (s : V1TotalSchema) : V1TotalQuot := Quotient.mk _ s

/-- Well-defined validation predicate on `V1TotalQuot`. -/
def validates (q : V1TotalQuot) (v : Value) : Prop :=
  Quotient.lift (fun s : V1TotalSchema => V1.ValidatesClosed s.schema v)
    (fun _ _ (h : V1TotalSchema.Equiv _ _) => propext (h v)) q

/-- Injective embedding into core `TotalSchemaQuot Registry.empty V1.defaultCtx`. -/
def toCoreTotalQuot (q : V1TotalQuot) : TotalSchemaQuot Registry.empty V1.defaultCtx :=
  Quotient.lift (fun s => TotalSchemaQuot.mk s.toCoreTotal)
    (fun _ _ h => TotalSchemaQuot.mk_eq_mk h) q

theorem toCoreTotalQuot_validates (q : V1TotalQuot) (v : Value) :
    q.toCoreTotalQuot.validates v ↔ q.validates v := by
  induction q using Quotient.ind with
  | _ _ => exact Iff.rfl

theorem toCoreTotalQuot_injective : Function.Injective toCoreTotalQuot := by
  intro q1 q2 h
  induction q1 using Quotient.ind with
  | _ a =>
    induction q2 using Quotient.ind with
    | _ b =>
      exact Quotient.sound fun v => by
        have hv := congrArg (fun x => x.validates v) h
        exact iff_of_eq hv

theorem ext {q1 q2 : V1TotalQuot} (h : ∀ v, q1.validates v ↔ q2.validates v) : q1 = q2 :=
  toCoreTotalQuot_injective (TotalSchemaQuot.ext fun v => by
    rw [toCoreTotalQuot_validates, toCoreTotalQuot_validates]; exact h v)

/-- Lifted binary disjunction (`anyOf`) on `V1TotalQuot`. -/
def sup : V1TotalQuot → V1TotalQuot → V1TotalQuot :=
  Quotient.lift₂ (fun a b => mk (V1TotalSchema.or a b)) fun a1 b1 a2 b2 ha hb =>
    ext fun v => by
      change Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { anyOf := some ⟨a1.schema, [b1.schema]⟩ }).toCore v ↔
        Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { anyOf := some ⟨a2.schema, [b2.schema]⟩ }).toCore v
      rw [V1TotalSchema.toCore_anyOf2, V1TotalSchema.toCore_anyOf2]
      have h1 : Validates Registry.empty V1.defaultCtx (mkAnyOf [a1.schema.toCore, b1.schema.toCore]) v ↔
          Validates Registry.empty V1.defaultCtx a1.schema.toCore v ∨
          Validates Registry.empty V1.defaultCtx b1.schema.toCore v :=
        TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a1.toCoreTotal) (TotalSchemaQuot.mk b1.toCoreTotal) v
      have h2 : Validates Registry.empty V1.defaultCtx (mkAnyOf [a2.schema.toCore, b2.schema.toCore]) v ↔
          Validates Registry.empty V1.defaultCtx a2.schema.toCore v ∨
          Validates Registry.empty V1.defaultCtx b2.schema.toCore v :=
        TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a2.toCoreTotal) (TotalSchemaQuot.mk b2.toCoreTotal) v
      rw [h1, h2]
      exact or_congr (ha v) (hb v)

/-- Lifted binary conjunction (`allOf`) on `V1TotalQuot`. -/
def inf : V1TotalQuot → V1TotalQuot → V1TotalQuot :=
  Quotient.lift₂ (fun a b => mk (V1TotalSchema.and a b)) fun a1 b1 a2 b2 ha hb =>
    ext fun v => by
      change Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { allOf := some ⟨a1.schema, [b1.schema]⟩ }).toCore v ↔
        Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { allOf := some ⟨a2.schema, [b2.schema]⟩ }).toCore v
      rw [V1TotalSchema.toCore_allOf2, V1TotalSchema.toCore_allOf2]
      have h1 : Validates Registry.empty V1.defaultCtx (mkAllOf [a1.schema.toCore, b1.schema.toCore]) v ↔
          Validates Registry.empty V1.defaultCtx a1.schema.toCore v ∧
          Validates Registry.empty V1.defaultCtx b1.schema.toCore v :=
        TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a1.toCoreTotal) (TotalSchemaQuot.mk b1.toCoreTotal) v
      have h2 : Validates Registry.empty V1.defaultCtx (mkAllOf [a2.schema.toCore, b2.schema.toCore]) v ↔
          Validates Registry.empty V1.defaultCtx a2.schema.toCore v ∧
          Validates Registry.empty V1.defaultCtx b2.schema.toCore v :=
        TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a2.toCoreTotal) (TotalSchemaQuot.mk b2.toCoreTotal) v
      rw [h1, h2]
      exact and_congr (ha v) (hb v)

/-- Lifted negation (`not`) on `V1TotalQuot`. -/
def compl : V1TotalQuot → V1TotalQuot :=
  Quotient.lift (fun a => mk (V1TotalSchema.not a)) fun a1 a2 ha =>
    ext fun v => by
      change Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { «not» := some a1.schema }).toCore v ↔
        Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { «not» := some a2.schema }).toCore v
      rw [V1TotalSchema.toCore_not, V1TotalSchema.toCore_not]
      have h1 : Validates Registry.empty V1.defaultCtx (mkNot a1.schema.toCore) v ↔
          ¬Validates Registry.empty V1.defaultCtx a1.schema.toCore v :=
        TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a1.toCoreTotal) v
      have h2 : Validates Registry.empty V1.defaultCtx (mkNot a2.schema.toCore) v ↔
          ¬Validates Registry.empty V1.defaultCtx a2.schema.toCore v :=
        TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a2.toCoreTotal) v
      rw [h1, h2]
      exact not_congr (ha v)

theorem toCoreTotalQuot_sup (a b : V1TotalQuot) :
    (sup a b).toCoreTotalQuot = a.toCoreTotalQuot ⊔ b.toCoreTotalQuot := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply TotalSchemaQuot.ext; intro v
      rw [totalSchemaQuot_validates_sup]
      change Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { anyOf := some ⟨a.schema, [b.schema]⟩ }).toCore v ↔ _
      rw [V1TotalSchema.toCore_anyOf2]
      exact TotalSchemaQuot.validates_sup rfl (TotalSchemaQuot.mk a.toCoreTotal) (TotalSchemaQuot.mk b.toCoreTotal) v

theorem toCoreTotalQuot_inf (a b : V1TotalQuot) :
    (inf a b).toCoreTotalQuot = a.toCoreTotalQuot ⊓ b.toCoreTotalQuot := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply TotalSchemaQuot.ext; intro v
      rw [totalSchemaQuot_validates_inf]
      change Validates Registry.empty V1.defaultCtx
          (V1.Schema.obj { allOf := some ⟨a.schema, [b.schema]⟩ }).toCore v ↔ _
      rw [V1TotalSchema.toCore_allOf2]
      exact TotalSchemaQuot.validates_inf rfl (TotalSchemaQuot.mk a.toCoreTotal) (TotalSchemaQuot.mk b.toCoreTotal) v

theorem toCoreTotalQuot_compl (a : V1TotalQuot) :
    (compl a).toCoreTotalQuot = (a.toCoreTotalQuot)ᶜ := by
  induction a using Quotient.ind with
  | _ a =>
    apply TotalSchemaQuot.ext; intro v
    rw [totalSchemaQuot_validates_compl]
    change Validates Registry.empty V1.defaultCtx
        (V1.Schema.obj { «not» := some a.schema }).toCore v ↔ _
    rw [V1TotalSchema.toCore_not]
    exact TotalSchemaQuot.validates_compl rfl (TotalSchemaQuot.mk a.toCoreTotal) v

theorem toCoreTotalQuot_top : (mk V1TotalSchema.top).toCoreTotalQuot = ⊤ := by
  apply TotalSchemaQuot.ext; intro v
  rw [totalSchemaQuot_validates_top]
  change Validates Registry.empty V1.defaultCtx (V1.Schema.bool true).toCore v ↔ True
  rw [V1.Schema.toCore_bool]
  exact iff_true_intro (validates_bool_true _ _ v)

theorem toCoreTotalQuot_bot : (mk V1TotalSchema.bot).toCoreTotalQuot = ⊥ := by
  apply TotalSchemaQuot.ext; intro v
  rw [totalSchemaQuot_validates_bot]
  change Validates Registry.empty V1.defaultCtx (V1.Schema.bool false).toCore v ↔ False
  rw [V1.Schema.toCore_bool]
  exact iff_false_intro (not_validates_bool_false _ _ v)

/-- **Mathlib `BooleanAlgebra` directly on strictly typed `V1TotalQuot`**! -/
instance : BooleanAlgebra V1TotalQuot where
  le a b := a.toCoreTotalQuot ≤ b.toCoreTotalQuot
  sup := sup
  inf := inf
  top := mk V1TotalSchema.top
  bot := mk V1TotalSchema.bot
  compl := compl
  sdiff a b := inf a (compl b)
  himp a b := sup b (compl a)
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := toCoreTotalQuot_injective (le_antisymm h1 h2)
  le_sup_left a b := by show a.toCoreTotalQuot ≤ (sup a b).toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact le_sup_left
  le_sup_right a b := by show b.toCoreTotalQuot ≤ (sup a b).toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact le_sup_right
  sup_le a b c ha hb := by show (sup a b).toCoreTotalQuot ≤ c.toCoreTotalQuot; rw [toCoreTotalQuot_sup]; exact sup_le ha hb
  inf_le_left a b := by show (inf a b).toCoreTotalQuot ≤ a.toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact inf_le_left
  inf_le_right a b := by show (inf a b).toCoreTotalQuot ≤ b.toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact inf_le_right
  le_inf a b c ha hb := by show a.toCoreTotalQuot ≤ (inf b c).toCoreTotalQuot; rw [toCoreTotalQuot_inf]; exact le_inf ha hb
  le_sup_inf a b c := by
    show (inf (sup a b) (sup a c)).toCoreTotalQuot ≤ (sup a (inf b c)).toCoreTotalQuot
    rw [toCoreTotalQuot_inf, toCoreTotalQuot_sup, toCoreTotalQuot_sup, toCoreTotalQuot_sup, toCoreTotalQuot_inf]
    exact le_sup_inf
  inf_compl_le_bot a := by
    show (inf a (compl a)).toCoreTotalQuot ≤ (mk V1TotalSchema.bot).toCoreTotalQuot
    rw [toCoreTotalQuot_inf, toCoreTotalQuot_compl, toCoreTotalQuot_bot]
    exact inf_compl_eq_bot.le
  top_le_sup_compl a := by
    show (mk V1TotalSchema.top).toCoreTotalQuot ≤ (sup a (compl a)).toCoreTotalQuot
    rw [toCoreTotalQuot_top, toCoreTotalQuot_sup, toCoreTotalQuot_compl]
    exact sup_compl_eq_top.ge
  le_top a := by show a.toCoreTotalQuot ≤ (mk V1TotalSchema.top).toCoreTotalQuot; rw [toCoreTotalQuot_top]; exact le_top
  bot_le a := by show (mk V1TotalSchema.bot).toCoreTotalQuot ≤ a.toCoreTotalQuot; rw [toCoreTotalQuot_bot]; exact bot_le
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Injective `BoundedLatticeHom` embedding `V1TotalQuot` into `TotalSchemaQuot`. -/
def toCoreTotalHom :
    BoundedLatticeHom V1TotalQuot (TotalSchemaQuot Registry.empty V1.defaultCtx) where
  toFun := toCoreTotalQuot
  map_sup' := toCoreTotalQuot_sup
  map_inf' := toCoreTotalQuot_inf
  map_top' := toCoreTotalQuot_top
  map_bot' := toCoreTotalQuot_bot

instance instNontrivialV1TotalQuot : Nontrivial V1TotalQuot :=
  ⟨⟨⊥, ⊤, fun h => by
    have hc : (mk V1TotalSchema.bot).toCoreTotalQuot =
        (mk V1TotalSchema.top).toCoreTotalQuot := congrArg toCoreTotalQuot h
    rw [toCoreTotalQuot_bot, toCoreTotalQuot_top] at hc
    exact TotalSchemaQuot.bot_ne_top _ _ hc⟩⟩

@[simp] theorem validates_top (v : Value) : (⊤ : V1TotalQuot).validates v ↔ True := by
  rw [← toCoreTotalQuot_validates]
  change (mk V1TotalSchema.top).toCoreTotalQuot.validates v ↔ True
  rw [toCoreTotalQuot_top, totalSchemaQuot_validates_top]

@[simp] theorem validates_bot (v : Value) : (⊥ : V1TotalQuot).validates v ↔ False := by
  rw [← toCoreTotalQuot_validates]
  change (mk V1TotalSchema.bot).toCoreTotalQuot.validates v ↔ False
  rw [toCoreTotalQuot_bot, totalSchemaQuot_validates_bot]

@[simp] theorem validates_sup (a b : V1TotalQuot) (v : Value) :
    (a ⊔ b).validates v ↔ a.validates v ∨ b.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (sup a b).toCoreTotalQuot.validates v ↔ a.validates v ∨ b.validates v
  rw [toCoreTotalQuot_sup, totalSchemaQuot_validates_sup,
      toCoreTotalQuot_validates, toCoreTotalQuot_validates]

@[simp] theorem validates_inf (a b : V1TotalQuot) (v : Value) :
    (a ⊓ b).validates v ↔ a.validates v ∧ b.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (inf a b).toCoreTotalQuot.validates v ↔ a.validates v ∧ b.validates v
  rw [toCoreTotalQuot_inf, totalSchemaQuot_validates_inf,
      toCoreTotalQuot_validates, toCoreTotalQuot_validates]

@[simp] theorem validates_compl (a : V1TotalQuot) (v : Value) :
    (aᶜ).validates v ↔ ¬ a.validates v := by
  rw [← toCoreTotalQuot_validates]
  change (compl a).toCoreTotalQuot.validates v ↔ ¬ a.validates v
  rw [toCoreTotalQuot_compl, totalSchemaQuot_validates_compl,
      toCoreTotalQuot_validates]

end V1TotalQuot

end DialectBooleanAlgebras

/-! ### 5. Exact Rational Arithmetic Bridge (`Decimal.toRat : Decimal → ℚ`) & `Preorder Decimal` -/

/-- Exact rational value of a JSON `Decimal`: `mantissa / 10 ^ scale : ℚ`. -/
def _root_.Jsonschema.Decimal.toRat (d : Decimal) : ℚ :=
  (d.mantissa : ℚ) / ((10 : ℚ) ^ d.scale)

private theorem pow10_cast_rat (n : Nat) : ((Decimal.pow10 n : Int) : ℚ) = (10 : ℚ) ^ n := by
  simp [Decimal.pow10]

private theorem pow10_pos_rat (n : Nat) : (0 : ℚ) < (10 : ℚ) ^ n := by
  positivity

private theorem pow10_ne_zero_rat (n : Nat) : (10 : ℚ) ^ n ≠ 0 :=
  ne_of_gt (pow10_pos_rat n)

@[simp]
theorem _root_.Jsonschema.Decimal.toRat_ofInt (n : Int) :
    (Decimal.ofInt n).toRat = (n : ℚ) := by
  simp [Decimal.toRat, Decimal.ofInt]

@[simp]
theorem _root_.Jsonschema.Decimal.toRat_ofNat (n : Nat) :
    (Decimal.ofNat n).toRat = (n : ℚ) := by
  simp [Decimal.toRat, Decimal.ofNat]

/-- `Decimal.eqv` is exact rational equality in `ℚ` (`d1.toRat = d2.toRat`). -/
theorem _root_.Jsonschema.Decimal.eqv_iff_toRat_eq (a b : Decimal) :
    a.eqv b ↔ a.toRat = b.toRat := by
  unfold Decimal.eqv Decimal.toRat
  rw [div_eq_div_iff (pow10_ne_zero_rat a.scale) (pow10_ne_zero_rat b.scale)]
  rw [← pow10_cast_rat, ← pow10_cast_rat]
  exact_mod_cast Iff.rfl

@[simp]
theorem _root_.Jsonschema.Decimal.toRat_normalize (d : Decimal) :
    d.normalize.toRat = d.toRat :=
  (Decimal.eqv_iff_toRat_eq d.normalize d).mp (Decimal.normalize_eqv d)

/-- `Decimal.le` is exact rational order in `ℚ` (`a.toRat ≤ b.toRat`). -/
theorem _root_.Jsonschema.Decimal.le_iff_toRat_le (a b : Decimal) :
    a.le b ↔ a.toRat ≤ b.toRat := by
  unfold Decimal.le Decimal.toRat
  rw [div_le_div_iff₀ (pow10_pos_rat a.scale) (pow10_pos_rat b.scale)]
  rw [← pow10_cast_rat, ← pow10_cast_rat]
  exact_mod_cast Iff.rfl

/-- `Decimal.lt` is exact strict rational order in `ℚ` (`a.toRat < b.toRat`). -/
theorem _root_.Jsonschema.Decimal.lt_iff_toRat_lt (a b : Decimal) :
    a.lt b ↔ a.toRat < b.toRat := by
  unfold Decimal.lt Decimal.toRat
  rw [div_lt_div_iff₀ (pow10_pos_rat a.scale) (pow10_pos_rat b.scale)]
  rw [← pow10_cast_rat, ← pow10_cast_rat]
  exact_mod_cast Iff.rfl

/-- `Preorder` on `Decimal` induced by exact mathematical value (`Decimal.le` / `Decimal.lt`). -/
instance instPreorderDecimal : Preorder Decimal where
  le := Decimal.le
  lt := Decimal.lt
  le_refl a := (Decimal.le_iff_toRat_le a a).mpr le_rfl
  le_trans a b c h1 h2 :=
    (Decimal.le_iff_toRat_le a c).mpr
      (((Decimal.le_iff_toRat_le a b).mp h1).trans ((Decimal.le_iff_toRat_le b c).mp h2))
  lt_iff_le_not_ge a b := by
    rw [Decimal.lt_iff_toRat_lt, Decimal.le_iff_toRat_le, Decimal.le_iff_toRat_le]
    exact lt_iff_le_not_ge

/-- `Decimal.isInteger` holds iff `d.toRat` is an integer in `ℚ`. -/
theorem _root_.Jsonschema.Decimal.isInteger_iff_toRat (d : Decimal) :
    d.isInteger ↔ ∃ z : ℤ, d.toRat = (z : ℚ) := by
  unfold Decimal.isInteger Decimal.toRat
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [div_eq_iff (pow10_ne_zero_rat d.scale), ← pow10_cast_rat]
    have hz' : (d.mantissa : ℚ) = ((Decimal.pow10 d.scale : ℤ) : ℚ) * (z : ℚ) := by
      exact_mod_cast hz
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [div_eq_iff (pow10_ne_zero_rat d.scale), ← pow10_cast_rat] at hz
    have : (d.mantissa : ℚ) = ((Decimal.pow10 d.scale * z : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this

/-- `Decimal.isMultipleOf` holds iff `x.toRat = k * d.toRat` for some integer `k : ℤ`. -/
theorem _root_.Jsonschema.Decimal.isMultipleOf_iff_toRat (x d : Decimal) :
    x.isMultipleOf d ↔ ∃ k : ℤ, x.toRat = (k : ℚ) * d.toRat := by
  unfold Decimal.isMultipleOf Decimal.toRat
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : ((x.mantissa * Decimal.pow10 d.scale : ℤ) : ℚ) =
        ((d.mantissa * Decimal.pow10 x.scale * k : ℤ) : ℚ) := by
      exact_mod_cast hk
    push_cast [pow10_cast_rat] at hk'
    have hx := pow10_ne_zero_rat x.scale
    have hd := pow10_ne_zero_rat d.scale
    field_simp
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hx := pow10_ne_zero_rat x.scale
    have hd := pow10_ne_zero_rat d.scale
    have hq : (x.mantissa : ℚ) * (10 : ℚ) ^ d.scale =
        (d.mantissa : ℚ) * (10 : ℚ) ^ x.scale * (k : ℚ) := by
      field_simp at hk
      linarith
    have hq' : ((x.mantissa * Decimal.pow10 d.scale : ℤ) : ℚ) =
        ((d.mantissa * Decimal.pow10 x.scale * k : ℤ) : ℚ) := by
      push_cast [pow10_cast_rat]; exact hq
    exact_mod_cast hq'

/-- Full-spec rational-equality invariance: mathematically equal `ℚ` numbers validate identically
under **any** JSON Schema `s` (zero restrictions!). -/
theorem validatesClosed_of_toRat_eq (spec : Specification) (s : Schema)
    {d1 d2 : Decimal} (h : d1.toRat = d2.toRat) :
    ValidatesClosed spec s (.num d1) ↔ ValidatesClosed spec s (.num d2) :=
  validatesClosed_of_decimal_eqv spec s ((Decimal.eqv_iff_toRat_eq d1 d2).mpr h)

/-! ### 6. `Fintype SimpleType` & `Finset` Subsumption Bridges -/

/-- `SimpleType` has exactly 7 inhabitants (`null`, `boolean`, `object`, `array`, `number`,
`string`, `integer`). -/
instance instFintypeSimpleType : Fintype SimpleType where
  elems := {.null, .boolean, .object, .array, .number, .string, .integer}
  complete x := by cases x <;> decide

theorem card_simpleType : Fintype.card SimpleType = 7 := rfl

/-- `type` subsumption stated directly over `Finset SimpleType`. -/
theorem mkTypes_subsumes_of_toFinset_subset (spec : Specification) {ts1 ts2 : List SimpleType}
    (hsub : ts1.toFinset ⊆ ts2.toFinset) :
    SchemaSubsumes spec (mkTypes ts1) (mkTypes ts2) :=
  type_subset_subsumes spec fun t ht => by
    have := hsub (List.mem_toFinset.mpr ht)
    exact List.mem_toFinset.mp this

/-- `required` subsumption (antitone) stated directly over `Finset String`. -/
theorem mkRequired_subsumes_of_toFinset_subset (spec : Specification) {r1 r2 : List String}
    (hsub : r2.toFinset ⊆ r1.toFinset) :
    SchemaSubsumes spec (mkRequired r1) (mkRequired r2) :=
  required_subset_subsumes spec fun k hk => by
    have := hsub (List.mem_toFinset.mpr hk)
    exact List.mem_toFinset.mp this

/-- `type` quotient equality when two `type` lists have the same `Finset`. -/
theorem mkTypes_quot_eq_of_toFinset_eq (spec : Specification) {ts1 ts2 : List SimpleType}
    (heq : ts1.toFinset = ts2.toFinset) :
    SchemaQuot.mk (spec := spec) (mkTypes ts1) = SchemaQuot.mk (mkTypes ts2) :=
  SchemaQuot.le_antisymm
    (mkTypes_subsumes_of_toFinset_subset spec (le_of_eq heq))
    (mkTypes_subsumes_of_toFinset_subset spec (le_of_eq heq.symm))

/-- `required` quotient equality when two `required` lists have the same `Finset`. -/
theorem mkRequired_quot_eq_of_toFinset_eq (spec : Specification) {r1 r2 : List String}
    (heq : r1.toFinset = r2.toFinset) :
    SchemaQuot.mk (spec := spec) (mkRequired r1) = SchemaQuot.mk (mkRequired r2) :=
  SchemaQuot.le_antisymm
    (mkRequired_subsumes_of_toFinset_subset spec (le_of_eq heq.symm))
    (mkRequired_subsumes_of_toFinset_subset spec (le_of_eq heq))

/-! ### 7. Countability & Cantor Impossibility of `CompleteLattice (TotalSchemaQuot ...)` -/

section CountableAndIncompleteness

instance : Countable Decimal :=
  Function.Injective.countable (f := fun d : Decimal => (d.mantissa, d.scale)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Decimal.ext h.1 h.2

/-- Prefix-free binary tree encoding for proving countability of nested JSON `Value`s and `Schema`s. -/
private inductive BitTree where
  | leaf (n : Nat)
  | node (l r : BitTree)

private def natToPrefixBits (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

private theorem natToPrefixBits_prefix_inj {n1 n2 : Nat} {t1 t2 : List Bool}
    (h : natToPrefixBits n1 ++ t1 = natToPrefixBits n2 ++ t2) :
    n1 = n2 ∧ t1 = t2 := by
  induction n1 generalizing n2 with
  | zero =>
    cases n2 with
    | zero => simpa [natToPrefixBits] using h
    | succ k => simp [natToPrefixBits, List.replicate_succ] at h
  | succ k1 ih =>
    cases n2 with
    | zero => simp [natToPrefixBits, List.replicate_succ] at h
    | succ k2 =>
      simp only [natToPrefixBits, List.replicate_succ, List.cons_append, List.cons.injEq,
                 true_and] at h
      have ⟨hk, ht⟩ := ih h
      exact ⟨congrArg Nat.succ hk, ht⟩

private def BitTree.toBits : BitTree → List Bool
  | .leaf n => false :: natToPrefixBits n
  | .node l r => true :: (l.toBits ++ r.toBits)

private theorem BitTree.toBits_prefix_inj (a b : BitTree) (t1 t2 : List Bool)
    (h : a.toBits ++ t1 = b.toBits ++ t2) : a = b ∧ t1 = t2 := by
  induction a generalizing b t1 t2 with
  | leaf n1 =>
    cases b with
    | leaf n2 =>
      simp only [BitTree.toBits, List.cons_append, List.cons.injEq, true_and] at h
      have ⟨hn, ht⟩ := natToPrefixBits_prefix_inj h
      exact ⟨congrArg BitTree.leaf hn, ht⟩
    | node _ _ => simp [BitTree.toBits] at h
  | node l1 r1 ihl ihr =>
    cases b with
    | leaf _ => simp [BitTree.toBits] at h
    | node l2 r2 =>
      simp only [BitTree.toBits, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      have ⟨hl, hrest⟩ := ihl l2 (r1.toBits ++ t1) (r2.toBits ++ t2) h
      have ⟨hr, ht⟩ := ihr r2 t1 t2 hrest
      exact ⟨by rw [hl, hr], ht⟩

private instance : Countable BitTree :=
  Function.Injective.countable (f := BitTree.toBits) fun a b h =>
    (BitTree.toBits_prefix_inj a b [] [] (by simpa using h)).1

private def encBool (b : Bool) : BitTree := .leaf (if b then 1 else 0)
private def encNat (n : Nat) : BitTree := .leaf n
private def encInt (i : Int) : BitTree :=
  match i with
  | .ofNat n => .node (.leaf 0) (.leaf n)
  | .negSucc n => .node (.leaf 1) (.leaf n)
private def encDec (d : Decimal) : BitTree := .node (encInt d.mantissa) (encNat d.scale)
private def encList {α : Type} (f : α → BitTree) : List α → BitTree
  | [] => .leaf 0
  | x :: xs => .node (f x) (encList f xs)
private def encOpt {α : Type} (f : α → BitTree) : Option α → BitTree
  | none => .leaf 0
  | some x => .node (.leaf 1) (f x)
private def encStr (s : String) : BitTree := encList (fun c => .leaf c.val.toNat) s.toList
private def encSimpleType (t : SimpleType) : BitTree :=
  .leaf (match t with
    | .null => 0 | .boolean => 1 | .object => 2 | .array => 3
    | .number => 4 | .string => 5 | .integer => 6)

private theorem encBool_inj : Function.Injective encBool := by
  intro a b h; cases a <;> cases b <;> simp [encBool] at h ⊢
private theorem encInt_inj : Function.Injective encInt := by
  intro a b h; cases a <;> cases b <;> simp [encInt] at h ⊢; exact h; exact h
private theorem encDec_inj : Function.Injective encDec := by
  intro a b h; cases a; cases b; simp [encDec, encNat] at h
  exact Decimal.ext (encInt_inj h.1) h.2
private theorem encList_inj {α : Type} {f : α → BitTree} (hf : Function.Injective f) :
    Function.Injective (encList f) := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [encList] at h ⊢
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [encList] at h
    | cons y ys => simp [encList] at h; exact congrArg₂ List.cons (hf h.1) (ih h.2)
private theorem encOpt_inj {α : Type} {f : α → BitTree} (hf : Function.Injective f) :
    Function.Injective (encOpt f) := by
  intro a b h; cases a <;> cases b <;> simp [encOpt] at h ⊢; exact hf h
private theorem encStr_inj : Function.Injective encStr := by
  intro a b h
  have hl := encList_inj (fun c1 c2 hc => by
    simp only [BitTree.leaf.injEq] at hc
    exact Char.ext (UInt32.toNat_inj.mp hc)) h
  exact String.ext_iff.mpr hl
private theorem encSimpleType_inj : Function.Injective encSimpleType := by
  intro a b h; cases a <;> cases b <;> simp [encSimpleType] at h ⊢

mutual
private def encValue : Value → BitTree
  | .null => .leaf 0
  | .bool b => .node (.leaf 1) (encBool b)
  | .num d => .node (.leaf 2) (encDec d)
  | .str s => .node (.leaf 3) (encStr s)
  | .arr xs => .node (.leaf 4) (encValueList xs)
  | .obj fs => .node (.leaf 5) (encValueFields fs)

private def encValueList : List Value → BitTree
  | [] => .leaf 0
  | x :: xs => .node (encValue x) (encValueList xs)

private def encValueFields : List (String × Value) → BitTree
  | [] => .leaf 0
  | (k, v) :: fs => .node (.node (encStr k) (encValue v)) (encValueFields fs)
end

private theorem encValue_inj : Function.Injective encValue := by
  have hstrong : ∀ (n : Nat) (a b : Value), sizeOf a ≤ n → encValue a = encValue b → a = b := by
    intro n
    induction n with
    | zero => intro a; cases a <;> simp
    | succ k ih =>
      intro a b hle heq
      cases a <;> cases b <;>
        simp only [encValue, BitTree.node.injEq, BitTree.leaf.injEq, reduceCtorEq] at heq <;>
        try (exfalso; omega)
      · rfl
      · exact congrArg Value.bool (encBool_inj heq.2)
      · exact congrArg Value.num (encDec_inj heq.2)
      · exact congrArg Value.str (encStr_inj heq.2)
      · rename_i xs ys
        have hxs : ∀ l1 l2 : List Value, sizeOf l1 ≤ k →
            encValueList l1 = encValueList l2 → l1 = l2 := by
          intro l1
          induction l1 with
          | nil => intro l2 _ hl; cases l2 <;> simp [encValueList] at hl ⊢
          | cons x r1 ihr =>
            intro l2 hl hll
            cases l2 with
            | nil => simp [encValueList] at hll
            | cons y r2 =>
              simp only [List.cons.sizeOf_spec] at hl
              simp only [encValueList, BitTree.node.injEq] at hll
              exact congrArg₂ List.cons (ih x y (by omega) hll.1) (ihr r2 (by omega) hll.2)
        simp only [Value.arr.sizeOf_spec] at hle
        exact congrArg Value.arr (hxs xs ys (by omega) heq.2)
      · rename_i fs1 fs2
        have hfs : ∀ l1 l2 : List (String × Value), sizeOf l1 ≤ k →
            encValueFields l1 = encValueFields l2 → l1 = l2 := by
          intro l1
          induction l1 with
          | nil => intro l2 _ hl; cases l2 <;> simp [encValueFields] at hl ⊢
          | cons p1 r1 ihr =>
            intro l2 hl hll
            cases l2 with
            | nil => simp [encValueFields] at hll
            | cons p2 r2 =>
              rcases p1 with ⟨k1, v1⟩; rcases p2 with ⟨k2, v2⟩
              simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hl
              simp only [encValueFields, BitTree.node.injEq] at hll
              exact congrArg₂ List.cons (Prod.ext (encStr_inj hll.1.1) (ih v1 v2 (by omega) hll.1.2))
                (ihr r2 (by omega) hll.2)
        simp only [Value.obj.sizeOf_spec] at hle
        exact congrArg Value.obj (hfs fs1 fs2 (by omega) heq.2)
  exact fun a b h => hstrong (sizeOf a) a b (Nat.le_refl _) h

instance : Countable Value := Function.Injective.countable encValue_inj

mutual
private def encSchema : Schema → BitTree
  | .bool b => .node (.leaf 0) (encBool b)
  | .obj o => .node (.leaf 1) (encSchemaObj o)

private def encSchemaList : List Schema → BitTree
  | [] => .leaf 0
  | s :: rest => .node (encSchema s) (encSchemaList rest)

private def encSchemaOpt : Option Schema → BitTree
  | none => .leaf 0
  | some s => .node (.leaf 1) (encSchema s)

private def encSchemaOptList : Option (List Schema) → BitTree
  | none => .leaf 0
  | some ss => .node (.leaf 1) (encSchemaList ss)

private def encSchemaAssoc : List (String × Schema) → BitTree
  | [] => .leaf 0
  | (k, s) :: rest => .node (.node (encStr k) (encSchema s)) (encSchemaAssoc rest)

private def encSchemaOptAssoc : Option (List (String × Schema)) → BitTree
  | none => .leaf 0
  | some ps => .node (.leaf 1) (encSchemaAssoc ps)

private def encSchemaObj (o : SchemaObj) : BitTree :=
  match o with
  | SchemaObj.mk id schemaUri anchor dynamicAnchor ref dynamicRef defs vocabulary comment
      allOf anyOf oneOf not_ if_ then_ else_ depSchemas
      prefixItems items contains maxContains minContains
      properties patProps addProps propNames
      unevalItems unevalProps
      type_ enum_ const_ multipleOf maximum exMax minimum exMin
      maxLen minLen pattern maxItems minItems uniqueItems maxProps minProps required depReq
      format contentEnc contentMedia contentSchema
      title desc default_ deprecated readOnly writeOnly examples unknown =>
    let core := BitTree.node
      (BitTree.node (BitTree.node (encOpt encStr id) (encOpt encStr schemaUri))
                    (BitTree.node (encOpt encStr anchor) (encOpt encStr dynamicAnchor)))
      (BitTree.node (BitTree.node (encOpt encStr ref) (encOpt encStr dynamicRef))
                    (BitTree.node (encSchemaAssoc defs)
                      (BitTree.node (encOpt (encList fun p => .node (encStr p.1) (encBool p.2)) vocabulary)
                                    (encOpt encStr comment))))
    let logic := BitTree.node
      (BitTree.node (BitTree.node (encSchemaOptList allOf) (encSchemaOptList anyOf))
                    (BitTree.node (encSchemaOptList oneOf) (encSchemaOpt not_)))
      (BitTree.node (BitTree.node (encSchemaOpt if_) (encSchemaOpt then_))
                    (BitTree.node (encSchemaOpt else_) (encSchemaOptAssoc depSchemas)))
    let arrObj := BitTree.node
      (BitTree.node (BitTree.node (encSchemaOptList prefixItems) (encSchemaOpt items))
                    (BitTree.node (encSchemaOpt contains)
                      (BitTree.node (encOpt encNat maxContains) (encOpt encNat minContains))))
      (BitTree.node (BitTree.node (encSchemaOptAssoc properties) (encSchemaOptAssoc patProps))
                    (BitTree.node (encSchemaOpt addProps) (encSchemaOpt propNames)))
    let uneval := BitTree.node (encSchemaOpt unevalItems) (encSchemaOpt unevalProps)
    let val1 := BitTree.node
      (BitTree.node (BitTree.node (encOpt (encList encSimpleType) type_) (encOpt (encList encValue) enum_))
                    (BitTree.node (encOpt encValue const_) (encOpt encDec multipleOf)))
      (BitTree.node (BitTree.node (encOpt encDec maximum) (encOpt encDec exMax))
                    (BitTree.node (encOpt encDec minimum) (encOpt encDec exMin)))
    let val2 := BitTree.node
      (BitTree.node (BitTree.node (encOpt encNat maxLen) (encOpt encNat minLen))
                    (BitTree.node (encOpt encStr pattern)
                      (BitTree.node (encOpt encNat maxItems) (encOpt encNat minItems))))
      (BitTree.node (BitTree.node (encOpt encBool uniqueItems)
                      (BitTree.node (encOpt encNat maxProps) (encOpt encNat minProps)))
                    (BitTree.node (encOpt (encList encStr) required)
                                  (encOpt (encList fun p => .node (encStr p.1) (encList encStr p.2)) depReq)))
    let meta1 := BitTree.node
      (BitTree.node (encOpt encStr format) (encOpt encStr contentEnc))
      (BitTree.node (encOpt encStr contentMedia) (encOpt encValue contentSchema))
    let meta2 := BitTree.node
      (BitTree.node (BitTree.node (encOpt encStr title) (encOpt encStr desc))
                    (BitTree.node (encOpt encValue default_) (encOpt encBool deprecated)))
      (BitTree.node (BitTree.node (encOpt encBool readOnly) (encOpt encBool writeOnly))
                    (BitTree.node (encOpt (encList encValue) examples)
                                  (encList (fun p => .node (encStr p.1) (encValue p.2)) unknown)))
    BitTree.node (BitTree.node (BitTree.node core logic) (BitTree.node arrObj uneval))
                 (BitTree.node (BitTree.node val1 val2) (BitTree.node meta1 meta2))
end

private theorem encSchema_inj : Function.Injective encSchema := by
  have hstrong : ∀ (n : Nat),
      (∀ (a b : Schema), sizeOf a ≤ n → encSchema a = encSchema b → a = b) ∧
      (∀ (a b : SchemaObj), sizeOf a ≤ n → encSchemaObj a = encSchemaObj b → a = b) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro a; cases a <;> simp
      · intro a; cases a; simp
    | succ k ih =>
      have hList : ∀ l1 l2 : List Schema, sizeOf l1 ≤ k → encSchemaList l1 = encSchemaList l2 → l1 = l2 := by
        intro l1
        induction l1 with
        | nil => intro l2 _ h; cases l2 <;> simp [encSchemaList] at h ⊢
        | cons x r1 ihr =>
          intro l2 hl h
          cases l2 with
          | nil => simp [encSchemaList] at h
          | cons y r2 =>
            simp only [List.cons.sizeOf_spec] at hl
            simp only [encSchemaList, BitTree.node.injEq] at h
            exact congrArg₂ List.cons (ih.1 x y (by omega) h.1) (ihr r2 (by omega) h.2)
      have hOpt : ∀ o1 o2 : Option Schema, sizeOf o1 ≤ k → encSchemaOpt o1 = encSchemaOpt o2 → o1 = o2 := by
        intro o1 o2 ho h
        cases o1 <;> cases o2 <;> simp [encSchemaOpt] at h ⊢
        rename_i s1 s2; simp only [Option.some.sizeOf_spec] at ho
        exact ih.1 s1 s2 (by omega) h
      have hOptList : ∀ o1 o2 : Option (List Schema), sizeOf o1 ≤ k →
          encSchemaOptList o1 = encSchemaOptList o2 → o1 = o2 := by
        intro o1 o2 ho h
        cases o1 <;> cases o2 <;> simp [encSchemaOptList] at h ⊢
        rename_i l1 l2; simp only [Option.some.sizeOf_spec] at ho
        exact hList l1 l2 (by omega) h
      have hAssoc : ∀ l1 l2 : List (String × Schema), sizeOf l1 ≤ k →
          encSchemaAssoc l1 = encSchemaAssoc l2 → l1 = l2 := by
        intro l1
        induction l1 with
        | nil => intro l2 _ h; cases l2 <;> simp [encSchemaAssoc] at h ⊢
        | cons p1 r1 ihr =>
          intro l2 hl h
          cases l2 with
          | nil => simp [encSchemaAssoc] at h
          | cons p2 r2 =>
            rcases p1 with ⟨k1, s1⟩; rcases p2 with ⟨k2, s2⟩
            simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hl
            simp only [encSchemaAssoc, BitTree.node.injEq] at h
            exact congrArg₂ List.cons (Prod.ext (encStr_inj h.1.1) (ih.1 s1 s2 (by omega) h.1.2))
              (ihr r2 (by omega) h.2)
      have hOptAssoc : ∀ o1 o2 : Option (List (String × Schema)), sizeOf o1 ≤ k →
          encSchemaOptAssoc o1 = encSchemaOptAssoc o2 → o1 = o2 := by
        intro o1 o2 ho h
        cases o1 <;> cases o2 <;> simp [encSchemaOptAssoc] at h ⊢
        rename_i l1 l2; simp only [Option.some.sizeOf_spec] at ho
        exact hAssoc l1 l2 (by omega) h
      have hVocab : Function.Injective (encOpt (encList fun p : String × Bool => BitTree.node (encStr p.1) (encBool p.2))) :=
        encOpt_inj (encList_inj fun p1 p2 hp => by
          rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
          simp only [BitTree.node.injEq] at hp
          exact Prod.ext (encStr_inj hp.1) (encBool_inj hp.2))
      have hDepReq : Function.Injective (encOpt (encList fun p : String × List String => BitTree.node (encStr p.1) (encList encStr p.2))) :=
        encOpt_inj (encList_inj fun p1 p2 hp => by
          rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
          simp only [BitTree.node.injEq] at hp
          exact Prod.ext (encStr_inj hp.1) (encList_inj encStr_inj hp.2))
      constructor
      · intro a b hle h
        cases a <;> cases b <;> simp only [encSchema, BitTree.node.injEq, BitTree.leaf.injEq] at h
        · exact congrArg Schema.bool (encBool_inj h.2)
        · cases h.1
        · cases h.1
        · simp only [Schema.obj.sizeOf_spec] at hle
          exact congrArg Schema.obj (ih.2 _ _ (by omega) h.2)
      · intro a b hle h
        cases a; cases b
        simp only [SchemaObj.mk.sizeOf_spec] at hle
        simp only [encSchemaObj, BitTree.node.injEq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, ⟨h8, h9⟩⟩⟩⟩,
                         ⟨⟨⟨h10, h11⟩, ⟨h12, h13⟩⟩, ⟨⟨h14, h15⟩, ⟨h16, h17⟩⟩⟩⟩,
                        ⟨⟨⟨⟨h18, h19⟩, ⟨h20, ⟨h21, h22⟩⟩⟩, ⟨⟨h23, h24⟩, ⟨h25, h26⟩⟩⟩,
                         ⟨h27, h28⟩⟩⟩,
                       ⟨⟨⟨⟨⟨h29, h30⟩, ⟨h31, h32⟩⟩, ⟨⟨h33, h34⟩, ⟨h35, h36⟩⟩⟩,
                         ⟨⟨⟨h37, h38⟩, ⟨h39, ⟨h40, h41⟩⟩⟩, ⟨⟨h42, ⟨h43, h44⟩⟩, ⟨h45, h46⟩⟩⟩⟩,
                        ⟨⟨⟨h47, h48⟩, ⟨h49, h50⟩⟩,
                         ⟨⟨⟨h51, h52⟩, ⟨h53, h54⟩⟩, ⟨⟨h55, h56⟩, ⟨h57, h58⟩⟩⟩⟩⟩⟩
        have e1 := encOpt_inj encStr_inj h1; subst e1
        have e2 := encOpt_inj encStr_inj h2; subst e2
        have e3 := encOpt_inj encStr_inj h3; subst e3
        have e4 := encOpt_inj encStr_inj h4; subst e4
        have e5 := encOpt_inj encStr_inj h5; subst e5
        have e6 := encOpt_inj encStr_inj h6; subst e6
        have e7 := hAssoc _ _ (by omega) h7; subst e7
        have e8 := hVocab h8; subst e8
        have e9 := encOpt_inj encStr_inj h9; subst e9
        have e10 := hOptList _ _ (by omega) h10; subst e10
        have e11 := hOptList _ _ (by omega) h11; subst e11
        have e12 := hOptList _ _ (by omega) h12; subst e12
        have e13 := hOpt _ _ (by omega) h13; subst e13
        have e14 := hOpt _ _ (by omega) h14; subst e14
        have e15 := hOpt _ _ (by omega) h15; subst e15
        have e16 := hOpt _ _ (by omega) h16; subst e16
        have e17 := hOptAssoc _ _ (by omega) h17; subst e17
        have e18 := hOptList _ _ (by omega) h18; subst e18
        have e19 := hOpt _ _ (by omega) h19; subst e19
        have e20 := hOpt _ _ (by omega) h20; subst e20
        have e21 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h21; subst e21
        have e22 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h22; subst e22
        have e23 := hOptAssoc _ _ (by omega) h23; subst e23
        have e24 := hOptAssoc _ _ (by omega) h24; subst e24
        have e25 := hOpt _ _ (by omega) h25; subst e25
        have e26 := hOpt _ _ (by omega) h26; subst e26
        have e27 := hOpt _ _ (by omega) h27; subst e27
        have e28 := hOpt _ _ (by omega) h28; subst e28
        have e29 := encOpt_inj (encList_inj encSimpleType_inj) h29; subst e29
        have e30 := encOpt_inj (encList_inj encValue_inj) h30; subst e30
        have e31 := encOpt_inj encValue_inj h31; subst e31
        have e32 := encOpt_inj encDec_inj h32; subst e32
        have e33 := encOpt_inj encDec_inj h33; subst e33
        have e34 := encOpt_inj encDec_inj h34; subst e34
        have e35 := encOpt_inj encDec_inj h35; subst e35
        have e36 := encOpt_inj encDec_inj h36; subst e36
        have e37 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h37; subst e37
        have e38 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h38; subst e38
        have e39 := encOpt_inj encStr_inj h39; subst e39
        have e40 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h40; subst e40
        have e41 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h41; subst e41
        have e42 := encOpt_inj encBool_inj h42; subst e42
        have e43 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h43; subst e43
        have e44 := encOpt_inj (fun _ _ hn => by simpa [encNat] using hn) h44; subst e44
        have e45 := encOpt_inj (encList_inj encStr_inj) h45; subst e45
        have e46 := hDepReq h46; subst e46
        have e47 := encOpt_inj encStr_inj h47; subst e47
        have e48 := encOpt_inj encStr_inj h48; subst e48
        have e49 := encOpt_inj encStr_inj h49; subst e49
        have e50 := encOpt_inj encValue_inj h50; subst e50
        have e51 := encOpt_inj encStr_inj h51; subst e51
        have e52 := encOpt_inj encStr_inj h52; subst e52
        have e53 := encOpt_inj encValue_inj h53; subst e53
        have e54 := encOpt_inj encBool_inj h54; subst e54
        have e55 := encOpt_inj encBool_inj h55; subst e55
        have e56 := encOpt_inj encBool_inj h56; subst e56
        have e57 := encOpt_inj (encList_inj encValue_inj) h57; subst e57
        have e58 := encList_inj (fun p1 p2 hp => by
          rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
          simp only [BitTree.node.injEq] at hp
          exact Prod.ext (encStr_inj hp.1) (encValue_inj hp.2)) h58; subst e58
        rfl
  exact fun a b h => (hstrong (sizeOf a)).1 a b (Nat.le_refl _) h

instance : Countable Schema := Function.Injective.countable encSchema_inj

instance (reg : Registry) (ctx : EvalCtx) : Countable (TotalSchema reg ctx) :=
  Function.Injective.countable (f := TotalSchema.schema) fun a b h => by
    cases a; cases b; simp only at h; subst h; rfl

instance (reg : Registry) (ctx : EvalCtx) : Countable (TotalSchemaQuot reg ctx) :=
  Quotient.countable

private def natAtom (spec : Specification) (n : Nat) :
    TotalSchemaQuot Registry.empty (closedCtx spec) :=
  TotalSchemaQuot.ofGuarded (mkConst (.num (Decimal.ofNat n))) rfl
    (Guarded.of_isSelfContained rfl)

private theorem natAtom_validates_iff (spec : Specification)
    (hv : spec.vocabularies.validation = true) (n : Nat) (v : Value) :
    (natAtom spec n).validates v ↔ v.eqv (.num (Decimal.ofNat n)) := by
  change ValidatesClosed spec (mkConst (.num (Decimal.ofNat n))) v ↔ v.eqv (.num (Decimal.ofNat n))
  have hfast := evalFastNoAnnot_iff_validatesClosed spec (mkConst (.num (Decimal.ofNat n)))
    v rfl (by simp [mkConst, noSubVocabSwitch, optBool])
  rw [← hfast, mkConst, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  cases spec.vocabularies.applicator <;> cases v <;>
    simp [evalValidationB, hv, optBool, checkConstB, Value.eqvB_iff_eqv]

private theorem natAtom_le_compl_of_ne (spec : Specification)
    (hv : spec.vocabularies.validation = true)
    [Fact ((closedCtx spec).spec.vocabularies.applicator = true)]
    {n m : Nat} (hne : n ≠ m) :
    natAtom spec n ≤ (natAtom spec m)ᶜ := by
  rw [TotalSchemaQuot.le_iff_validates]
  intro v hvn
  rw [totalSchemaQuot_validates_compl, natAtom_validates_iff spec hv m v]
  rw [natAtom_validates_iff spec hv n v] at hvn
  intro hvm
  have heq := Value.eqv_trans (Value.eqv_symm hvn) hvm
  rw [Value.eqv.eq_def] at heq
  dsimp only at heq
  rw [Decimal.eqv_iff_toRat_eq] at heq
  simp only [Decimal.toRat_ofNat, Nat.cast_inj] at heq
  exact hne heq

/--
**Cantor Incompleteness Theorem for JSON Schema Boolean Algebras**:
For any specification with `validation = true` and `applicator = true` (including Draft 2020-12
and JSON Schema v1), the semantic Boolean algebra `(TotalSchemaQuot Registry.empty (closedCtx spec), ≤)`
is **provably NOT order-complete**: arbitrary suprema (`IsLUB`) do not exist, because
the singleton atoms `{"const": n}` would otherwise embed `Set ℕ` injectively into the countable
quotient, contradicting Cantor's theorem!
-/
theorem not_exists_all_lub_totalSchemaQuot (spec : Specification)
    (hv : spec.vocabularies.validation = true)
    [Fact ((closedCtx spec).spec.vocabularies.applicator = true)] :
    ¬∃ sSup : Set (TotalSchemaQuot Registry.empty (closedCtx spec)) →
        TotalSchemaQuot Registry.empty (closedCtx spec),
      ∀ S, IsLUB S (sSup S) := by
  rintro ⟨sSup, hLUB⟩
  let g : Set Nat → TotalSchemaQuot Registry.empty (closedCtx spec) :=
    fun A => sSup ((natAtom spec) '' A)
  have hg_mem : ∀ (A : Set Nat) (m : Nat),
      (g A).validates (.num (Decimal.ofNat m)) ↔ m ∈ A := by
    intro A m
    constructor
    · intro hval
      by_contra hnot
      have hub : (natAtom spec m)ᶜ ∈ upperBounds ((natAtom spec) '' A) := by
        rintro q ⟨n, hnA, rfl⟩
        exact natAtom_le_compl_of_ne spec hv (fun heq => hnot (heq ▸ hnA))
      have hle : g A ≤ (natAtom spec m)ᶜ := (hLUB ((natAtom spec) '' A)).2 hub
      have hnotm : ¬(natAtom spec m).validates (.num (Decimal.ofNat m)) := by
        have := (TotalSchemaQuot.le_iff_validates _ _).mp hle (.num (Decimal.ofNat m)) hval
        rwa [totalSchemaQuot_validates_compl] at this
      exact hnotm ((natAtom_validates_iff spec hv m _).mpr (Value.eqv_refl _))
    · intro hmA
      have hle : natAtom spec m ≤ g A :=
        (hLUB ((natAtom spec) '' A)).1 ⟨m, hmA, rfl⟩
      exact (TotalSchemaQuot.le_iff_validates _ _).mp hle _
        ((natAtom_validates_iff spec hv m _).mpr (Value.eqv_refl _))
  have hginj : Function.Injective g := by
    intro A B hAB
    ext m
    rw [← hg_mem A m, ← hg_mem B m, hAB]
  have : Countable (Set Nat) := Function.Injective.countable hginj
  obtain ⟨e, he⟩ := exists_surjective_nat (Set Nat)
  let D : Set Nat := { n | n ∉ e n }
  obtain ⟨k, hk⟩ := he D
  have hiff : k ∈ D ↔ k ∉ e k := Iff.rfl
  rw [hk] at hiff
  by_cases hke : k ∈ D
  · exact (hiff.mp hke) hke
  · exact hke (hiff.mpr hke)

/-- Corollary: no `CompleteLattice` structure on `TotalSchemaQuot Registry.empty (closedCtx spec)`
can extend its canonical semantic subsumption `PartialOrder`! -/
theorem not_completeLattice_extending_order (spec : Specification)
    (hv : spec.vocabularies.validation = true)
    [Fact ((closedCtx spec).spec.vocabularies.applicator = true)]
    (cl : CompleteLattice (TotalSchemaQuot Registry.empty (closedCtx spec))) :
    cl.toPartialOrder ≠ (inferInstance : PartialOrder _) := by
  intro heq
  have hle : ∀ a b : TotalSchemaQuot Registry.empty (closedCtx spec),
      @LE.le _ cl.toLE a b ↔ a ≤ b := by
    intro a b
    exact iff_of_eq (congrArg (fun p : PartialOrder _ => p.le a b) heq)
  apply not_exists_all_lub_totalSchemaQuot spec hv
  refine ⟨@sSup _ cl.toSupSet, fun S => ?_⟩
  have h := @isLUB_sSup _ cl.toCompleteSemilatticeSup S
  constructor
  · intro x hx
    exact (hle _ _).mp (h.1 hx)
  · intro b hb
    exact (hle _ _).mp (h.2 fun x hx => (hle _ _).mpr (hb hx))

end CountableAndIncompleteness

/-! ### 7. Decidable-Fragment Sublattice (`DecidableSchemaQuot`) with Mathlib `BooleanAlgebra`, `DecidableLE`, & `DecidableEq` -/

section DecidableSublattice

open Jsonschema.Decide

/-- A core `Schema` lying in the sound & complete 28-keyword decidable fragment
(`Jsonschema.Decide.isDecidableFragment`). -/
abbrev DecidableSchema : Type :=
  { s : Schema // isDecidableFragment s = true }

/-- Top schema (`true`) in `DecidableSchema`. -/
def DecidableSchema.top : DecidableSchema := ⟨.bool true, rfl⟩

/-- Bottom schema (`false`) in `DecidableSchema`. -/
def DecidableSchema.bot : DecidableSchema := ⟨.bool false, rfl⟩

/-- Negation (`{"not": a}`) preserving membership in `DecidableSchema`. -/
def DecidableSchema.not (a : DecidableSchema) : DecidableSchema :=
  ⟨mkNot a.val, by
    rw [mkNot, isDecidableFragment_obj_unfold, objIsDecidable_unfold]
    simp [optDec, optListDec, optAssocDec, a.property]⟩

/-- Conjunction (`{"allOf": [a, b]}`) preserving membership in `DecidableSchema`. -/
def DecidableSchema.and (a b : DecidableSchema) : DecidableSchema :=
  ⟨mkAllOf [a.val, b.val], by
    rw [mkAllOf, isDecidableFragment_obj_unfold, objIsDecidable_unfold]
    simp [optDec, optListDec, listDec, optAssocDec, a.property, b.property]⟩

/-- Disjunction (`{"anyOf": [a, b]}`) preserving membership in `DecidableSchema`. -/
def DecidableSchema.or (a b : DecidableSchema) : DecidableSchema :=
  ⟨mkAnyOf [a.val, b.val], by
    rw [mkAnyOf, isDecidableFragment_obj_unfold, objIsDecidable_unfold]
    simp [optDec, optListDec, listDec, optAssocDec, a.property, b.property]⟩

/-- Semantic equivalence on `DecidableSchema` over all `WellFormed` JSON values. -/
def DecidableSchema.Equiv (spec : Specification) (a b : DecidableSchema) : Prop :=
  SchemaEquivWF spec a.val b.val

/-- `Setoid` packaging `DecidableSchema.Equiv spec`. -/
def DecidableSchema.setoid (spec : Specification) : Setoid DecidableSchema where
  r := DecidableSchema.Equiv spec
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h v hwf => (h v hwf).symm,
            fun h1 h2 v hwf => (h1 v hwf).trans (h2 v hwf)⟩

/-- Quotient of the 28-keyword decidable JSON Schema fragment modulo semantic equivalence on
`WellFormed` JSON values (`SchemaEquivWF spec`). Forms a full Mathlib `BooleanAlgebra` with
**computable** `DecidableLE` and `DecidableEq` instances backed by `decideSubsumes`! -/
def DecidableSchemaQuot (spec : Specification) : Type :=
  Quotient (DecidableSchema.setoid spec)

namespace DecidableSchemaQuot

/-- Canonical projection into `DecidableSchemaQuot spec`. -/
def mk {spec : Specification} (s : DecidableSchema) : DecidableSchemaQuot spec :=
  Quotient.mk (DecidableSchema.setoid spec) s

/-- Convenience constructor from a raw `Schema` with a proof `isDecidableFragment s = true`. -/
def ofSchema {spec : Specification} (s : Schema) (h : isDecidableFragment s = true := by decide) :
    DecidableSchemaQuot spec :=
  mk ⟨s, h⟩

/-- Unary induction principle on `DecidableSchemaQuot spec`. -/
@[elab_as_elim]
theorem ind {spec : Specification} {motive : DecidableSchemaQuot spec → Prop}
    (h : ∀ s : DecidableSchema, motive (mk s)) (q : DecidableSchemaQuot spec) : motive q :=
  Quotient.ind h q

/-- Binary induction principle on `DecidableSchemaQuot spec`. -/
@[elab_as_elim]
theorem ind₂ {spec : Specification}
    {motive : DecidableSchemaQuot spec → DecidableSchemaQuot spec → Prop}
    (h : ∀ s1 s2 : DecidableSchema, motive (mk s1) (mk s2))
    (q1 q2 : DecidableSchemaQuot spec) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

/-- Semantic validation on well-formed JSON values lifted to `DecidableSchemaQuot spec`. -/
def validates {spec : Specification} (q : DecidableSchemaQuot spec)
    (v : { v : Value // v.WellFormed }) : Prop :=
  Quotient.lift (fun s : DecidableSchema => ValidatesClosed spec s.val v.val)
    (fun _ _ (h : SchemaEquivWF spec _ _) => propext (h v.val v.property)) q

/-- Evaluation of `validates` on a representative `mk s`. -/
@[simp]
theorem validates_mk {spec : Specification} (s : DecidableSchema)
    (v : { v : Value // v.WellFormed }) :
    (mk (spec := spec) s).validates v ↔ ValidatesClosed spec s.val v.val :=
  Iff.rfl

/-- Extensionality for `DecidableSchemaQuot spec`. -/
@[ext]
theorem ext {spec : Specification} {q1 q2 : DecidableSchemaQuot spec}
    (h : ∀ v : { v : Value // v.WellFormed }, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h s1 s2 => exact Quotient.sound fun v hwf => h ⟨v, hwf⟩

/-- Semantic subsumption on `DecidableSchemaQuot spec`. -/
def le {spec : Specification} (q1 q2 : DecidableSchemaQuot spec) : Prop :=
  ∀ v : { v : Value // v.WellFormed }, q1.validates v → q2.validates v

private theorem validates_not_iff {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (a : DecidableSchema) (v : Value) :
    ValidatesClosed spec (DecidableSchema.not a).val v ↔ ¬ValidatesClosed spec a.val v := by
  have h1 := isDecidableFragment_props a.val a.property
  have h2 := isDecidableFragment_props (DecidableSchema.not a).val (DecidableSchema.not a).property
  rw [← evalFastNoAnnot_iff_validatesClosed spec _ v h2.1 (noVocabSwitch_imp_noSub _ h2.2),
      ← evalFastNoAnnot_iff_validatesClosed spec _ v h1.1 (noVocabSwitch_imp_noSub _ h1.2)]
  change evalFastNoAnnot spec.vocabularies (mkNot a.val) v = true ↔ _
  rw [mkNot, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB spec.vocabularies { «not» := some a.val } v = true := by
    unfold evalValidationB; cases spec.vocabularies.validation <;> simp [optBool]
  rw [hval]
  cases v <;> simp [happ]

private theorem validates_and_iff {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (a b : DecidableSchema) (v : Value) :
    ValidatesClosed spec (DecidableSchema.and a b).val v ↔
      ValidatesClosed spec a.val v ∧ ValidatesClosed spec b.val v := by
  have ha := isDecidableFragment_props a.val a.property
  have hb := isDecidableFragment_props b.val b.property
  have hab := isDecidableFragment_props (DecidableSchema.and a b).val (DecidableSchema.and a b).property
  rw [← evalFastNoAnnot_iff_validatesClosed spec _ v hab.1 (noVocabSwitch_imp_noSub _ hab.2),
      ← evalFastNoAnnot_iff_validatesClosed spec _ v ha.1 (noVocabSwitch_imp_noSub _ ha.2),
      ← evalFastNoAnnot_iff_validatesClosed spec _ v hb.1 (noVocabSwitch_imp_noSub _ hb.2)]
  change evalFastNoAnnot spec.vocabularies (mkAllOf [a.val, b.val]) v = true ↔ _
  rw [mkAllOf, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB spec.vocabularies { allOf := some [a.val, b.val] } v = true := by
    unfold evalValidationB; cases spec.vocabularies.validation <;> simp [optBool]
  rw [hval]
  cases v <;> simp [happ]

private theorem validates_or_iff {spec : Specification}
    (happ : spec.vocabularies.applicator = true) (a b : DecidableSchema) (v : Value) :
    ValidatesClosed spec (DecidableSchema.or a b).val v ↔
      ValidatesClosed spec a.val v ∨ ValidatesClosed spec b.val v := by
  have ha := isDecidableFragment_props a.val a.property
  have hb := isDecidableFragment_props b.val b.property
  have hab := isDecidableFragment_props (DecidableSchema.or a b).val (DecidableSchema.or a b).property
  rw [← evalFastNoAnnot_iff_validatesClosed spec _ v hab.1 (noVocabSwitch_imp_noSub _ hab.2),
      ← evalFastNoAnnot_iff_validatesClosed spec _ v ha.1 (noVocabSwitch_imp_noSub _ ha.2),
      ← evalFastNoAnnot_iff_validatesClosed spec _ v hb.1 (noVocabSwitch_imp_noSub _ hb.2)]
  change evalFastNoAnnot spec.vocabularies (mkAnyOf [a.val, b.val]) v = true ↔ _
  rw [mkAnyOf, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB spec.vocabularies { anyOf := some [a.val, b.val] } v = true := by
    unfold evalValidationB; cases spec.vocabularies.validation <;> simp [optBool]
  rw [hval]
  cases v <;> simp [happ]

/-- Top element of `DecidableSchemaQuot spec`. -/
def top {spec : Specification} : DecidableSchemaQuot spec := mk DecidableSchema.top

/-- Bottom element of `DecidableSchemaQuot spec`. -/
def bot {spec : Specification} : DecidableSchemaQuot spec := mk DecidableSchema.bot

/-- Complement operation on `DecidableSchemaQuot spec`. -/
def compl {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q : DecidableSchemaQuot spec) : DecidableSchemaQuot spec :=
  Quotient.lift (fun a => mk (DecidableSchema.not a))
    (fun a1 a2 (h : SchemaEquivWF spec a1.val a2.val) => by
      apply Quotient.sound
      intro v hwf
      rw [validates_not_iff happ, validates_not_iff happ, h v hwf]) q

/-- Meet (intersection / `allOf`) on `DecidableSchemaQuot spec`. -/
def inf {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q1 q2 : DecidableSchemaQuot spec) : DecidableSchemaQuot spec :=
  Quotient.lift₂ (fun a b => mk (DecidableSchema.and a b))
    (fun a1 b1 a2 b2 (ha : SchemaEquivWF spec a1.val a2.val) (hb : SchemaEquivWF spec b1.val b2.val) => by
      apply Quotient.sound
      intro v hwf
      rw [validates_and_iff happ, validates_and_iff happ, ha v hwf, hb v hwf]) q1 q2

/-- Join (union / `anyOf`) on `DecidableSchemaQuot spec`. -/
def sup {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q1 q2 : DecidableSchemaQuot spec) : DecidableSchemaQuot spec :=
  Quotient.lift₂ (fun a b => mk (DecidableSchema.or a b))
    (fun a1 b1 a2 b2 (ha : SchemaEquivWF spec a1.val a2.val) (hb : SchemaEquivWF spec b1.val b2.val) => by
      apply Quotient.sound
      intro v hwf
      rw [validates_or_iff happ, validates_or_iff happ, ha v hwf, hb v hwf]) q1 q2

/-- Validation semantics of `top`. -/
@[simp]
theorem validates_top {spec : Specification} (v : { v : Value // v.WellFormed }) :
    (top (spec := spec)).validates v ↔ True :=
  ⟨fun _ => trivial, fun _ => validates_bool_true _ _ v.val⟩

/-- Validation semantics of `bot`. -/
@[simp]
theorem validates_bot {spec : Specification} (v : { v : Value // v.WellFormed }) :
    (bot (spec := spec)).validates v ↔ False :=
  ⟨fun h => not_validates_bool_false _ _ v.val h, False.elim⟩

/-- Validation semantics of `compl`. -/
@[simp]
theorem validates_compl {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q : DecidableSchemaQuot spec) (v : { v : Value // v.WellFormed }) :
    (compl happ q).validates v ↔ ¬q.validates v := by
  induction q using ind with
  | h a => exact validates_not_iff happ a v.val

/-- Validation semantics of `inf`. -/
@[simp]
theorem validates_inf {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q1 q2 : DecidableSchemaQuot spec) (v : { v : Value // v.WellFormed }) :
    (inf happ q1 q2).validates v ↔ q1.validates v ∧ q2.validates v := by
  induction q1, q2 using ind₂ with
  | h a b => exact validates_and_iff happ a b v.val

/-- Validation semantics of `sup`. -/
@[simp]
theorem validates_sup {spec : Specification} (happ : spec.vocabularies.applicator = true)
    (q1 q2 : DecidableSchemaQuot spec) (v : { v : Value // v.WellFormed }) :
    (sup happ q1 q2).validates v ↔ q1.validates v ∨ q2.validates v := by
  induction q1, q2 using ind₂ with
  | h a b => exact validates_or_iff happ a b v.val

/-- Computable subsumption test lifted cleanly to `DecidableSchemaQuot spec`. -/
def decLe (spec : Specification)
    [happ : Fact (spec.vocabularies.applicator = true)]
    [hval : Fact (spec.vocabularies.validation = true)]
    (q1 q2 : DecidableSchemaQuot spec) : Bool :=
  Quotient.lift₂ (fun a b => decideSubsumes a.val b.val)
    (fun a1 b1 a2 b2 (ha : SchemaEquivWF spec a1.val a2.val) (hb : SchemaEquivWF spec b1.val b2.val) => by
      apply Bool.eq_iff_iff.mpr
      rw [decideSubsumes_iff spec happ.out hval.out a1.val b1.val a1.property b1.property,
          decideSubsumes_iff spec happ.out hval.out a2.val b2.val a2.property b2.property]
      exact ⟨fun h v hwf hv => (hb v hwf).mp (h v hwf ((ha v hwf).mpr hv)),
             fun h v hwf hv => (hb v hwf).mpr (h v hwf ((ha v hwf).mp hv))⟩)
    q1 q2

/-- Exact specification of `decLe` against `DecidableSchemaQuot.le`. -/
theorem decLe_eq_true_iff (spec : Specification)
    [happ : Fact (spec.vocabularies.applicator = true)]
    [hval : Fact (spec.vocabularies.validation = true)]
    (q1 q2 : DecidableSchemaQuot spec) :
    decLe spec q1 q2 = true ↔ q1.le q2 := by
  induction q1, q2 using ind₂ with
  | h a b =>
    change decideSubsumes a.val b.val = true ↔ _
    rw [decideSubsumes_iff spec happ.out hval.out a.val b.val a.property b.property]
    exact ⟨fun h v hv => h v.val v.property hv, fun h v hwf hv => h ⟨v, hwf⟩ hv⟩

end DecidableSchemaQuot

-- Automatic `Fact` instances for Draft 2020-12 and v1 specifications.
instance : Fact (Specification.draft202012.vocabularies.applicator = true) := ⟨rfl⟩
instance : Fact (Specification.draft202012.vocabularies.validation = true) := ⟨rfl⟩
instance : Fact (Specification.v1.vocabularies.applicator = true) := ⟨rfl⟩
instance : Fact (Specification.v1.vocabularies.validation = true) := ⟨rfl⟩

instance instPartialOrderDecidableSchemaQuot (spec : Specification) :
    PartialOrder (DecidableSchemaQuot spec) where
  le := DecidableSchemaQuot.le
  le_refl _ _ h := h
  le_trans _ _ _ h12 h23 v hv := h23 v (h12 v hv)
  le_antisymm _ _ h12 h21 := DecidableSchemaQuot.ext fun v => ⟨h12 v, h21 v⟩

instance instBoundedOrderDecidableSchemaQuot (spec : Specification) :
    BoundedOrder (DecidableSchemaQuot spec) where
  top := DecidableSchemaQuot.top
  bot := DecidableSchemaQuot.bot
  le_top _ v _ := (DecidableSchemaQuot.validates_top v).mpr trivial
  bot_le _ v hv := False.elim ((DecidableSchemaQuot.validates_bot v).mp hv)

instance instNontrivialDecidableSchemaQuot (spec : Specification) :
    Nontrivial (DecidableSchemaQuot spec) :=
  ⟨⟨⊥, ⊤, fun h => by
    have hv := congrArg (fun q : DecidableSchemaQuot spec => q.validates ⟨.null, by simp [Value.WellFormed]⟩) h
    have ht : (⊤ : DecidableSchemaQuot spec).validates ⟨.null, by simp [Value.WellFormed]⟩ :=
      (DecidableSchemaQuot.validates_top _).mpr trivial
    rw [← hv] at ht
    exact (DecidableSchemaQuot.validates_bot _).mp ht⟩⟩

/-- Order-embedding of `DecidableSchemaQuot spec` into `Set { v : Value // v.WellFormed }`. -/
def decidableSchemaQuotExtensionEmb (spec : Specification) :
    DecidableSchemaQuot spec ↪o Set { v : Value // v.WellFormed } :=
  OrderEmbedding.ofMapLEIff (fun q => { v | q.validates v }) fun _ _ => Iff.rfl

/-- **Mathlib `BooleanAlgebra` on the 28-Keyword Decidable Fragment (`DecidableSchemaQuot spec`)**:
gives standard Mathlib `⊤`, `⊥`, `⊓`, `⊔`, `ᶜ`, `\`, `⇨`, `∆`, `Finset.inf`, `Finset.sup` on the
decidable sublattice of JSON Schema! -/
instance instBooleanAlgebraDecidableSchemaQuot (spec : Specification)
    [happ : Fact (spec.vocabularies.applicator = true)] :
    BooleanAlgebra (DecidableSchemaQuot spec) where
  inf := DecidableSchemaQuot.inf happ.out
  sup := DecidableSchemaQuot.sup happ.out
  compl := DecidableSchemaQuot.compl happ.out
  sdiff a b := DecidableSchemaQuot.inf happ.out a (DecidableSchemaQuot.compl happ.out b)
  himp a b := DecidableSchemaQuot.sup happ.out b (DecidableSchemaQuot.compl happ.out a)
  inf_le_left _ _ v hv := ((DecidableSchemaQuot.validates_inf happ.out _ _ v).mp hv).1
  inf_le_right _ _ v hv := ((DecidableSchemaQuot.validates_inf happ.out _ _ v).mp hv).2
  le_inf _ _ _ h1 h2 v hv := (DecidableSchemaQuot.validates_inf happ.out _ _ v).mpr ⟨h1 v hv, h2 v hv⟩
  le_sup_left _ _ v hv := (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr (Or.inl hv)
  le_sup_right _ _ v hv := (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr (Or.inr hv)
  sup_le _ _ _ h1 h2 v hv := by
    rcases (DecidableSchemaQuot.validates_sup happ.out _ _ v).mp hv with h | h
    · exact h1 v h
    · exact h2 v h
  le_sup_inf a b c v hv := by
    rcases (DecidableSchemaQuot.validates_inf happ.out _ _ v).mp hv with ⟨h1, h2⟩
    rcases (DecidableSchemaQuot.validates_sup happ.out _ _ v).mp h1 with ha | hb
    · exact (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr (Or.inl ha)
    · rcases (DecidableSchemaQuot.validates_sup happ.out _ _ v).mp h2 with ha | hc
      · exact (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr (Or.inl ha)
      · exact (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr
          (Or.inr ((DecidableSchemaQuot.validates_inf happ.out _ _ v).mpr ⟨hb, hc⟩))
  inf_compl_le_bot a v hv := by
    rcases (DecidableSchemaQuot.validates_inf happ.out _ _ v).mp hv with ⟨ha, hna⟩
    exact False.elim (((DecidableSchemaQuot.validates_compl happ.out _ v).mp hna) ha)
  top_le_sup_compl a v _ :=
    (DecidableSchemaQuot.validates_sup happ.out _ _ v).mpr <| by
      by_cases h : a.validates v
      · exact Or.inl h
      · exact Or.inr ((DecidableSchemaQuot.validates_compl happ.out _ v).mpr h)
  le_top _ v _ := (DecidableSchemaQuot.validates_top v).mpr trivial
  bot_le _ v hv := False.elim ((DecidableSchemaQuot.validates_bot v).mp hv)
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- **Computable Mathlib `DecidableLE` on `DecidableSchemaQuot spec`**:
decides `q1 ≤ q2` in the Mathlib `BooleanAlgebra` using our verified `decideSubsumes` decider! -/
instance instDecidableLEDecidableSchemaQuot (spec : Specification)
    [Fact (spec.vocabularies.applicator = true)]
    [Fact (spec.vocabularies.validation = true)] :
    DecidableLE (DecidableSchemaQuot spec) :=
  fun q1 q2 =>
    decidable_of_iff (DecidableSchemaQuot.decLe spec q1 q2 = true)
      (DecidableSchemaQuot.decLe_eq_true_iff spec q1 q2)

/-- **Computable Mathlib `DecidableEq` on `DecidableSchemaQuot spec`**:
decides literal equality `q1 = q2` in the Mathlib `BooleanAlgebra` using `decideSubsumes`! -/
instance instDecidableEqDecidableSchemaQuot (spec : Specification)
    [Fact (spec.vocabularies.applicator = true)]
    [Fact (spec.vocabularies.validation = true)] :
    DecidableEq (DecidableSchemaQuot spec) :=
  fun q1 q2 =>
    decidable_of_iff
      ((DecidableSchemaQuot.decLe spec q1 q2 && DecidableSchemaQuot.decLe spec q2 q1) = true)
      (by
        rw [Bool.and_eq_true, DecidableSchemaQuot.decLe_eq_true_iff,
            DecidableSchemaQuot.decLe_eq_true_iff]
        exact ⟨fun ⟨h12, h21⟩ => DecidableSchemaQuot.ext fun v => ⟨h12 v, h21 v⟩,
               fun h => h ▸ ⟨fun _ hv => hv, fun _ hv => hv⟩⟩)

/-- Injective `BoundedLatticeHom` embedding `DecidableSchemaQuot spec` into
`Set { v : Value // v.WellFormed }`. -/
def decidableSchemaQuotExtensionHom (spec : Specification)
    [happ : Fact (spec.vocabularies.applicator = true)] :
    BoundedLatticeHom (DecidableSchemaQuot spec) (Set { v : Value // v.WellFormed }) where
  toFun q := { v | q.validates v }
  map_sup' _ _ := Set.ext fun v => DecidableSchemaQuot.validates_sup happ.out _ _ v
  map_inf' _ _ := Set.ext fun v => DecidableSchemaQuot.validates_inf happ.out _ _ v
  map_top' := Set.ext fun v => DecidableSchemaQuot.validates_top v
  map_bot' := Set.ext fun v => DecidableSchemaQuot.validates_bot v

/-- `decidableSchemaQuotExtensionHom` is injective. -/
theorem decidableSchemaQuotExtensionHom_injective (spec : Specification)
    [Fact (spec.vocabularies.applicator = true)] :
    Function.Injective (decidableSchemaQuotExtensionHom spec) := by
  intro q1 q2 h
  apply DecidableSchemaQuot.ext
  intro v
  exact iff_of_eq (congrArg (fun S : Set _ => v ∈ S) h)

/-- Set-theoretic view of `decideSat`: `decideSat s` succeeds iff `validatesSet spec s ∩ {v | v.WellFormed}`
is `Set.Nonempty`. -/
theorem decideSat_isSat_iff_set_nonempty (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s : Schema) (hdec : isDecidableFragment s = true) :
    (match decideSat s with | .sat _ => true | .unsat => false) = true ↔
      (validatesSet spec s ∩ { v : Value | v.WellFormed }).Nonempty := by
  cases h : decideSat s with
  | sat w =>
    have ⟨hwf, hv⟩ := decideSat_sat spec happ hval s hdec h
    exact ⟨fun _ => ⟨w, hv, hwf⟩, fun _ => rfl⟩
  | unsat =>
    have hnu := decideSat_unsat spec happ hval s hdec h
    exact ⟨fun hf => Bool.noConfusion hf, fun ⟨v, hv, hwf⟩ => False.elim (hnu ⟨v, hwf, hv⟩)⟩

/-- Set-theoretic view of `decideSubsumes`: `decideSubsumes s1 s2 = true` iff the well-formed
extension of `s1` is a subset of `validatesSet spec s2`. -/
theorem decideSubsumes_iff_wfSet_subset (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideSubsumes s1 s2 = true ↔
      (validatesSet spec s1 ∩ { v : Value | v.WellFormed }) ⊆ validatesSet spec s2 := by
  rw [decideSubsumes_iff spec happ hval s1 s2 hdec1 hdec2]
  exact ⟨fun h v ⟨hv1, hwf⟩ => h v hwf hv1, fun h v hwf hv1 => h ⟨hv1, hwf⟩⟩

/-- Set-theoretic view of `decideEquiv`: `decideEquiv s1 s2 = true` iff `s1` and `s2` have equal
well-formed extension sets. -/
theorem decideEquiv_iff_wfSet_eq (spec : Specification)
    (happ : spec.vocabularies.applicator = true) (hval : spec.vocabularies.validation = true)
    (s1 s2 : Schema) (hdec1 : isDecidableFragment s1 = true) (hdec2 : isDecidableFragment s2 = true) :
    decideEquiv s1 s2 = true ↔
      (validatesSet spec s1 ∩ { v : Value | v.WellFormed }) =
      (validatesSet spec s2 ∩ { v : Value | v.WellFormed }) := by
  rw [decideEquiv_iff spec happ hval s1 s2 hdec1 hdec2]
  constructor
  · intro h; ext v; exact ⟨fun ⟨hv1, hwf⟩ => ⟨(h v hwf).mp hv1, hwf⟩,
                           fun ⟨hv2, hwf⟩ => ⟨(h v hwf).mpr hv2, hwf⟩⟩
  · intro h v hwf
    constructor
    · intro hv1; exact (Set.ext_iff.mp h v |>.mp ⟨hv1, hwf⟩).1
    · intro hv2; exact (Set.ext_iff.mp h v |>.mpr ⟨hv2, hwf⟩).1

end DecidableSublattice

/-! ### 8. Official Meta-Schema Adequacy, Self-Validation & Dialect Separation in `Set Value` -/

section MetaschemaSets

/-- Set-theoretic restatement of Draft 2020-12 typed-AST adequacy: every well-typed
`Draft202012.Schema` satisfying `Draft202012MetaCompliant` belongs to `validatesSetIn` of the
official Draft 2020-12 meta-schema. -/
theorem draft202012_typed_ast_mem_validatesSetIn (s : Draft202012.Schema)
    (hcomp : Draft202012MetaCompliant s) :
    s.toValue ∈ validatesSetIn Registry.standardMetaschemas draft202012MetaCtx
      Referencing.Metaschemas.draft202012SchemaTyped.toCore :=
  draft202012_typed_ast_adequate s hcomp

/-- The official Draft 2020-12 meta-schema belongs to its own `validatesSetIn`. -/
theorem draft202012_metaschema_self_mem_validatesSetIn :
    Referencing.Metaschemas.draft202012SchemaTyped.toValue ∈
      validatesSetIn Registry.standardMetaschemas draft202012MetaCtx
        Referencing.Metaschemas.draft202012SchemaTyped.toCore :=
  draft202012_metaschema_self_validates

/-- Set-theoretic restatement of JSON Schema v1 typed-AST adequacy: every well-typed `V1.Schema`
satisfying `V1MetaCompliant` belongs to `validatesSetIn` of the official JSON Schema v1 meta-schema. -/
theorem v1_typed_ast_mem_validatesSetIn (s : V1.Schema)
    (hcomp : V1MetaCompliant s) :
    s.toValue ∈ validatesSetIn Registry.standardMetaschemas v1MetaCtx
      Referencing.Metaschemas.v1SchemaTyped.toCore :=
  v1_typed_ast_adequate s hcomp

/-- The official JSON Schema v1 meta-schema belongs to its own `validatesSetIn`. -/
theorem v1_metaschema_self_mem_validatesSetIn :
    Referencing.Metaschemas.v1SchemaTyped.toValue ∈
      validatesSetIn Registry.standardMetaschemas v1MetaCtx
        Referencing.Metaschemas.v1SchemaTyped.toCore :=
  v1_metaschema_self_validates

/-- Set-inequality separation of Draft 2020-12 vs v1 (`$ref` targeting `$dynamicAnchor`). -/
theorem validatesSetIn_draft202012_ne_v1_ref_dynamicAnchor :
    ∃ (baseUri : String) (s : Schema) (mkReg : Specification → Registry),
      validatesSetIn (mkReg Specification.draft202012) (singletonCtx baseUri Specification.draft202012) s ≠
      validatesSetIn (mkReg Specification.v1) (singletonCtx baseUri Specification.v1) s := by
  rcases draft202012_vs_v1_ref_dynamicAnchor_separation with ⟨baseUri, s, mkReg, v, h2020, hv1⟩
  exact ⟨baseUri, s, mkReg, fun heq => hv1 ((Set.ext_iff.mp heq v).mp h2020)⟩

/-- Set-inequality separation of Draft 2020-12 vs v1 (unbookended `$dynamicRef`). -/
theorem validatesSetIn_draft202012_ne_v1_dynamicRef_bookend :
    ∃ (outerUri : String) (outerSch : Schema) (mkReg : Specification → Registry),
      validatesSetIn (mkReg Specification.draft202012) (singletonCtx outerUri Specification.draft202012) outerSch ≠
      validatesSetIn (mkReg Specification.v1) (singletonCtx outerUri Specification.v1) outerSch := by
  rcases draft202012_vs_v1_dynamicRef_bookend_separation with
    ⟨outerUri, outerSch, mkReg, vInt, _, h2020Int, _, _, hnotV1Int⟩
  exact ⟨outerUri, outerSch, mkReg, fun heq => hnotV1Int ((Set.ext_iff.mp heq vInt).mp h2020Int)⟩

/-- Set-inequality separation of Draft 2020-12 vs v1 (custom meta-schema `$vocabulary`). -/
theorem validatesSetIn_draft202012_ne_v1_vocabulary :
    ∃ (metaUri : String) (s : Schema) (mkReg : Specification → Registry),
      let spec2020 := (mkReg Specification.draft202012).resolveSpecification Specification.draft202012 (some metaUri)
      let specV1 := (mkReg Specification.v1).resolveSpecification Specification.v1 (some metaUri)
      validatesSetIn (mkReg Specification.draft202012) (singletonCtx "" spec2020) s ≠
      validatesSetIn (mkReg Specification.v1) (singletonCtx "" specV1) s := by
  rcases draft202012_vs_v1_vocabulary_separation with ⟨metaUri, s, mkReg, v, _, _, h2020, hv1⟩
  exact ⟨metaUri, s, mkReg, fun heq => hv1 ((Set.ext_iff.mp heq v).mp h2020)⟩

end MetaschemaSets

end JsonschemaInterop.Mathlib
