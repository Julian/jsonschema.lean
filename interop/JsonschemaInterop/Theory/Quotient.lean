module

public import JsonschemaInterop.Theory.Theorems

@[expose] public section

/-!
# Semantic Equivalence Quotients & Boolean Algebra of JSON Schemas

This module packages semantic schema equivalence ("two schemas are equivalent iff they
accept the exact same set of JSON instances") as genuine Lean 4 `Setoid` / `Quotient` types:

1. **`SchemaQuotIn reg ctx`**: Quotient of *all* core `Schema`s under a fixed `Registry` and
   `EvalCtx` (`SchemaEquivIn reg ctx`). Handles `$ref`, `$dynamicRef`, `unevaluated*`, and
   recursive schemas. Forms a bounded partial order (`≤`, `top`, `bot`) with extensional
   equality (`q1 = q2 ↔ ∀ v, q1.validates v ↔ q2.validates v`) and injective extension
   embedding into `Value → Prop`.
2. **`SchemaQuot spec`**: Closed-schema specialization matching `SchemaEquiv spec`, with
   literal `=` equalities for `simplify`, double negation, singleton combinators, De Morgan,
   and a formal proof (`not_congruence_unevaluatedProperties`) that `SchemaQuot.mk s1 = SchemaQuot.mk s2`
   does **not** imply congruence inside annotation-observing `unevaluatedProperties`.
3. **`TotalSchemaQuot reg ctx`**: Sub-quotient of terminating `SameSemCtx`-preserving schemas
   (including pure schemas, `unevaluated*` schemas, guarded recursive `$ref` schemas, and
   root-`$id` schemas!). On this quotient, `mkNot`, `mkAllOf`, `mkAnyOf`, `mkOneOf`, and
   `mkIfThenElse` ALL lift to well-defined quotient operations forming a full **Boolean algebra**
   (bounded distributive complemented lattice) where every algebraic law is a literal `=` identity!
4. **`AnnotSchemaQuot spec`**: Annotation-aware congruence quotient modulo `SchemaAnnotEquiv spec`,
   on which *every* dialect-preserving 17-keyword multi-layer `SchemaCtx` (including
   `unevaluatedProperties` and `unevaluatedItems`!) lifts to a literal congruence `plug`.
5. **`Draft202012.SchemaQuot` & `V1.SchemaQuot`**: Typed dialect quotients over
   `Draft202012.Schema` and `V1.Schema`, each with extensional equality, bounded partial order,
   injective embedding into `SchemaQuot`, and literal `=` equality for dialect-native `simplify`.

Pure Lean 4 — zero FFI, zero Mathlib, zero `sorry`s, standard axioms only.
-/

namespace Jsonschema.Theorems

open Jsonschema Jsonschema.Referencing Jsonschema.Spec Jsonschema.Eval Jsonschema.Optimize

/-! ### 1. Context-Parameterized Quotient (`SchemaEquivIn` & `SchemaQuotIn reg ctx`) -/

/-- Two schemas are semantically equivalent in `(reg, ctx)` iff they validate the exact
same set of JSON instances (covering `$ref`, `$dynamicRef`, `unevaluated*`, and recursion). -/
def SchemaEquivIn (reg : Registry) (ctx : EvalCtx) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, Validates reg ctx s1 v ↔ Validates reg ctx s2 v

/-- Schema `s1` is semantically subsumed by `s2` in `(reg, ctx)` iff every instance valid
under `s1` is also valid under `s2`. -/
def SchemaSubsumesIn (reg : Registry) (ctx : EvalCtx) (s1 s2 : Schema) : Prop :=
  ∀ v : Value, Validates reg ctx s1 v → Validates reg ctx s2 v

namespace SchemaEquivIn

theorem refl (reg : Registry) (ctx : EvalCtx) (s : Schema) : SchemaEquivIn reg ctx s s :=
  fun _ => Iff.rfl

theorem symm {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema}
    (h : SchemaEquivIn reg ctx s1 s2) : SchemaEquivIn reg ctx s2 s1 :=
  fun v => (h v).symm

theorem trans {reg : Registry} {ctx : EvalCtx} {s1 s2 s3 : Schema}
    (h12 : SchemaEquivIn reg ctx s1 s2) (h23 : SchemaEquivIn reg ctx s2 s3) :
    SchemaEquivIn reg ctx s1 s3 :=
  fun v => (h12 v).trans (h23 v)

theorem equivalence (reg : Registry) (ctx : EvalCtx) : Equivalence (SchemaEquivIn reg ctx) :=
  ⟨refl reg ctx, symm, trans⟩

/-- `Setoid` packaging `SchemaEquivIn reg ctx`. -/
def setoid (reg : Registry) (ctx : EvalCtx) : Setoid Schema :=
  ⟨SchemaEquivIn reg ctx, equivalence reg ctx⟩

end SchemaEquivIn

/-- The quotient of all `Schema`s modulo semantic equivalence in `(reg, ctx)`:
two equivalence classes are equal iff all JSON instances receive the same validation
result under their representatives. -/
def SchemaQuotIn (reg : Registry) (ctx : EvalCtx) : Type :=
  Quotient (SchemaEquivIn.setoid reg ctx)

namespace SchemaQuotIn

/-- Canonical projection from a concrete `Schema` into its semantic equivalence class. -/
def mk {reg : Registry} {ctx : EvalCtx} (s : Schema) : SchemaQuotIn reg ctx :=
  Quotient.mk (SchemaEquivIn.setoid reg ctx) s

@[elab_as_elim]
theorem ind {reg : Registry} {ctx : EvalCtx} {motive : SchemaQuotIn reg ctx → Prop}
    (h : ∀ s : Schema, motive (mk s)) (q : SchemaQuotIn reg ctx) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {reg : Registry} {ctx : EvalCtx}
    {motive : SchemaQuotIn reg ctx → SchemaQuotIn reg ctx → Prop}
    (h : ∀ s1 s2 : Schema, motive (mk s1) (mk s2))
    (q1 q2 : SchemaQuotIn reg ctx) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

/-- Semantic validation lifted to equivalence classes (`SchemaQuotIn reg ctx`). -/
def validates {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx) (v : Value) : Prop :=
  Quotient.lift (fun s => Validates reg ctx s v)
    (fun _ _ (h : SchemaEquivIn reg ctx _ _) => propext (h v)) q

@[simp]
theorem validates_mk {reg : Registry} {ctx : EvalCtx} (s : Schema) (v : Value) :
    (mk (reg := reg) (ctx := ctx) s).validates v ↔ Validates reg ctx s v :=
  Iff.rfl

theorem mk_eq_mk {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema}
    (h : SchemaEquivIn reg ctx s1 s2) :
    mk (reg := reg) (ctx := ctx) s1 = mk s2 :=
  Quotient.sound h

theorem mk_eq_mk_iff {reg : Registry} {ctx : EvalCtx} {s1 s2 : Schema} :
    mk (reg := reg) (ctx := ctx) s1 = mk s2 ↔ SchemaEquivIn reg ctx s1 s2 :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

/-- **Extensionality for `SchemaQuotIn`**: two equivalence classes are equal iff they validate
the exact same JSON instances. -/
@[ext]
theorem ext {reg : Registry} {ctx : EvalCtx} {q1 q2 : SchemaQuotIn reg ctx}
    (h : ∀ v : Value, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h s1 s2 => exact mk_eq_mk h

theorem eq_iff_validates {reg : Registry} {ctx : EvalCtx} {q1 q2 : SchemaQuotIn reg ctx} :
    q1 = q2 ↔ ∀ v : Value, q1.validates v ↔ q2.validates v :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

/-- The semantic extension (accepted language `Value → Prop`) of an equivalence class. -/
def extension {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx) : Value → Prop :=
  q.validates

/-- The extension map `SchemaQuotIn reg ctx → (Value → Prop)` is injective. -/
theorem extension_injective (reg : Registry) (ctx : EvalCtx) :
    Function.Injective (extension (reg := reg) (ctx := ctx)) := by
  intro q1 q2 h
  exact ext fun v => by rw [show q1.validates v = extension q1 v from rfl, h]; rfl

/-- Semantic subsumption (`≤`) lifted to `SchemaQuotIn reg ctx`. -/
def le {reg : Registry} {ctx : EvalCtx} (q1 q2 : SchemaQuotIn reg ctx) : Prop :=
  Quotient.lift₂ (SchemaSubsumesIn reg ctx)
    (fun _ _ _ _ h1 h2 => propext ⟨fun hsub v hv => (h2 v).mp (hsub v ((h1 v).mpr hv)),
                                    fun hsub v hv => (h2 v).mpr (hsub v ((h1 v).mp hv))⟩)
    q1 q2

instance (reg : Registry) (ctx : EvalCtx) : LE (SchemaQuotIn reg ctx) := ⟨le⟩

theorem le_mk_mk_iff {reg : Registry} {ctx : EvalCtx} (s1 s2 : Schema) :
    mk (reg := reg) (ctx := ctx) s1 ≤ mk s2 ↔ SchemaSubsumesIn reg ctx s1 s2 :=
  Iff.rfl

theorem le_iff_validates {reg : Registry} {ctx : EvalCtx} (q1 q2 : SchemaQuotIn reg ctx) :
    q1 ≤ q2 ↔ ∀ v : Value, q1.validates v → q2.validates v := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact Iff.rfl

theorem le_refl {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx) : q ≤ q :=
  (le_iff_validates q q).mpr fun _ hv => hv

theorem le_trans {reg : Registry} {ctx : EvalCtx} {q1 q2 q3 : SchemaQuotIn reg ctx}
    (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) : q1 ≤ q3 :=
  (le_iff_validates q1 q3).mpr fun v hv =>
    (le_iff_validates q2 q3).mp h23 v ((le_iff_validates q1 q2).mp h12 v hv)

/-- **Partial-Order Antisymmetry**: mutually subsuming classes are literally equal! -/
theorem le_antisymm {reg : Registry} {ctx : EvalCtx} {q1 q2 : SchemaQuotIn reg ctx}
    (h12 : q1 ≤ q2) (h21 : q2 ≤ q1) : q1 = q2 :=
  ext fun v => ⟨(le_iff_validates q1 q2).mp h12 v, (le_iff_validates q2 q1).mp h21 v⟩

/-- Top element `⊤ = ⟦true⟧` (validates every JSON instance). -/
def top {reg : Registry} {ctx : EvalCtx} : SchemaQuotIn reg ctx := mk (.bool true)

/-- Bottom element `⊥ = ⟦false⟧` (validates no JSON instance). -/
def bot {reg : Registry} {ctx : EvalCtx} : SchemaQuotIn reg ctx := mk (.bool false)

@[simp]
theorem validates_top {reg : Registry} {ctx : EvalCtx} (v : Value) :
    (top (reg := reg) (ctx := ctx)).validates v :=
  validates_bool_true reg ctx v

@[simp]
theorem not_validates_bot {reg : Registry} {ctx : EvalCtx} (v : Value) :
    ¬(bot (reg := reg) (ctx := ctx)).validates v :=
  not_validates_bool_false reg ctx v

theorem le_top {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx) : q ≤ top :=
  (le_iff_validates q top).mpr fun v _ => validates_top v

theorem bot_le {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx) : bot ≤ q :=
  (le_iff_validates bot q).mpr fun v hf => absurd hf (not_validates_bot v)

/-- The quotient is non-trivial: `⊥ ≠ ⊤`. -/
theorem bot_ne_top (reg : Registry) (ctx : EvalCtx) :
    (bot (reg := reg) (ctx := ctx)) ≠ top := by
  intro h
  have hv := (eq_iff_validates.mp h .null).mpr (validates_top .null)
  exact not_validates_bot .null hv

/-- **Full-Spec Nested JSON Equivalence Invariance** lifted to `SchemaQuotIn reg ctx`:
works for EVERY equivalence class (zero restrictions on `q`!). -/
theorem validates_of_value_eqv {reg : Registry} {ctx : EvalCtx} (q : SchemaQuotIn reg ctx)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    q.validates v1 ↔ q.validates v2 := by
  induction q using ind with
  | h s => exact Spec.validates_of_value_eqv reg ctx s hwf1 hwf2 heqv

/-- **Double Negation Elimination as Literal Equality** in `SchemaQuotIn reg ctx`
(unconditional — works even on recursive `$ref` and `unevaluated*` schemas!). -/
theorem mk_not_not_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (reg := reg) (ctx := ctx) (mkNot (mkNot s)) = mk s :=
  mk_eq_mk fun v => validates_not_not_iff reg ctx ha hn v

theorem mk_allOf_singleton_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (reg := reg) (ctx := ctx) (mkAllOf [s]) = mk s :=
  mk_eq_mk fun v => validates_allOf_singleton_iff reg ctx ha hn v

theorem mk_anyOf_singleton_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (reg := reg) (ctx := ctx) (mkAnyOf [s]) = mk s :=
  mk_eq_mk fun v => validates_anyOf_singleton_iff reg ctx ha hn v

theorem mk_oneOf_singleton_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (reg := reg) (ctx := ctx) (mkOneOf [s]) = mk s :=
  mk_eq_mk fun v => validates_oneOf_singleton_iff reg ctx ha hn v

theorem mk_then_else_without_if_eq {reg : Registry} {ctx : EvalCtx} (t e : Option Schema) :
    mk (reg := reg) (ctx := ctx) (.obj { «then» := t, «else» := e }) = top :=
  ext fun v => ⟨fun _ => validates_top v, fun _ => validates_then_else_without_if reg ctx t e v⟩

/-- **Verified Simplifier as Literal Equality** in `SchemaQuotIn reg ctx`: `⟦simplify s⟧ = ⟦s⟧`. -/
theorem mk_simplify_eq {reg : Registry} {ctx : EvalCtx} (s : Schema)
    (hv : ctx.spec.vocabularies.validation = true)
    (ha : ctx.spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    mk (reg := reg) (ctx := ctx) (simplify s) = mk s :=
  mk_eq_mk fun v => simplify_validates_iff reg ctx s v hv ha hno hns

/-- **Verified `$defs`/`$ref` Inlining as Literal Equality** in `SchemaQuotIn reg ctx`:
`⟦inlined⟧ = ⟦root⟧`! -/
theorem mk_inlineLocalDefs_eq {reg : Registry} {ctx : EvalCtx}
    {root inlined : Schema} {baseUri : String} {res : Resource} {maxRefDepth : Nat}
    (hget : reg.resources.get? baseUri = some res)
    (hbase : res.baseUri = baseUri)
    (hschema : res.schema = root)
    (hspec : res.spec = ctx.spec)
    (hcb : ctx.dynamicScope.currentBaseUri = baseUri)
    (hcore : ctx.spec.vocabularies.core = true)
    (happ : ctx.spec.vocabularies.applicator = true)
    (hinl : inlineLocalDefs root maxRefDepth = some inlined) :
    mk (reg := reg) (ctx := ctx) inlined = mk root := by
  have ⟨hno, hns⟩ := inlineLocalDefs_invariants hinl
  refine mk_eq_mk fun v => ?_
  rw [← evalFastNoAnnot_iff_validates reg ctx inlined v hno hns]
  exact inlineLocalDefs_iff_validates hget hbase hschema hspec hcb hcore happ hinl v

-- Unconditional literal `=` algebraic identities in `SchemaQuotIn reg ctx` (zero termination/noRootId needed!)

theorem mk_allOf_perm_eq {reg : Registry} {ctx : EvalCtx}
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (reg := reg) (ctx := ctx) (mkAllOf ss1) = mk (mkAllOf ss2) :=
  mk_eq_mk fun v => validates_allOf_perm_iff reg ctx hperm v

theorem mk_anyOf_perm_eq {reg : Registry} {ctx : EvalCtx}
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (reg := reg) (ctx := ctx) (mkAnyOf ss1) = mk (mkAnyOf ss2) :=
  mk_eq_mk fun v => validates_anyOf_perm_iff reg ctx hperm v

theorem mk_oneOf_perm_eq {reg : Registry} {ctx : EvalCtx}
    {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (reg := reg) (ctx := ctx) (mkOneOf ss1) = mk (mkOneOf ss2) :=
  mk_eq_mk fun v => validates_oneOf_perm_iff reg ctx hperm v

theorem mk_deMorgan_allOf_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) :
    mk (reg := reg) (ctx := ctx) (mkNot (mkAllOf ss)) = mk (mkAnyOf (ss.map mkNot)) :=
  mk_eq_mk fun v => validates_deMorgan_allOf_uncond reg ctx ha ss v

theorem mk_deMorgan_anyOf_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (ss : List Schema) :
    mk (reg := reg) (ctx := ctx) (mkNot (mkAnyOf ss)) = mk (mkAllOf (ss.map mkNot)) :=
  mk_eq_mk fun v => validates_deMorgan_anyOf_uncond reg ctx ha ss v

theorem mk_allOf_append_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (ss1 ss2 : List Schema) :
    mk (reg := reg) (ctx := ctx) (mkAllOf [mkAllOf ss1, mkAllOf ss2]) = mk (mkAllOf (ss1 ++ ss2)) :=
  mk_eq_mk fun v => validates_allOf_append_iff reg ctx ha ss1 ss2 v

theorem mk_anyOf_append_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (ss1 ss2 : List Schema) :
    mk (reg := reg) (ctx := ctx) (mkAnyOf [mkAnyOf ss1, mkAnyOf ss2]) = mk (mkAnyOf (ss1 ++ ss2)) :=
  mk_eq_mk fun v => validates_anyOf_append_iff reg ctx ha ss1 ss2 v

theorem mk_allOf_anyOf_distrib_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (s1 s2 s3 : Schema) :
    mk (reg := reg) (ctx := ctx) (mkAllOf [s1, mkAnyOf [s2, s3]]) =
    mk (mkAnyOf [mkAllOf [s1, s2], mkAllOf [s1, s3]]) :=
  mk_eq_mk fun v => validates_allOf_anyOf_distrib_iff reg ctx ha s1 s2 s3 v

theorem mk_anyOf_allOf_distrib_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (s1 s2 s3 : Schema) :
    mk (reg := reg) (ctx := ctx) (mkAnyOf [s1, mkAllOf [s2, s3]]) =
    mk (mkAllOf [mkAnyOf [s1, s2], mkAnyOf [s1, s3]]) :=
  mk_eq_mk fun v => validates_anyOf_allOf_distrib_iff reg ctx ha s1 s2 s3 v

theorem mk_allOf_false_eq_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) :
    mk (reg := reg) (ctx := ctx) (mkAllOf [.bool false, s]) = bot :=
  mk_eq_mk fun v => validates_allOf_false_iff reg ctx ha s v

theorem mk_oneOf_dup_eq_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) :
    mk (reg := reg) (ctx := ctx) (mkOneOf [s, s]) = bot :=
  mk_eq_mk fun v => validates_oneOf_dup_unsat reg ctx ha s v

theorem mk_oneOf_true_eq_not {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (s : Schema) :
    mk (reg := reg) (ctx := ctx) (mkOneOf [.bool true, s]) = mk (mkNot s) :=
  mk_eq_mk fun v => validates_oneOf_true_iff_not reg ctx ha s v

end SchemaQuotIn

/-! ### 2. Closed-Schema Quotient (`SchemaEquiv.setoid` & `SchemaQuot spec`) -/

namespace SchemaEquiv

theorem equivalence (spec : Specification) : Equivalence (SchemaEquiv spec) :=
  ⟨refl spec, symm, trans⟩

/-- `Setoid` packaging closed-schema semantic equivalence `SchemaEquiv spec`. -/
def setoid (spec : Specification) : Setoid Schema :=
  ⟨SchemaEquiv spec, equivalence spec⟩

end SchemaEquiv

/-- The canonical closed-schema root evaluation context for `spec`. -/
def closedCtx (spec : Specification) : EvalCtx :=
  { instanceLocation := JsonPointer.empty
    baseUri := ""
    schemaPointer := JsonPointer.empty
    spec := spec
    dynamicScope := DynamicScope.singleton "" spec }

/-- Quotient of closed `Schema`s modulo `SchemaEquiv spec`:
two schemas are in the same equivalence class iff they validate the exact same JSON values
under `ValidatesClosed spec`. -/
def SchemaQuot (spec : Specification) : Type :=
  Quotient (SchemaEquiv.setoid spec)

namespace SchemaQuot

/-- Canonical projection `s ↦ ⟦s⟧` into `SchemaQuot spec`. -/
def mk {spec : Specification} (s : Schema) : SchemaQuot spec :=
  Quotient.mk (SchemaEquiv.setoid spec) s

@[elab_as_elim]
theorem ind {spec : Specification} {motive : SchemaQuot spec → Prop}
    (h : ∀ s : Schema, motive (mk s)) (q : SchemaQuot spec) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {spec : Specification} {motive : SchemaQuot spec → SchemaQuot spec → Prop}
    (h : ∀ s1 s2 : Schema, motive (mk s1) (mk s2))
    (q1 q2 : SchemaQuot spec) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

/-- Semantic validation lifted to `SchemaQuot spec`. -/
def validates {spec : Specification} (q : SchemaQuot spec) (v : Value) : Prop :=
  Quotient.lift (fun s => ValidatesClosed spec s v)
    (fun _ _ (h : SchemaEquiv spec _ _) => propext (h v)) q

@[simp]
theorem validates_mk {spec : Specification} (s : Schema) (v : Value) :
    (mk (spec := spec) s).validates v ↔ ValidatesClosed spec s v :=
  Iff.rfl

theorem mk_eq_mk {spec : Specification} {s1 s2 : Schema} (h : SchemaEquiv spec s1 s2) :
    mk (spec := spec) s1 = mk s2 :=
  Quotient.sound h

theorem mk_eq_mk_iff {spec : Specification} {s1 s2 : Schema} :
    mk (spec := spec) s1 = mk s2 ↔ SchemaEquiv spec s1 s2 :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

/-- **Extensionality for `SchemaQuot spec`**. -/
@[ext]
theorem ext {spec : Specification} {q1 q2 : SchemaQuot spec}
    (h : ∀ v : Value, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact mk_eq_mk h

theorem eq_iff_validates {spec : Specification} {q1 q2 : SchemaQuot spec} :
    q1 = q2 ↔ ∀ v : Value, q1.validates v ↔ q2.validates v :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

/-- The semantic extension (`Value → Prop`) of a closed schema equivalence class. -/
def extension {spec : Specification} (q : SchemaQuot spec) : Value → Prop :=
  q.validates

theorem extension_injective (spec : Specification) :
    Function.Injective (extension (spec := spec)) := by
  intro q1 q2 h
  exact ext fun v => by rw [show q1.validates v = extension q1 v from rfl, h]; rfl

/-- Canonical isomorphism between `SchemaQuot spec` and `SchemaQuotIn Registry.empty (closedCtx spec)`. -/
def toQuotIn {spec : Specification} : SchemaQuot spec → SchemaQuotIn Registry.empty (closedCtx spec) :=
  Quotient.lift (fun s => SchemaQuotIn.mk s) (fun _ _ h => SchemaQuotIn.mk_eq_mk h)

/-- Inverse isomorphism from `SchemaQuotIn Registry.empty (closedCtx spec)` to `SchemaQuot spec`. -/
def ofQuotIn {spec : Specification} : SchemaQuotIn Registry.empty (closedCtx spec) → SchemaQuot spec :=
  Quotient.lift (fun s => mk s) (fun _ _ h => mk_eq_mk h)

@[simp]
theorem ofQuotIn_toQuotIn {spec : Specification} (q : SchemaQuot spec) :
    ofQuotIn (toQuotIn q) = q := by
  induction q using ind with
  | h _ => rfl

@[simp]
theorem toQuotIn_ofQuotIn {spec : Specification} (q : SchemaQuotIn Registry.empty (closedCtx spec)) :
    toQuotIn (ofQuotIn q) = q := by
  induction q using SchemaQuotIn.ind with
  | h _ => rfl

/-- Semantic subsumption (`≤`) lifted to `SchemaQuot spec`. -/
def le {spec : Specification} (q1 q2 : SchemaQuot spec) : Prop :=
  Quotient.lift₂ (SchemaSubsumes spec)
    (fun _ _ _ _ h1 h2 => propext ⟨fun hsub v hv => (h2 v).mp (hsub v ((h1 v).mpr hv)),
                                    fun hsub v hv => (h2 v).mpr (hsub v ((h1 v).mp hv))⟩)
    q1 q2

instance (spec : Specification) : LE (SchemaQuot spec) := ⟨le⟩

theorem le_mk_mk_iff {spec : Specification} (s1 s2 : Schema) :
    mk (spec := spec) s1 ≤ mk s2 ↔ SchemaSubsumes spec s1 s2 :=
  Iff.rfl

theorem le_iff_validates {spec : Specification} (q1 q2 : SchemaQuot spec) :
    q1 ≤ q2 ↔ ∀ v : Value, q1.validates v → q2.validates v := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact Iff.rfl

theorem le_refl {spec : Specification} (q : SchemaQuot spec) : q ≤ q :=
  (le_iff_validates q q).mpr fun _ hv => hv

theorem le_trans {spec : Specification} {q1 q2 q3 : SchemaQuot spec}
    (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) : q1 ≤ q3 :=
  (le_iff_validates q1 q3).mpr fun v hv =>
    (le_iff_validates q2 q3).mp h23 v ((le_iff_validates q1 q2).mp h12 v hv)

theorem le_antisymm {spec : Specification} {q1 q2 : SchemaQuot spec}
    (h12 : q1 ≤ q2) (h21 : q2 ≤ q1) : q1 = q2 :=
  ext fun v => ⟨(le_iff_validates q1 q2).mp h12 v, (le_iff_validates q2 q1).mp h21 v⟩

/-- Top element (`true`) of `SchemaQuot spec`. -/
def top {spec : Specification} : SchemaQuot spec := mk (.bool true)
/-- Bottom element (`false`) of `SchemaQuot spec`. -/
def bot {spec : Specification} : SchemaQuot spec := mk (.bool false)

@[simp]
theorem validates_top {spec : Specification} (v : Value) : (top (spec := spec)).validates v :=
  validates_bool_true _ _ v

@[simp]
theorem not_validates_bot {spec : Specification} (v : Value) : ¬(bot (spec := spec)).validates v :=
  not_validates_bool_false _ _ v

theorem le_top {spec : Specification} (q : SchemaQuot spec) : q ≤ top :=
  (le_iff_validates q top).mpr fun v _ => validates_top v

theorem bot_le {spec : Specification} (q : SchemaQuot spec) : bot ≤ q :=
  (le_iff_validates bot q).mpr fun v hf => absurd hf (not_validates_bot v)

theorem bot_ne_top (spec : Specification) : (bot (spec := spec)) ≠ top := by
  intro h
  have hv := (eq_iff_validates.mp h .null).mpr (validates_top .null)
  exact not_validates_bot .null hv

-- Literal equality bridges in `SchemaQuot spec`

theorem mk_emptyObj_eq_top (spec : Specification) :
    mk (spec := spec) (.obj {}) = top :=
  mk_eq_mk (emptyObj_equiv_true spec)

theorem mk_not_not_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (spec := spec) (mkNot (mkNot s)) = mk s :=
  mk_eq_mk (not_not_equiv ha hn)

theorem mk_allOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (spec := spec) (mkAllOf [s]) = mk s :=
  mk_eq_mk (allOf_singleton_equiv ha hn)

theorem mk_anyOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (spec := spec) (mkAnyOf [s]) = mk s :=
  mk_eq_mk (anyOf_singleton_equiv ha hn)

theorem mk_oneOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    {s : Schema} (hn : s.noRootId = true) :
    mk (spec := spec) (mkOneOf [s]) = mk s :=
  mk_eq_mk (oneOf_singleton_equiv ha hn)

theorem mk_simplify_eq {spec : Specification} (s : Schema)
    (hv : spec.vocabularies.validation = true)
    (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    mk (spec := spec) (simplify s) = mk s :=
  mk_eq_mk (simplify_equiv spec s hv ha hno hns)

theorem mk_tightenBounds_eq {spec : Specification} (s : Schema)
    (hv : spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    mk (spec := spec) (tightenBounds s) = mk s :=
  mk_eq_mk (tightenBounds_equiv spec s hv hno hns)

theorem mk_pruneDeadKeywords_eq {spec : Specification} (s : Schema)
    (hv : spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    mk (spec := spec) (pruneDeadKeywords s) = mk s :=
  mk_eq_mk (pruneDeadKeywords_equiv spec s hv hno hns)

theorem mk_simplifyBool_eq {spec : Specification} (s : Schema)
    (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false)
    (hns : noSubVocabSwitch s = true) :
    mk (spec := spec) (simplifyBool s) = mk s :=
  mk_eq_mk (simplifyBool_equiv spec s ha hno hns)

theorem mk_type_all_six_eq_top (spec : Specification) :
    mk (spec := spec) (mkTypes [.null, .boolean, .object, .array, .number, .string]) = top :=
  mk_eq_mk (type_all_six_equiv_true spec)

theorem mk_oneOf_dup_eq_bot {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkOneOf [s, s]) = bot :=
  mk_eq_mk (oneOf_dup_unsat ha s)

theorem validates_of_value_eqv {spec : Specification} (q : SchemaQuot spec)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    q.validates v1 ↔ q.validates v2 := by
  induction q using ind with
  | h s => exact Spec.validatesClosed_of_value_eqv spec s hwf1 hwf2 heqv

theorem validates_of_decimal_eqv {spec : Specification} (q : SchemaQuot spec)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    q.validates (.num d1) ↔ q.validates (.num d2) := by
  induction q using ind with
  | h s => exact validatesClosed_of_decimal_eqv spec s he

theorem validates_of_obj_perm {spec : Specification} (q : SchemaQuot spec)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    q.validates (.obj fs1) ↔ q.validates (.obj fs2) := by
  induction q using ind with
  | h s => exact validatesClosed_of_obj_perm spec s hwf1 hperm

/--
**Non-Congruence Theorem on `SchemaQuot`**:
Validity equivalence (`SchemaQuot.mk s1 = SchemaQuot.mk s2`) is **NOT** a congruence
inside annotation-observing contexts like `unevaluatedProperties`:
- `s1 := {"properties": {"a": true}}` and `s2 := {"not": {"not": s1}}` are **equal** in
  `SchemaQuot Specification.draft202012` (`mk s1 = mk s2`),
- yet placing them inside `{"allOf": [_], "unevaluatedProperties": false}` produces **distinct**
  quotient elements (`mk ctx1 ≠ mk ctx2`)!
-/
theorem not_congruence_unevaluatedProperties :
    let s1 : Schema := .obj { properties := some [("a", .bool true)] }
    let s2 : Schema := mkNot (mkNot s1)
    let ctxWrap (s : Schema) : Schema :=
      .obj { allOf := some [s], unevaluatedProperties := some (.bool false) }
    mk (spec := Specification.draft202012) s1 = mk s2 ∧
    mk (spec := Specification.draft202012) (ctxWrap s1) ≠ mk (ctxWrap s2) := by
  refine ⟨(mk_not_not_eq rfl rfl).symm, ?_⟩
  intro heq
  have hiff := eq_iff_validates.mp heq (.obj [("a", .num (Decimal.ofInt 1))])
  have ⟨hpass, hfail⟩ := not_not_breaks_unevaluatedProperties
  exact hfail (hiff.mp hpass)

end SchemaQuot

/-! ### 3. Boolean Algebra Quotient of Terminating Context-Preserving Schemas (`TotalSchemaQuot`) -/

/-- A `Schema` that preserves semantic context across `enterSubschema` (`SameSemCtx`) and whose
evaluation terminates on every JSON value in `(reg, ctx)`.
Includes ALL pure schemas, ALL self-contained schemas with `unevaluated*`, ALL guarded
recursive `$ref` / `$dynamicRef` schemas, AND root-`$id` schemas at their matching `rootCtx`! -/
structure TotalSchema (reg : Registry) (ctx : EvalCtx) where
  /-- Underlying core `Schema`. -/
  schema : Schema
  /-- Proof that entering `schema` preserves the semantic evaluation context. -/
  sameSemCtx : SameSemCtx (ctx.enterSubschema reg [] schema) ctx
  /-- Proof that evaluating `schema` terminates on every JSON `Value`. -/
  terminates : ∀ v : Value, Terminates reg ctx schema v

namespace TotalSchema

/-- Construct a `TotalSchema` from any `noRootId` schema with a `Guarded` proof
(discharged automatically by `by decide` and `by jsonschema_wf`!). -/
def ofGuarded {reg : Registry} {ctx : EvalCtx} (s : Schema)
    (hn : s.noRootId = true := by decide)
    (hg : Guarded reg ctx s := by jsonschema_wf) : TotalSchema reg ctx :=
  ⟨s, sameSemCtx_enterSubschema_of_noRootId reg ctx [] hn, fun _ => Terminates.of_guarded hg⟩

/-- Construct a `TotalSchema` from any schema preserving semantic context (including root-`$id`
schemas whose `$id` matches `ctx.baseUri`) and a `Guarded` proof! -/
def ofGuardedSameCtx {reg : Registry} {ctx : EvalCtx} (s : Schema)
    (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    (hg : Guarded reg ctx s := by jsonschema_wf) : TotalSchema reg ctx :=
  ⟨s, hsem, fun _ => Terminates.of_guarded hg⟩

/-- Boolean `true` schema as a `TotalSchema`. -/
def top {reg : Registry} {ctx : EvalCtx} : TotalSchema reg ctx :=
  ⟨.bool true, sameSemCtx_enterSubschema_of_noRootId reg ctx [] rfl, terminates_bool reg ctx true⟩

/-- Boolean `false` schema as a `TotalSchema`. -/
def bot {reg : Registry} {ctx : EvalCtx} : TotalSchema reg ctx :=
  ⟨.bool false, sameSemCtx_enterSubschema_of_noRootId reg ctx [] rfl, terminates_bool reg ctx false⟩

/-- Negation `{ "not": s }` preserves `TotalSchema`. -/
def not {reg : Registry} {ctx : EvalCtx} (ha : ctx.spec.vocabularies.applicator = true)
    (a : TotalSchema reg ctx) : TotalSchema reg ctx :=
  ⟨mkNot a.schema, sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkNot a.schema) rfl,
   fun v => terminates_mkNot_of_sameSemCtx reg ctx ha a.sameSemCtx (a.terminates v)⟩

/-- Binary conjunction `{ "allOf": [a, b] }` preserves `TotalSchema`. -/
def and {reg : Registry} {ctx : EvalCtx} (ha : ctx.spec.vocabularies.applicator = true)
    (a b : TotalSchema reg ctx) : TotalSchema reg ctx :=
  ⟨mkAllOf [a.schema, b.schema],
   sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAllOf [a.schema, b.schema]) rfl,
   fun v =>
    terminates_mkAllOf_of_sameSemCtx reg ctx ha
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx)
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v)⟩

/-- Binary disjunction `{ "anyOf": [a, b] }` preserves `TotalSchema`. -/
def or {reg : Registry} {ctx : EvalCtx} (ha : ctx.spec.vocabularies.applicator = true)
    (a b : TotalSchema reg ctx) : TotalSchema reg ctx :=
  ⟨mkAnyOf [a.schema, b.schema],
   sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkAnyOf [a.schema, b.schema]) rfl,
   fun v =>
    terminates_mkAnyOf_of_sameSemCtx reg ctx ha
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx)
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v)⟩

/-- Binary exclusive disjunction `{ "oneOf": [a, b] }` preserves `TotalSchema`. -/
def xor {reg : Registry} {ctx : EvalCtx} (ha : ctx.spec.vocabularies.applicator = true)
    (a b : TotalSchema reg ctx) : TotalSchema reg ctx :=
  ⟨mkOneOf [a.schema, b.schema],
   sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkOneOf [a.schema, b.schema]) rfl,
   fun v =>
    terminates_mkOneOf_of_sameSemCtx reg ctx ha
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx)
      (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v)⟩

/-- Conditional `{ "if": c, "then": t, "else": e }` preserves `TotalSchema`. -/
def ite {reg : Registry} {ctx : EvalCtx} (ha : ctx.spec.vocabularies.applicator = true)
    (c t e : TotalSchema reg ctx) : TotalSchema reg ctx :=
  ⟨mkIfThenElse c.schema (some t.schema) (some e.schema),
   sameSemCtx_enterSubschema_of_noRootId reg ctx [] (s := mkIfThenElse c.schema (some t.schema) (some e.schema)) rfl,
   fun v =>
    terminates_mkIfThenElse_of_sameSemCtx reg ctx ha c.sameSemCtx (c.terminates v)
      (fun ts h => by injection h with he; subst he; exact ⟨t.sameSemCtx, t.terminates v⟩)
      (fun es h => by injection h with he; subst he; exact ⟨e.sameSemCtx, e.terminates v⟩)⟩

/-- Semantic equivalence on `TotalSchema reg ctx`. -/
def Equiv {reg : Registry} {ctx : EvalCtx} (a b : TotalSchema reg ctx) : Prop :=
  SchemaEquivIn reg ctx a.schema b.schema

/-- `Setoid` packaging semantic equivalence on `TotalSchema reg ctx`. -/
def setoid (reg : Registry) (ctx : EvalCtx) : Setoid (TotalSchema reg ctx) :=
  ⟨Equiv,
    ⟨fun a => SchemaEquivIn.refl reg ctx a.schema,
     fun h => SchemaEquivIn.symm h,
     fun h1 h2 => SchemaEquivIn.trans h1 h2⟩⟩

end TotalSchema

/--
**Boolean-Algebra Quotient of Total JSON Schemas**:
Quotient of `TotalSchema reg ctx` modulo semantic equivalence (`∀ v, Validates a v ↔ Validates b v`).
Unlike the raw quotient over all schemas, EVERY JSON Schema boolean combinator
(`not`, `allOf`, `anyOf`, `oneOf`, `if`/`then`/`else`) lifts to a well-defined operation on
`TotalSchemaQuot reg ctx`, forming a genuine **Boolean algebra** (bounded distributive
complemented lattice) in which every law holds as a literal Lean `=` equality!
-/
def TotalSchemaQuot (reg : Registry) (ctx : EvalCtx) : Type :=
  Quotient (TotalSchema.setoid reg ctx)

namespace TotalSchemaQuot

/-- Canonical projection `a ↦ ⟦a⟧`. -/
def mk {reg : Registry} {ctx : EvalCtx} (a : TotalSchema reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.mk (TotalSchema.setoid reg ctx) a

/-- Convenience constructor from a `noRootId` + `Guarded` schema (discharged by `jsonschema_wf`). -/
def ofGuarded {reg : Registry} {ctx : EvalCtx} (s : Schema)
    (hn : s.noRootId = true := by decide)
    (hg : Guarded reg ctx s := by jsonschema_wf) : TotalSchemaQuot reg ctx :=
  mk (TotalSchema.ofGuarded s hn hg)

/-- Convenience constructor from any `SameSemCtx`-preserving + `Guarded` schema (including
root-`$id` schemas via `sameSemCtx_enterSubschema_of_matching_id`!). -/
def ofGuardedSameCtx {reg : Registry} {ctx : EvalCtx} (s : Schema)
    (hsem : SameSemCtx (ctx.enterSubschema reg [] s) ctx)
    (hg : Guarded reg ctx s := by jsonschema_wf) : TotalSchemaQuot reg ctx :=
  mk (TotalSchema.ofGuardedSameCtx s hsem hg)

@[elab_as_elim]
theorem ind {reg : Registry} {ctx : EvalCtx} {motive : TotalSchemaQuot reg ctx → Prop}
    (h : ∀ a : TotalSchema reg ctx, motive (mk a)) (q : TotalSchemaQuot reg ctx) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {reg : Registry} {ctx : EvalCtx}
    {motive : TotalSchemaQuot reg ctx → TotalSchemaQuot reg ctx → Prop}
    (h : ∀ a b : TotalSchema reg ctx, motive (mk a) (mk b))
    (q1 q2 : TotalSchemaQuot reg ctx) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

@[elab_as_elim]
theorem ind₃ {reg : Registry} {ctx : EvalCtx}
    {motive : TotalSchemaQuot reg ctx → TotalSchemaQuot reg ctx → TotalSchemaQuot reg ctx → Prop}
    (h : ∀ a b c : TotalSchema reg ctx, motive (mk a) (mk b) (mk c))
    (q1 q2 q3 : TotalSchemaQuot reg ctx) : motive q1 q2 q3 := by
  induction q1 using ind with
  | h a =>
    induction q2, q3 using ind₂ with
    | h b c => exact h a b c

/-- Lifted semantic validation on `TotalSchemaQuot reg ctx`. -/
def validates {reg : Registry} {ctx : EvalCtx} (q : TotalSchemaQuot reg ctx) (v : Value) : Prop :=
  Quotient.lift (fun a : TotalSchema reg ctx => Validates reg ctx a.schema v)
    (fun _ _ (h : TotalSchema.Equiv _ _) => propext (h v)) q

@[simp]
theorem validates_mk {reg : Registry} {ctx : EvalCtx} (a : TotalSchema reg ctx) (v : Value) :
    (mk a).validates v ↔ Validates reg ctx a.schema v :=
  Iff.rfl

theorem mk_eq_mk {reg : Registry} {ctx : EvalCtx} {a b : TotalSchema reg ctx}
    (h : SchemaEquivIn reg ctx a.schema b.schema) : mk a = mk b :=
  Quotient.sound h

theorem mk_eq_mk_iff {reg : Registry} {ctx : EvalCtx} {a b : TotalSchema reg ctx} :
    mk a = mk b ↔ SchemaEquivIn reg ctx a.schema b.schema :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

/-- **Extensionality** for `TotalSchemaQuot reg ctx`. -/
@[ext]
theorem ext {reg : Registry} {ctx : EvalCtx} {q1 q2 : TotalSchemaQuot reg ctx}
    (h : ∀ v : Value, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact mk_eq_mk h

theorem eq_iff_validates {reg : Registry} {ctx : EvalCtx} {q1 q2 : TotalSchemaQuot reg ctx} :
    q1 = q2 ↔ ∀ v : Value, q1.validates v ↔ q2.validates v :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

/-- Canonical injective embedding into the full `SchemaQuotIn reg ctx`. -/
def toSchemaQuotIn {reg : Registry} {ctx : EvalCtx} :
    TotalSchemaQuot reg ctx → SchemaQuotIn reg ctx :=
  Quotient.lift (fun a => SchemaQuotIn.mk a.schema) (fun _ _ h => SchemaQuotIn.mk_eq_mk h)

@[simp]
theorem validates_toSchemaQuotIn {reg : Registry} {ctx : EvalCtx}
    (q : TotalSchemaQuot reg ctx) (v : Value) :
    q.toSchemaQuotIn.validates v ↔ q.validates v := by
  induction q using ind with
  | h _ => exact Iff.rfl

theorem toSchemaQuotIn_injective (reg : Registry) (ctx : EvalCtx) :
    Function.Injective (toSchemaQuotIn (reg := reg) (ctx := ctx)) := by
  intro q1 q2 h
  exact ext fun v => by
    rw [← validates_toSchemaQuotIn q1 v, ← validates_toSchemaQuotIn q2 v, h]

/-- Semantic extension `TotalSchemaQuot reg ctx → (Value → Prop)` (injective Boolean-algebra homomorphism!). -/
def extension {reg : Registry} {ctx : EvalCtx} (q : TotalSchemaQuot reg ctx) : Value → Prop :=
  q.validates

theorem extension_injective (reg : Registry) (ctx : EvalCtx) :
    Function.Injective (extension (reg := reg) (ctx := ctx)) := by
  intro q1 q2 h
  exact ext fun v => by rw [show q1.validates v = extension q1 v from rfl, h]; rfl

-- Bounded Partial Order

/-- Semantic subsumption (`≤`) lifted to `TotalSchemaQuot reg ctx`. -/
def le {reg : Registry} {ctx : EvalCtx} (q1 q2 : TotalSchemaQuot reg ctx) : Prop :=
  Quotient.lift₂ (fun a b : TotalSchema reg ctx => SchemaSubsumesIn reg ctx a.schema b.schema)
    (fun _ _ _ _ h1 h2 => propext ⟨fun hsub v hv => (h2 v).mp (hsub v ((h1 v).mpr hv)),
                                    fun hsub v hv => (h2 v).mpr (hsub v ((h1 v).mp hv))⟩)
    q1 q2

instance (reg : Registry) (ctx : EvalCtx) : LE (TotalSchemaQuot reg ctx) := ⟨le⟩

theorem le_iff_validates {reg : Registry} {ctx : EvalCtx} (q1 q2 : TotalSchemaQuot reg ctx) :
    q1 ≤ q2 ↔ ∀ v : Value, q1.validates v → q2.validates v := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact Iff.rfl

theorem le_refl {reg : Registry} {ctx : EvalCtx} (q : TotalSchemaQuot reg ctx) : q ≤ q :=
  (le_iff_validates q q).mpr fun _ hv => hv

theorem le_trans {reg : Registry} {ctx : EvalCtx} {q1 q2 q3 : TotalSchemaQuot reg ctx}
    (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) : q1 ≤ q3 :=
  (le_iff_validates q1 q3).mpr fun v hv =>
    (le_iff_validates q2 q3).mp h23 v ((le_iff_validates q1 q2).mp h12 v hv)

theorem le_antisymm {reg : Registry} {ctx : EvalCtx} {q1 q2 : TotalSchemaQuot reg ctx}
    (h12 : q1 ≤ q2) (h21 : q2 ≤ q1) : q1 = q2 :=
  ext fun v => ⟨(le_iff_validates q1 q2).mp h12 v, (le_iff_validates q2 q1).mp h21 v⟩

/-- Top element (`true`) of `TotalSchemaQuot reg ctx`. -/
def top {reg : Registry} {ctx : EvalCtx} : TotalSchemaQuot reg ctx := mk TotalSchema.top
/-- Bottom element (`false`) of `TotalSchemaQuot reg ctx`. -/
def bot {reg : Registry} {ctx : EvalCtx} : TotalSchemaQuot reg ctx := mk TotalSchema.bot

@[simp]
theorem validates_top {reg : Registry} {ctx : EvalCtx} (v : Value) :
    (top (reg := reg) (ctx := ctx)).validates v :=
  validates_bool_true reg ctx v

@[simp]
theorem not_validates_bot {reg : Registry} {ctx : EvalCtx} (v : Value) :
    ¬(bot (reg := reg) (ctx := ctx)).validates v :=
  not_validates_bool_false reg ctx v

theorem le_top {reg : Registry} {ctx : EvalCtx} (q : TotalSchemaQuot reg ctx) : q ≤ top :=
  (le_iff_validates q top).mpr fun v _ => validates_top v

theorem bot_le {reg : Registry} {ctx : EvalCtx} (q : TotalSchemaQuot reg ctx) : bot ≤ q :=
  (le_iff_validates bot q).mpr fun v hf => absurd hf (not_validates_bot v)

theorem bot_ne_top (reg : Registry) (ctx : EvalCtx) :
    (bot (reg := reg) (ctx := ctx)) ≠ top := by
  intro h
  have hv := (eq_iff_validates.mp h .null).mpr (validates_top .null)
  exact not_validates_bot .null hv

-- Lifted Boolean-Algebra Operations (from `not`, `allOf`, `anyOf`, `oneOf`, `if`/`then`/`else`)

/-- Lifted complement (`not`), well-defined on `TotalSchemaQuot reg ctx`! -/
def compl {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (q : TotalSchemaQuot reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.lift (fun a => mk (TotalSchema.not ha a))
    (fun a b h => mk_eq_mk fun v => by
      rw [TotalSchema.not, TotalSchema.not,
          validates_not_iff_of_sameSemCtx reg ctx ha a.sameSemCtx (a.terminates v),
          validates_not_iff_of_sameSemCtx reg ctx ha b.sameSemCtx (b.terminates v), h v])
    q

/-- Lifted meet (`allOf`), well-defined on `TotalSchemaQuot reg ctx`! -/
def inf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (q1 q2 : TotalSchemaQuot reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.lift₂ (fun a b => mk (TotalSchema.and ha a b))
    (fun a1 b1 a2 b2 ha12 hb12 => mk_eq_mk fun v => by
      have hs1 : ∀ s ∈ [a1.schema, b1.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a1.sameSemCtx; exact b1.sameSemCtx
      have ht1 : ∀ s ∈ [a1.schema, b1.schema], Terminates reg ctx s v := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a1.terminates v; exact b1.terminates v
      have hs2 : ∀ s ∈ [a2.schema, b2.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a2.sameSemCtx; exact b2.sameSemCtx
      have ht2 : ∀ s ∈ [a2.schema, b2.schema], Terminates reg ctx s v := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a2.terminates v; exact b2.terminates v
      rw [TotalSchema.and, TotalSchema.and,
          validates_allOf_iff_of_sameSemCtx reg ctx ha hs1 ht1,
          validates_allOf_iff_of_sameSemCtx reg ctx ha hs2 ht2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [ha12 v, hb12 v])
    q1 q2

/-- Lifted join (`anyOf`), well-defined on `TotalSchemaQuot reg ctx`! -/
def sup {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (q1 q2 : TotalSchemaQuot reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.lift₂ (fun a b => mk (TotalSchema.or ha a b))
    (fun a1 b1 a2 b2 ha12 hb12 => mk_eq_mk fun v => by
      have hs1 : ∀ s ∈ [a1.schema, b1.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a1.sameSemCtx; exact b1.sameSemCtx
      have ht1 : ∀ s ∈ [a1.schema, b1.schema], Terminates reg ctx s v := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a1.terminates v; exact b1.terminates v
      have hs2 : ∀ s ∈ [a2.schema, b2.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a2.sameSemCtx; exact b2.sameSemCtx
      have ht2 : ∀ s ∈ [a2.schema, b2.schema], Terminates reg ctx s v := by
        intro s hs; simp at hs; rcases hs with rfl | rfl; exact a2.terminates v; exact b2.terminates v
      rw [TotalSchema.or, TotalSchema.or,
          validates_anyOf_iff_of_sameSemCtx reg ctx ha hs1 ht1,
          validates_anyOf_iff_of_sameSemCtx reg ctx ha hs2 ht2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [ha12 v, hb12 v])
    q1 q2

private theorem validates_oneOf_pair {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (a b : TotalSchema reg ctx) (v : Value) :
    Validates reg ctx (mkOneOf [a.schema, b.schema]) v ↔
      (Validates reg ctx a.schema v ∧ ¬Validates reg ctx b.schema v) ∨
      (¬Validates reg ctx a.schema v ∧ Validates reg ctx b.schema v) := by
  have hs : ∀ s ∈ [a.schema, b.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
    intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx
  have ht : ∀ s ∈ [a.schema, b.schema], Terminates reg ctx s v := by
    intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v
  rw [validates_oneOf_iff_count_of_sameSemCtx reg ctx ha hs ht]
  simp only [List.countP_cons, List.countP_nil]
  by_cases hva : Validates reg ctx a.schema v <;> by_cases hvb : Validates reg ctx b.schema v <;>
    simp [validatesBool, hva, hvb]

/-- Lifted exclusive disjunction (`oneOf`), well-defined on `TotalSchemaQuot reg ctx`! -/
def xor {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (q1 q2 : TotalSchemaQuot reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.lift₂ (fun a b => mk (TotalSchema.xor ha a b))
    (fun a1 b1 a2 b2 ha12 hb12 => mk_eq_mk fun v => by
      rw [TotalSchema.xor, TotalSchema.xor,
          validates_oneOf_pair ha a1 b1 v, validates_oneOf_pair ha a2 b2 v, ha12 v, hb12 v])
    q1 q2

/-- Lifted conditional (`if`/`then`/`else`), well-defined on `TotalSchemaQuot reg ctx`! -/
def ite {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (qc qt qe : TotalSchemaQuot reg ctx) : TotalSchemaQuot reg ctx :=
  Quotient.lift (fun c =>
    Quotient.lift₂ (fun t e => mk (TotalSchema.ite ha c t e))
      (fun t1 e1 t2 e2 ht12 he12 => mk_eq_mk fun v => by
        rw [TotalSchema.ite, TotalSchema.ite,
            validates_ifThenElse_iff_of_sameSemCtx reg ctx ha c.sameSemCtx (c.terminates v)
              (fun ts h => by injection h with he; subst he; exact ⟨t1.sameSemCtx, t1.terminates v⟩)
              (fun es h => by injection h with he; subst he; exact ⟨e1.sameSemCtx, e1.terminates v⟩),
            validates_ifThenElse_iff_of_sameSemCtx reg ctx ha c.sameSemCtx (c.terminates v)
              (fun ts h => by injection h with he; subst he; exact ⟨t2.sameSemCtx, t2.terminates v⟩)
              (fun es h => by injection h with he; subst he; exact ⟨e2.sameSemCtx, e2.terminates v⟩)]
        simp only [ht12 v, he12 v])
      qt qe)
    (fun c1 c2 hc12 => by
      induction qt, qe using ind₂ with
      | h t e =>
        exact mk_eq_mk fun v => by
          rw [TotalSchema.ite, TotalSchema.ite,
              validates_ifThenElse_iff_of_sameSemCtx reg ctx ha c1.sameSemCtx (c1.terminates v)
                (fun ts h => by injection h with he; subst he; exact ⟨t.sameSemCtx, t.terminates v⟩)
                (fun es h => by injection h with he; subst he; exact ⟨e.sameSemCtx, e.terminates v⟩),
              validates_ifThenElse_iff_of_sameSemCtx reg ctx ha c2.sameSemCtx (c2.terminates v)
                (fun ts h => by injection h with he; subst he; exact ⟨t.sameSemCtx, t.terminates v⟩)
                (fun es h => by injection h with he; subst he; exact ⟨e.sameSemCtx, e.terminates v⟩)]
          simp only [hc12 v])
    qc

/-- N-ary conjunction (`allOf`) lifted to lists of quotient elements. -/
def allOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (qs : List (TotalSchemaQuot reg ctx)) : TotalSchemaQuot reg ctx :=
  qs.foldr (inf ha) top

/-- N-ary disjunction (`anyOf`) lifted to lists of quotient elements. -/
def anyOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true := by rfl)
    (qs : List (TotalSchemaQuot reg ctx)) : TotalSchemaQuot reg ctx :=
  qs.foldr (sup ha) bot

-- Characterization theorems (connecting lifted ops to `validates`)

@[simp]
theorem validates_compl {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (q : TotalSchemaQuot reg ctx) (v : Value) :
    (compl ha q).validates v ↔ ¬q.validates v := by
  induction q using ind with
  | h a => exact validates_not_iff_of_sameSemCtx reg ctx ha a.sameSemCtx (a.terminates v)

@[simp]
theorem validates_inf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (q1 q2 : TotalSchemaQuot reg ctx) (v : Value) :
    (inf ha q1 q2).validates v ↔ q1.validates v ∧ q2.validates v := by
  induction q1, q2 using ind₂ with
  | h a b =>
    have hs : ∀ s ∈ [a.schema, b.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
      intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx
    have ht : ∀ s ∈ [a.schema, b.schema], Terminates reg ctx s v := by
      intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v
    change Validates reg ctx (mkAllOf [a.schema, b.schema]) v ↔ _
    rw [validates_allOf_iff_of_sameSemCtx reg ctx ha hs ht]
    simp

@[simp]
theorem validates_sup {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (q1 q2 : TotalSchemaQuot reg ctx) (v : Value) :
    (sup ha q1 q2).validates v ↔ q1.validates v ∨ q2.validates v := by
  induction q1, q2 using ind₂ with
  | h a b =>
    have hs : ∀ s ∈ [a.schema, b.schema], SameSemCtx (ctx.enterSubschema reg [] s) ctx := by
      intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.sameSemCtx; exact b.sameSemCtx
    have ht : ∀ s ∈ [a.schema, b.schema], Terminates reg ctx s v := by
      intro s hs; simp at hs; rcases hs with rfl | rfl; exact a.terminates v; exact b.terminates v
    change Validates reg ctx (mkAnyOf [a.schema, b.schema]) v ↔ _
    rw [validates_anyOf_iff_of_sameSemCtx reg ctx ha hs ht]
    simp

@[simp]
theorem validates_xor {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (q1 q2 : TotalSchemaQuot reg ctx) (v : Value) :
    (xor ha q1 q2).validates v ↔
      (q1.validates v ∧ ¬q2.validates v) ∨ (¬q1.validates v ∧ q2.validates v) := by
  induction q1, q2 using ind₂ with
  | h a b => exact validates_oneOf_pair ha a b v

@[simp]
theorem validates_ite {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (qc qt qe : TotalSchemaQuot reg ctx) (v : Value) :
    (ite ha qc qt qe).validates v ↔
      (qc.validates v → qt.validates v) ∧ (¬qc.validates v → qe.validates v) := by
  induction qc, qt, qe using ind₃ with
  | h c t e =>
    exact validates_ifThenElse_iff_of_sameSemCtx reg ctx ha c.sameSemCtx (c.terminates v)
      (fun ts h => by injection h with he; subst he; exact ⟨t.sameSemCtx, t.terminates v⟩)
      (fun es h => by injection h with he; subst he; exact ⟨e.sameSemCtx, e.terminates v⟩)

@[simp]
theorem validates_allOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (qs : List (TotalSchemaQuot reg ctx)) (v : Value) :
    (allOf ha qs).validates v ↔ ∀ q ∈ qs, q.validates v := by
  induction qs with
  | nil => simp [allOf]
  | cons q rest ih =>
    simp only [allOf, List.foldr_cons, validates_inf, List.mem_cons, forall_eq_or_imp]
    rw [show List.foldr (inf ha) top rest = allOf ha rest from rfl, ih]

@[simp]
theorem validates_anyOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    (qs : List (TotalSchemaQuot reg ctx)) (v : Value) :
    (anyOf ha qs).validates v ↔ ∃ q ∈ qs, q.validates v := by
  induction qs with
  | nil => simp [anyOf]
  | cons q rest ih =>
    simp only [anyOf, List.foldr_cons, validates_sup, List.mem_cons, exists_eq_or_imp]
    rw [show List.foldr (sup ha) bot rest = anyOf ha rest from rfl, ih]

-- Complete Boolean Algebra Laws (all literal `=` equalities!)

theorem inf_le_left {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    inf ha a b ≤ a :=
  (le_iff_validates _ _).mpr fun v hv => ((validates_inf ha a b v).mp hv).1

theorem inf_le_right {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    inf ha a b ≤ b :=
  (le_iff_validates _ _).mpr fun v hv => ((validates_inf ha a b v).mp hv).2

theorem le_inf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) {a b c : TotalSchemaQuot reg ctx}
    (hab : a ≤ b) (hac : a ≤ c) : a ≤ inf ha b c :=
  (le_iff_validates _ _).mpr fun v hv =>
    (validates_inf ha b c v).mpr ⟨(le_iff_validates _ _).mp hab v hv,
                                  (le_iff_validates _ _).mp hac v hv⟩

theorem le_sup_left {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    a ≤ sup ha a b :=
  (le_iff_validates _ _).mpr fun v hv => (validates_sup ha a b v).mpr (Or.inl hv)

theorem le_sup_right {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    b ≤ sup ha a b :=
  (le_iff_validates _ _).mpr fun v hv => (validates_sup ha a b v).mpr (Or.inr hv)

theorem sup_le {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) {a b c : TotalSchemaQuot reg ctx}
    (hac : a ≤ c) (hbc : b ≤ c) : sup ha a b ≤ c :=
  (le_iff_validates _ _).mpr fun v hv =>
    ((validates_sup ha a b v).mp hv).elim
      ((le_iff_validates _ _).mp hac v) ((le_iff_validates _ _).mp hbc v)

theorem inf_comm {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    inf ha a b = inf ha b a :=
  ext fun v => by simp [and_comm]

theorem inf_assoc {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b c : TotalSchemaQuot reg ctx) :
    inf ha (inf ha a b) c = inf ha a (inf ha b c) :=
  ext fun v => by simp [and_assoc]

theorem inf_idem {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    inf ha a a = a :=
  ext fun v => by simp

theorem inf_top {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    inf ha a top = a :=
  ext fun v => by simp

theorem inf_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    inf ha a bot = bot :=
  ext fun v => by simp

theorem sup_comm {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    sup ha a b = sup ha b a :=
  ext fun v => by simp [or_comm]

theorem sup_assoc {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b c : TotalSchemaQuot reg ctx) :
    sup ha (sup ha a b) c = sup ha a (sup ha b c) :=
  ext fun v => by simp [or_assoc]

theorem sup_idem {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    sup ha a a = a :=
  ext fun v => by simp

theorem sup_top {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    sup ha a top = top :=
  ext fun v => by simp

theorem sup_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    sup ha a bot = a :=
  ext fun v => by simp

theorem inf_sup_self {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    inf ha a (sup ha a b) = a :=
  ext fun v => by
    simp only [validates_inf, validates_sup]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

theorem sup_inf_self {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    sup ha a (inf ha a b) = a :=
  ext fun v => by
    simp only [validates_sup, validates_inf]
    exact ⟨fun h => h.elim id fun h' => h'.1, Or.inl⟩

theorem inf_sup_left {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b c : TotalSchemaQuot reg ctx) :
    inf ha a (sup ha b c) = sup ha (inf ha a b) (inf ha a c) :=
  ext fun v => by simp [and_or_left]

theorem sup_inf_left {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b c : TotalSchemaQuot reg ctx) :
    sup ha a (inf ha b c) = inf ha (sup ha a b) (sup ha a c) :=
  ext fun v => by simp [or_and_left]

theorem inf_compl_self {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    inf ha a (compl ha a) = bot :=
  ext fun v => by simp

theorem sup_compl_self {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    sup ha a (compl ha a) = top :=
  ext fun v => by simp [Classical.em]

theorem compl_compl {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    compl ha (compl ha a) = a :=
  ext fun v => by simp

theorem compl_top {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) :
    compl ha (top (reg := reg) (ctx := ctx)) = bot :=
  ext fun v => by simp

theorem compl_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) :
    compl ha (bot (reg := reg) (ctx := ctx)) = top :=
  ext fun v => by simp

/-- De Morgan's Law for `inf` (literal equality!). -/
theorem compl_inf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    compl ha (inf ha a b) = sup ha (compl ha a) (compl ha b) :=
  ext fun v => by
    simp only [validates_compl, validates_inf, validates_sup]
    exact Classical.not_and_iff_not_or_not

/-- De Morgan's Law for `sup` (literal equality!). -/
theorem compl_sup {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    compl ha (sup ha a b) = inf ha (compl ha a) (compl ha b) :=
  ext fun v => by simp [not_or]

theorem compl_le_compl_iff {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    compl ha b ≤ compl ha a ↔ a ≤ b := by
  simp only [le_iff_validates, validates_compl]
  exact ⟨fun h v hva => Classical.byContradiction fun hnb => h v hnb hva,
         fun h v hnb hva => hnb (h v hva)⟩

theorem le_iff_inf_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    a ≤ b ↔ inf ha a b = a := by
  constructor
  · intro h; exact le_antisymm (inf_le_left ha a b) (le_inf ha (le_refl a) h)
  · intro h; rw [← h]; exact inf_le_right ha a b

theorem le_iff_sup_eq {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    a ≤ b ↔ sup ha a b = b := by
  constructor
  · intro h; exact le_antisymm (sup_le ha h (le_refl b)) (le_sup_right ha a b)
  · intro h; rw [← h]; exact le_sup_left ha a b

-- `xor` (`oneOf`), `ite` (`if`/`then`/`else`), and N-ary list laws

theorem xor_comm {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    xor ha a b = xor ha b a :=
  ext fun v => by simp [or_comm, and_comm]

theorem xor_self {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    xor ha a a = bot :=
  ext fun v => by simp

theorem xor_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    xor ha a bot = a :=
  ext fun v => by simp

theorem xor_top {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a : TotalSchemaQuot reg ctx) :
    xor ha a top = compl ha a :=
  ext fun v => by simp

theorem xor_eq_sup_inf_compl {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (a b : TotalSchemaQuot reg ctx) :
    xor ha a b = sup ha (inf ha a (compl ha b)) (inf ha (compl ha a) b) :=
  ext fun v => by simp

theorem ite_top {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (t e : TotalSchemaQuot reg ctx) :
    ite ha top t e = t :=
  ext fun v => by simp

theorem ite_bot {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (t e : TotalSchemaQuot reg ctx) :
    ite ha bot t e = e :=
  ext fun v => by simp

theorem ite_eq_inf_sup {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (c t e : TotalSchemaQuot reg ctx) :
    ite ha c t e = inf ha (sup ha (compl ha c) t) (sup ha c e) :=
  ext fun v => by
    simp only [validates_ite, validates_inf, validates_sup, validates_compl]
    by_cases hc : c.validates v <;> simp [hc]

theorem compl_allOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (qs : List (TotalSchemaQuot reg ctx)) :
    compl ha (allOf ha qs) = anyOf ha (qs.map (compl ha)) := by
  induction qs with
  | nil => exact compl_top ha
  | cons q rest ih =>
    simp only [allOf, anyOf, List.foldr_cons, List.map_cons] at ih ⊢
    rw [compl_inf ha, ih]

theorem compl_anyOf {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true) (qs : List (TotalSchemaQuot reg ctx)) :
    compl ha (anyOf ha qs) = allOf ha (qs.map (compl ha)) := by
  induction qs with
  | nil => exact compl_bot ha
  | cons q rest ih =>
    simp only [allOf, anyOf, List.foldr_cons, List.map_cons] at ih ⊢
    rw [compl_sup ha, ih]

theorem allOf_perm {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {qs1 qs2 : List (TotalSchemaQuot reg ctx)} (hperm : qs1.Perm qs2) :
    allOf ha qs1 = allOf ha qs2 :=
  ext fun v => by
    simp only [validates_allOf]
    exact ⟨fun h q hq => h q (hperm.symm.subset hq), fun h q hq => h q (hperm.subset hq)⟩

theorem anyOf_perm {reg : Registry} {ctx : EvalCtx}
    (ha : ctx.spec.vocabularies.applicator = true)
    {qs1 qs2 : List (TotalSchemaQuot reg ctx)} (hperm : qs1.Perm qs2) :
    anyOf ha qs1 = anyOf ha qs2 :=
  ext fun v => by
    simp only [validates_anyOf]
    exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, hperm.subset hq, hv⟩,
           fun ⟨q, hq, hv⟩ => ⟨q, hperm.symm.subset hq, hv⟩⟩

end TotalSchemaQuot

/-! ### 4. Annotation-Aware Congruence Quotient (`AnnotSchemaQuot spec`) -/

/-- `Setoid` packaging annotation-aware semantic equivalence `SchemaAnnotEquiv spec`.
Unlike raw `SchemaEquiv`, `SchemaAnnotEquiv` is a **true congruence** across ALL 17 subschema
keywords — including `unevaluatedProperties` and `unevaluatedItems`! -/
def SchemaAnnotEquiv.setoid (spec : Specification) : Setoid Schema :=
  ⟨SchemaAnnotEquiv spec, ⟨SchemaAnnotEquiv.refl spec, SchemaAnnotEquiv.symm, SchemaAnnotEquiv.trans⟩⟩

/--
**Annotation-Aware Schema Quotient (`AnnotSchemaQuot spec`)**:
Quotient of all `Schema`s modulo `SchemaAnnotEquiv spec` (identical validation outcomes AND
evaluation-equivalent surviving annotations across every registry, base URI, dynamic scope,
instance location, and JSON value).

Every dialect-preserving multi-layer 17-keyword `SchemaCtx` (`C.noDialectSwitch = true`, including
`unevaluatedProperties`, `unevaluatedItems`, and `$id` frames without `$schema`!) lifts to a
well-defined operation `AnnotSchemaQuot.plug` on this quotient!
-/
def AnnotSchemaQuot (spec : Specification) : Type :=
  Quotient (SchemaAnnotEquiv.setoid spec)

namespace AnnotSchemaQuot

/-- Canonical projection `s ↦ ⟦s⟧_annot` into `AnnotSchemaQuot spec`. -/
def mk {spec : Specification} (s : Schema) : AnnotSchemaQuot spec :=
  Quotient.mk (SchemaAnnotEquiv.setoid spec) s

@[elab_as_elim]
theorem ind {spec : Specification} {motive : AnnotSchemaQuot spec → Prop}
    (h : ∀ s : Schema, motive (mk s)) (q : AnnotSchemaQuot spec) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {spec : Specification} {motive : AnnotSchemaQuot spec → AnnotSchemaQuot spec → Prop}
    (h : ∀ s1 s2 : Schema, motive (mk s1) (mk s2))
    (q1 q2 : AnnotSchemaQuot spec) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

theorem mk_eq_mk {spec : Specification} {s1 s2 : Schema} (h : SchemaAnnotEquiv spec s1 s2) :
    mk (spec := spec) s1 = mk s2 :=
  Quotient.sound h

theorem mk_eq_mk_iff {spec : Specification} {s1 s2 : Schema} :
    mk (spec := spec) s1 = mk s2 ↔ SchemaAnnotEquiv spec s1 s2 :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

/-- Forget annotations to obtain the entered-root closed validation predicate
`AnnotSchemaQuot spec → Value → Prop` (evaluating `s` under `Registry.empty` after entering
any root `$id`). For `noRootId` schemas this agrees identically with `ValidatesClosed spec s v`
(see `toClosedValidates_eq_validatesClosed_of_noRootId`). -/
def toClosedValidates {spec : Specification} (q : AnnotSchemaQuot spec) (v : Value) : Prop :=
  Quotient.lift
    (fun s => Validates Registry.empty ((closedCtx spec).enterSubschema Registry.empty [] s) s v)
    (fun _ _ (h : SchemaAnnotEquiv spec _ _) =>
      propext (OutcomesAgree.validates_iff
        (h Registry.empty "" (DynamicScope.singleton "" spec) JsonPointer.empty v)))
    q

theorem toClosedValidates_eq_validatesClosed_of_noRootId {spec : Specification} {s : Schema}
    (hn : s.noRootId = true) (v : Value) :
    (mk (spec := spec) s).toClosedValidates v ↔ ValidatesClosed spec s v :=
  validates_of_sameSemCtx Registry.empty
    (sameSemCtx_enterSubschema_of_noRootId Registry.empty (closedCtx spec) [] hn) s v

/-- **Headline Congruence Lifting**: ANY dialect-preserving 17-keyword multi-layer `SchemaCtx`
(`C.noDialectSwitch = true` — including embedded `$id` frames with `schemaUri = none` AND
`unevaluatedProperties`/`unevaluatedItems`!) lifts to a well-defined function
`AnnotSchemaQuot spec → AnnotSchemaQuot spec`! -/
def plug {spec : Specification} (C : SchemaCtx) (hnd : C.noDialectSwitch = true)
    (q : AnnotSchemaQuot spec) : AnnotSchemaQuot spec :=
  Quotient.lift (fun s => mk (C.plug s))
    (fun _ _ h => mk_eq_mk (SchemaAnnotEquiv.congr_ctx C hnd h)) q

@[simp]
theorem plug_mk {spec : Specification} (C : SchemaCtx) (hnd : C.noDialectSwitch = true) (s : Schema) :
    plug (spec := spec) C hnd (mk s) = mk (C.plug s) :=
  rfl

/-- **Literal `=` Congruence Rule**: equal elements in `AnnotSchemaQuot spec` remain literally
equal when plugged into ANY dialect-preserving 17-keyword `SchemaCtx`! -/
theorem congr_ctx {spec : Specification} (C : SchemaCtx) (hnd : C.noDialectSwitch = true)
    {s1 s2 : Schema} (h : mk (spec := spec) s1 = mk s2) :
    mk (spec := spec) (C.plug s1) = mk (C.plug s2) :=
  congrArg (plug C hnd) h

-- Literal `=` algebraic identities in `AnnotSchemaQuot spec` (safe to `rw` inside `unevaluated*`!)

theorem mk_emptyObj_eq_true (spec : Specification) :
    mk (spec := spec) (.obj {}) = mk (.bool true) :=
  mk_eq_mk (SchemaAnnotEquivAll.emptyObj_equiv_true.toSpec spec)

theorem mk_allOf_nil_eq_true (spec : Specification) :
    mk (spec := spec) (mkAllOf []) = mk (.bool true) :=
  mk_eq_mk (SchemaAnnotEquivAll.allOf_nil.toSpec spec)

theorem mk_anyOf_nil_eq_false {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    mk (spec := spec) (mkAnyOf []) = mk (.bool false) :=
  mk_eq_mk (SchemaAnnotEquiv.anyOf_nil ha)

theorem mk_not_true_eq_false {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    mk (spec := spec) (mkNot (.bool true)) = mk (.bool false) :=
  mk_eq_mk (SchemaAnnotEquiv.not_true ha)

theorem mk_not_false_eq_true {spec : Specification} (ha : spec.vocabularies.applicator = true) :
    mk (spec := spec) (mkNot (.bool false)) = mk (.bool true) :=
  mk_eq_mk (SchemaAnnotEquiv.not_false ha)

theorem mk_allOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAllOf [s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.allOf_singleton ha s)

theorem mk_anyOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAnyOf [s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.anyOf_singleton ha s)

theorem mk_oneOf_singleton_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkOneOf [s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.oneOf_singleton ha s)

theorem mk_allOf_perm_eq (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (spec := spec) (mkAllOf ss1) = mk (mkAllOf ss2) :=
  mk_eq_mk (SchemaAnnotEquivAll.allOf_perm hperm |>.toSpec spec)

theorem mk_anyOf_perm_eq (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (spec := spec) (mkAnyOf ss1) = mk (mkAnyOf ss2) :=
  mk_eq_mk (SchemaAnnotEquivAll.anyOf_perm hperm |>.toSpec spec)

theorem mk_oneOf_perm_eq (spec : Specification) {ss1 ss2 : List Schema} (hperm : ss1.Perm ss2) :
    mk (spec := spec) (mkOneOf ss1) = mk (mkOneOf ss2) :=
  mk_eq_mk (SchemaAnnotEquivAll.oneOf_perm hperm |>.toSpec spec)

theorem mk_allOf_true_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAllOf [.bool true, s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.allOf_true ha s)

theorem mk_anyOf_false_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAnyOf [.bool false, s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.anyOf_false ha s)

theorem mk_allOf_idem_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAllOf [s, s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.allOf_idem ha s)

theorem mk_anyOf_idem_eq {spec : Specification} (ha : spec.vocabularies.applicator = true)
    (s : Schema) :
    mk (spec := spec) (mkAnyOf [s, s]) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.anyOf_idem ha s)

/-- **Double Negation as Literal `=` in `AnnotSchemaQuot`** whenever `emitsNoEvalAnnots s = true`
(decidable by `rfl` / `decide`!), immediately enabling `rw` inside `unevaluatedProperties` /
`unevaluatedItems` via `AnnotSchemaQuot.congr_ctx`! -/
theorem mk_not_not_eq_of_emitsNoEvalAnnots {spec : Specification}
    (ha : spec.vocabularies.applicator = true) {s : Schema} (h : emitsNoEvalAnnots s = true) :
    mk (spec := spec) (mkNot (mkNot s)) = mk s :=
  mk_eq_mk (SchemaAnnotEquiv.not_not_of_emitsNoEvalAnnots ha h)

/-- **Strict Refinement Witness**: `{"properties": {"a": true}}` and its double negation are
equal in `SchemaQuot` (`SchemaQuot.not_congruence_unevaluatedProperties`), yet **strictly
distinct** in `AnnotSchemaQuot`! -/
theorem properties_ne_not_not :
    let propA : Schema := .obj { properties := some [("a", .bool true)] }
    mk (spec := Specification.draft202012) propA ≠ mk (mkNot (mkNot propA)) := by
  dsimp only
  intro heq
  let propA : Schema := .obj { properties := some [("a", .bool true)] }
  let C : SchemaCtx := .frame (ObjFrame.allOf { unevaluatedProperties := some (.bool false) } [] []) .hole
  have hplug : mk (spec := Specification.draft202012) (C.plug propA) = mk (C.plug (mkNot (mkNot propA))) :=
    congr_ctx C rfl heq
  have hval := congrArg (fun q => q.toClosedValidates (.obj [("a", .num (Decimal.ofInt 1))])) hplug
  have ⟨hpass, hfail⟩ := not_not_breaks_unevaluatedProperties
  exact hfail (Eq.mp hval hpass)

end AnnotSchemaQuot

end Jsonschema.Theorems

/-! ### 5. Typed Dialect Quotients (`Draft202012.SchemaQuot` & `V1.SchemaQuot`) -/

namespace Jsonschema.Draft202012

open Jsonschema Jsonschema.Spec Jsonschema.Optimize Jsonschema.Theorems

theorem SchemaEquiv.refl (s : Draft202012.Schema) : Draft202012.SchemaEquiv s s :=
  fun _ => Iff.rfl

theorem SchemaEquiv.symm {s1 s2 : Draft202012.Schema} (h : Draft202012.SchemaEquiv s1 s2) :
    Draft202012.SchemaEquiv s2 s1 :=
  fun v => (h v).symm

theorem SchemaEquiv.trans {s1 s2 s3 : Draft202012.Schema}
    (h12 : Draft202012.SchemaEquiv s1 s2) (h23 : Draft202012.SchemaEquiv s2 s3) :
    Draft202012.SchemaEquiv s1 s3 :=
  fun v => (h12 v).trans (h23 v)

/-- `Setoid` packaging `Draft202012.SchemaEquiv`. -/
def SchemaEquiv.setoid : Setoid Draft202012.Schema :=
  ⟨Draft202012.SchemaEquiv, ⟨SchemaEquiv.refl, SchemaEquiv.symm, SchemaEquiv.trans⟩⟩

/-- Quotient of typed `Draft202012.Schema`s modulo semantic equivalence. -/
def SchemaQuot : Type :=
  Quotient SchemaEquiv.setoid

namespace SchemaQuot

/-- Canonical projection into `Draft202012.SchemaQuot`. -/
def mk (s : Draft202012.Schema) : Draft202012.SchemaQuot :=
  Quotient.mk SchemaEquiv.setoid s

@[elab_as_elim]
theorem ind {motive : Draft202012.SchemaQuot → Prop}
    (h : ∀ s : Draft202012.Schema, motive (mk s)) (q : Draft202012.SchemaQuot) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {motive : Draft202012.SchemaQuot → Draft202012.SchemaQuot → Prop}
    (h : ∀ s1 s2 : Draft202012.Schema, motive (mk s1) (mk s2))
    (q1 q2 : Draft202012.SchemaQuot) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

/-- Semantic validation predicate lifted to `Draft202012.SchemaQuot`. -/
def validates (q : Draft202012.SchemaQuot) (v : Value) : Prop :=
  Quotient.lift (fun s => Draft202012.ValidatesClosed s v)
    (fun _ _ (h : Draft202012.SchemaEquiv _ _) => propext (h v)) q

@[simp]
theorem validates_mk (s : Draft202012.Schema) (v : Value) :
    (mk s).validates v ↔ Draft202012.ValidatesClosed s v :=
  Iff.rfl

theorem mk_eq_mk {s1 s2 : Draft202012.Schema} (h : Draft202012.SchemaEquiv s1 s2) :
    mk s1 = mk s2 :=
  Quotient.sound h

theorem mk_eq_mk_iff {s1 s2 : Draft202012.Schema} :
    mk s1 = mk s2 ↔ Draft202012.SchemaEquiv s1 s2 :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

@[ext]
theorem ext {q1 q2 : Draft202012.SchemaQuot}
    (h : ∀ v : Value, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact mk_eq_mk h

theorem eq_iff_validates {q1 q2 : Draft202012.SchemaQuot} :
    q1 = q2 ↔ ∀ v : Value, q1.validates v ↔ q2.validates v :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

/-- Semantic extension predicate of a `Draft202012.SchemaQuot` class. -/
def extension (q : Draft202012.SchemaQuot) : Value → Prop := q.validates

theorem extension_injective : Function.Injective extension := by
  intro q1 q2 h
  exact ext fun v => by rw [show q1.validates v = extension q1 v from rfl, h]; rfl

/-- Canonical injective embedding `Draft202012.SchemaQuot → Theorems.SchemaQuot Specification.draft202012`. -/
def toCoreQuot : Draft202012.SchemaQuot → Theorems.SchemaQuot Specification.draft202012 :=
  Quotient.lift (fun s => Theorems.SchemaQuot.mk s.toCore)
    (fun _ _ h => Theorems.SchemaQuot.mk_eq_mk h)

@[simp]
theorem validates_toCoreQuot (q : Draft202012.SchemaQuot) (v : Value) :
    q.toCoreQuot.validates v ↔ q.validates v := by
  induction q using ind with
  | h _ => exact Iff.rfl

theorem toCoreQuot_injective : Function.Injective toCoreQuot := by
  intro q1 q2 h
  exact ext fun v => by rw [← validates_toCoreQuot q1 v, ← validates_toCoreQuot q2 v, h]

/-- Semantic subsumption (`≤`) on `Draft202012.SchemaQuot`. -/
def le (q1 q2 : Draft202012.SchemaQuot) : Prop :=
  Quotient.lift₂ Draft202012.SchemaSubsumes
    (fun _ _ _ _ h1 h2 => propext ⟨fun hsub v hv => (h2 v).mp (hsub v ((h1 v).mpr hv)),
                                    fun hsub v hv => (h2 v).mpr (hsub v ((h1 v).mp hv))⟩)
    q1 q2

instance : LE Draft202012.SchemaQuot := ⟨le⟩

theorem le_iff_validates (q1 q2 : Draft202012.SchemaQuot) :
    q1 ≤ q2 ↔ ∀ v : Value, q1.validates v → q2.validates v := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact Iff.rfl

theorem le_refl (q : Draft202012.SchemaQuot) : q ≤ q :=
  (le_iff_validates q q).mpr fun _ hv => hv

theorem le_trans {q1 q2 q3 : Draft202012.SchemaQuot} (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) : q1 ≤ q3 :=
  (le_iff_validates q1 q3).mpr fun v hv =>
    (le_iff_validates q2 q3).mp h23 v ((le_iff_validates q1 q2).mp h12 v hv)

theorem le_antisymm {q1 q2 : Draft202012.SchemaQuot} (h12 : q1 ≤ q2) (h21 : q2 ≤ q1) : q1 = q2 :=
  ext fun v => ⟨(le_iff_validates q1 q2).mp h12 v, (le_iff_validates q2 q1).mp h21 v⟩

/-- Top element (`true`) of `Draft202012.SchemaQuot`. -/
def top : Draft202012.SchemaQuot := mk Draft202012.Schema.top
/-- Bottom element (`false`) of `Draft202012.SchemaQuot`. -/
def bot : Draft202012.SchemaQuot := mk Draft202012.Schema.bot

@[simp]
theorem validates_top (v : Value) : top.validates v := by
  change Spec.ValidatesClosed specification Draft202012.Schema.top.toCore v
  rw [Draft202012.Schema.top, Draft202012.Schema.toCore_bool]
  exact validates_bool_true _ _ v

@[simp]
theorem not_validates_bot (v : Value) : ¬bot.validates v := by
  change ¬Spec.ValidatesClosed specification Draft202012.Schema.bot.toCore v
  rw [Draft202012.Schema.bot, Draft202012.Schema.toCore_bool]
  exact not_validates_bool_false _ _ v

theorem le_top (q : Draft202012.SchemaQuot) : q ≤ top :=
  (le_iff_validates q top).mpr fun v _ => validates_top v

theorem bot_le (q : Draft202012.SchemaQuot) : bot ≤ q :=
  (le_iff_validates bot q).mpr fun v hf => absurd hf (not_validates_bot v)

theorem bot_ne_top : bot ≠ top := by
  intro h
  have hv := (eq_iff_validates.mp h .null).mpr (validates_top .null)
  exact not_validates_bot .null hv

/-- **Unconditional Type-Preserving Dialect Simplifier as Literal Equality** in `Draft202012.SchemaQuot`! -/
theorem mk_simplify_eq (s : Draft202012.Schema) :
    mk (Draft202012.simplify s) = mk s :=
  mk_eq_mk (Draft202012.simplify_equiv s)

theorem validates_of_value_eqv (q : Draft202012.SchemaQuot)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    q.validates v1 ↔ q.validates v2 := by
  induction q using ind with
  | h s => exact draft202012_of_value_eqv s hwf1 hwf2 heqv

theorem validates_of_decimal_eqv (q : Draft202012.SchemaQuot)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    q.validates (.num d1) ↔ q.validates (.num d2) := by
  induction q using ind with
  | h s => exact draft202012_of_decimal_eqv s he

theorem validates_of_obj_perm (q : Draft202012.SchemaQuot)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    q.validates (.obj fs1) ↔ q.validates (.obj fs2) := by
  induction q using ind with
  | h s => exact draft202012_of_obj_perm s hwf1 hperm

end SchemaQuot

end Jsonschema.Draft202012

namespace Jsonschema.V1

open Jsonschema Jsonschema.Spec Jsonschema.Optimize Jsonschema.Theorems

theorem SchemaEquiv.refl (s : V1.Schema) : V1.SchemaEquiv s s :=
  fun _ => Iff.rfl

theorem SchemaEquiv.symm {s1 s2 : V1.Schema} (h : V1.SchemaEquiv s1 s2) :
    V1.SchemaEquiv s2 s1 :=
  fun v => (h v).symm

theorem SchemaEquiv.trans {s1 s2 s3 : V1.Schema}
    (h12 : V1.SchemaEquiv s1 s2) (h23 : V1.SchemaEquiv s2 s3) :
    V1.SchemaEquiv s1 s3 :=
  fun v => (h12 v).trans (h23 v)

/-- `Setoid` packaging `V1.SchemaEquiv`. -/
def SchemaEquiv.setoid : Setoid V1.Schema :=
  ⟨V1.SchemaEquiv, ⟨SchemaEquiv.refl, SchemaEquiv.symm, SchemaEquiv.trans⟩⟩

/-- Quotient of typed `V1.Schema`s modulo semantic equivalence. -/
def SchemaQuot : Type :=
  Quotient SchemaEquiv.setoid

namespace SchemaQuot

/-- Canonical projection into `V1.SchemaQuot`. -/
def mk (s : V1.Schema) : V1.SchemaQuot :=
  Quotient.mk SchemaEquiv.setoid s

@[elab_as_elim]
theorem ind {motive : V1.SchemaQuot → Prop}
    (h : ∀ s : V1.Schema, motive (mk s)) (q : V1.SchemaQuot) : motive q :=
  Quotient.ind h q

@[elab_as_elim]
theorem ind₂ {motive : V1.SchemaQuot → V1.SchemaQuot → Prop}
    (h : ∀ s1 s2 : V1.Schema, motive (mk s1) (mk s2))
    (q1 q2 : V1.SchemaQuot) : motive q1 q2 :=
  Quotient.ind₂ h q1 q2

/-- Semantic validation predicate lifted to `V1.SchemaQuot`. -/
def validates (q : V1.SchemaQuot) (v : Value) : Prop :=
  Quotient.lift (fun s => V1.ValidatesClosed s v)
    (fun _ _ (h : V1.SchemaEquiv _ _) => propext (h v)) q

@[simp]
theorem validates_mk (s : V1.Schema) (v : Value) :
    (mk s).validates v ↔ V1.ValidatesClosed s v :=
  Iff.rfl

theorem mk_eq_mk {s1 s2 : V1.Schema} (h : V1.SchemaEquiv s1 s2) :
    mk s1 = mk s2 :=
  Quotient.sound h

theorem mk_eq_mk_iff {s1 s2 : V1.Schema} :
    mk s1 = mk s2 ↔ V1.SchemaEquiv s1 s2 :=
  ⟨fun h => Quotient.exact h, mk_eq_mk⟩

@[ext]
theorem ext {q1 q2 : V1.SchemaQuot}
    (h : ∀ v : Value, q1.validates v ↔ q2.validates v) : q1 = q2 := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact mk_eq_mk h

theorem eq_iff_validates {q1 q2 : V1.SchemaQuot} :
    q1 = q2 ↔ ∀ v : Value, q1.validates v ↔ q2.validates v :=
  ⟨fun h _ => h ▸ Iff.rfl, ext⟩

/-- Semantic extension predicate of a `V1.SchemaQuot` class. -/
def extension (q : V1.SchemaQuot) : Value → Prop := q.validates

theorem extension_injective : Function.Injective extension := by
  intro q1 q2 h
  exact ext fun v => by rw [show q1.validates v = extension q1 v from rfl, h]; rfl

/-- Canonical injective embedding `V1.SchemaQuot → Theorems.SchemaQuot Specification.v1`. -/
def toCoreQuot : V1.SchemaQuot → Theorems.SchemaQuot Specification.v1 :=
  Quotient.lift (fun s => Theorems.SchemaQuot.mk s.toCore)
    (fun _ _ h => Theorems.SchemaQuot.mk_eq_mk h)

@[simp]
theorem validates_toCoreQuot (q : V1.SchemaQuot) (v : Value) :
    q.toCoreQuot.validates v ↔ q.validates v := by
  induction q using ind with
  | h _ => exact Iff.rfl

theorem toCoreQuot_injective : Function.Injective toCoreQuot := by
  intro q1 q2 h
  exact ext fun v => by rw [← validates_toCoreQuot q1 v, ← validates_toCoreQuot q2 v, h]

/-- Semantic subsumption (`≤`) on `V1.SchemaQuot`. -/
def le (q1 q2 : V1.SchemaQuot) : Prop :=
  Quotient.lift₂ V1.SchemaSubsumes
    (fun _ _ _ _ h1 h2 => propext ⟨fun hsub v hv => (h2 v).mp (hsub v ((h1 v).mpr hv)),
                                    fun hsub v hv => (h2 v).mpr (hsub v ((h1 v).mp hv))⟩)
    q1 q2

instance : LE V1.SchemaQuot := ⟨le⟩

theorem le_iff_validates (q1 q2 : V1.SchemaQuot) :
    q1 ≤ q2 ↔ ∀ v : Value, q1.validates v → q2.validates v := by
  induction q1, q2 using ind₂ with
  | h _ _ => exact Iff.rfl

theorem le_refl (q : V1.SchemaQuot) : q ≤ q :=
  (le_iff_validates q q).mpr fun _ hv => hv

theorem le_trans {q1 q2 q3 : V1.SchemaQuot} (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) : q1 ≤ q3 :=
  (le_iff_validates q1 q3).mpr fun v hv =>
    (le_iff_validates q2 q3).mp h23 v ((le_iff_validates q1 q2).mp h12 v hv)

theorem le_antisymm {q1 q2 : V1.SchemaQuot} (h12 : q1 ≤ q2) (h21 : q2 ≤ q1) : q1 = q2 :=
  ext fun v => ⟨(le_iff_validates q1 q2).mp h12 v, (le_iff_validates q2 q1).mp h21 v⟩

/-- Top element (`true`) of `V1.SchemaQuot`. -/
def top : V1.SchemaQuot := mk V1.Schema.top
/-- Bottom element (`false`) of `V1.SchemaQuot`. -/
def bot : V1.SchemaQuot := mk V1.Schema.bot

@[simp]
theorem validates_top (v : Value) : top.validates v := by
  change Spec.ValidatesClosed specification V1.Schema.top.toCore v
  rw [V1.Schema.top, V1.Schema.toCore_bool]
  exact validates_bool_true _ _ v

@[simp]
theorem not_validates_bot (v : Value) : ¬bot.validates v := by
  change ¬Spec.ValidatesClosed specification V1.Schema.bot.toCore v
  rw [V1.Schema.bot, V1.Schema.toCore_bool]
  exact not_validates_bool_false _ _ v

theorem le_top (q : V1.SchemaQuot) : q ≤ top :=
  (le_iff_validates q top).mpr fun v _ => validates_top v

theorem bot_le (q : V1.SchemaQuot) : bot ≤ q :=
  (le_iff_validates bot q).mpr fun v hf => absurd hf (not_validates_bot v)

theorem bot_ne_top : bot ≠ top := by
  intro h
  have hv := (eq_iff_validates.mp h .null).mpr (validates_top .null)
  exact not_validates_bot .null hv

/-- **Unconditional Type-Preserving Dialect Simplifier as Literal Equality** in `V1.SchemaQuot`! -/
theorem mk_simplify_eq (s : V1.Schema) :
    mk (V1.simplify s) = mk s :=
  mk_eq_mk (V1.simplify_equiv s)

theorem validates_of_value_eqv (q : V1.SchemaQuot)
    {v1 v2 : Value} (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    q.validates v1 ↔ q.validates v2 := by
  induction q using ind with
  | h s => exact v1_of_value_eqv s hwf1 hwf2 heqv

theorem validates_of_decimal_eqv (q : V1.SchemaQuot)
    {d1 d2 : Decimal} (he : d1.eqv d2) :
    q.validates (.num d1) ↔ q.validates (.num d2) := by
  induction q using ind with
  | h s => exact v1_of_decimal_eqv s he

theorem validates_of_obj_perm (q : V1.SchemaQuot)
    {fs1 fs2 : List (String × Value)}
    (hwf1 : (Value.obj fs1).WellFormed) (hperm : fs1.Perm fs2) :
    q.validates (.obj fs1) ↔ q.validates (.obj fs2) := by
  induction q using ind with
  | h s => exact v1_of_obj_perm s hwf1 hperm

end SchemaQuot

end Jsonschema.V1
