module

public import Jsonschema.Data.Regex
public import Jsonschema.Referencing.Registry
public import Jsonschema.Spec.Annotations

@[expose] public section

namespace Jsonschema.Spec

open Jsonschema.Referencing

/-!
# Formal Specification of JSON Schema (Draft 2020-12 & v1)

This module defines the ground-truth declarative semantics of JSON Schema Core & Validation:
1. Declarative keyword propositions (`SatisfiesType`, `SatisfiesMultipleOf`, ..., `SatisfiesValidation`)
   with exact decidability / equivalence proofs (`evalValidationB_iff`).
2. Modular per-keyword big-step evaluation operators (`evalRefStep`, `evalAllOfStep`, ..., `evalNode`)
   mirroring `../json-schema-spec` (Draft 2020-12 & v1).
3. Step-indexed least fixed point `evalFuel` and declarative relations `EvaluatesTo` and `Validates`.
4. Core meta-theorems: monotonicity (`evalFuel_mono`), determinism (`evaluatesTo_det`),
   and annotation soundness (`evaluatesTo_invalid_no_annots`).
-/

/-! ### 1. Declarative Propositions for Validation Vocabulary Keywords -/

def SatisfiesType (ts : List SimpleType) (v : Value) : Prop :=
  ∃ t ∈ ts, t.matchesProp v

def SatisfiesEnum (es : List Value) (v : Value) : Prop :=
  ∃ e ∈ es, v.eqv e

def SatisfiesConst (c : Value) (v : Value) : Prop :=
  v.eqv c

def SatisfiesMultipleOf (d : Decimal) (v : Value) : Prop :=
  ∀ n : Decimal, v = .num n → 0 < d.mantissa ∧ n.isMultipleOf d

def SatisfiesMaximum (m : Decimal) (v : Value) : Prop :=
  ∀ n : Decimal, v = .num n → n.le m

def SatisfiesExclusiveMaximum (m : Decimal) (v : Value) : Prop :=
  ∀ n : Decimal, v = .num n → n.lt m

def SatisfiesMinimum (m : Decimal) (v : Value) : Prop :=
  ∀ n : Decimal, v = .num n → m.le n

def SatisfiesExclusiveMinimum (m : Decimal) (v : Value) : Prop :=
  ∀ n : Decimal, v = .num n → m.lt n

def SatisfiesMaxLength (k : Nat) (v : Value) : Prop :=
  ∀ s : String, v = .str s → s.length ≤ k

def SatisfiesMinLength (k : Nat) (v : Value) : Prop :=
  ∀ s : String, v = .str s → k ≤ s.length

def SatisfiesPattern (pat : String) (v : Value) : Prop :=
  ∀ s : String, v = .str s → Regex.test pat s = true

def SatisfiesMaxItems (k : Nat) (v : Value) : Prop :=
  ∀ xs : List Value, v = .arr xs → xs.length ≤ k

def SatisfiesMinItems (k : Nat) (v : Value) : Prop :=
  ∀ xs : List Value, v = .arr xs → k ≤ xs.length

def SatisfiesUniqueItems (u : Bool) (v : Value) : Prop :=
  u = true → ∀ xs : List Value, v = .arr xs →
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ¬xs[i].eqv xs[j]

def SatisfiesMaxProperties (k : Nat) (v : Value) : Prop :=
  ∀ fs : List (String × Value), v = .obj fs → fs.length ≤ k

def SatisfiesMinProperties (k : Nat) (v : Value) : Prop :=
  ∀ fs : List (String × Value), v = .obj fs → k ≤ fs.length

def SatisfiesRequired (req : List String) (v : Value) : Prop :=
  ∀ fs : List (String × Value), v = .obj fs →
    ∀ k ∈ req, (Value.lookupField fs k).isSome = true

def SatisfiesDependentRequired (deps : List (String × List String)) (v : Value) : Prop :=
  ∀ fs : List (String × Value), v = .obj fs →
    ∀ p ∈ deps, (Value.lookupField fs p.1).isSome = true →
      ∀ r ∈ p.2, (Value.lookupField fs r).isSome = true

def optProp {α : Type} (o : Option α) (P : α → Prop) : Prop :=
  match o with
  | none => True
  | some x => P x

/-- Complete declarative conjunction of all Validation vocabulary assertions on a `SchemaObj`. -/
def SatisfiesValidation (vocabs : Vocabularies) (o : SchemaObj) (v : Value) : Prop :=
  vocabs.validation = true →
    optProp o.«type» (SatisfiesType · v) ∧
    optProp o.«enum» (SatisfiesEnum · v) ∧
    optProp o.«const» (SatisfiesConst · v) ∧
    optProp o.multipleOf (SatisfiesMultipleOf · v) ∧
    optProp o.maximum (SatisfiesMaximum · v) ∧
    optProp o.exclusiveMaximum (SatisfiesExclusiveMaximum · v) ∧
    optProp o.minimum (SatisfiesMinimum · v) ∧
    optProp o.exclusiveMinimum (SatisfiesExclusiveMinimum · v) ∧
    optProp o.maxLength (SatisfiesMaxLength · v) ∧
    optProp o.minLength (SatisfiesMinLength · v) ∧
    optProp o.pattern (SatisfiesPattern · v) ∧
    optProp o.maxItems (SatisfiesMaxItems · v) ∧
    optProp o.minItems (SatisfiesMinItems · v) ∧
    optProp o.uniqueItems (SatisfiesUniqueItems · v) ∧
    optProp o.maxProperties (SatisfiesMaxProperties · v) ∧
    optProp o.minProperties (SatisfiesMinProperties · v) ∧
    optProp o.required (SatisfiesRequired · v) ∧
    optProp o.dependentRequired (SatisfiesDependentRequired · v)

/-! ### Executable Validation Assertions & Equivalence Proofs -/

def checkTypeB (ts : List SimpleType) (v : Value) : Bool := ts.any (·.matchesB v)
def checkEnumB (es : List Value) (v : Value) : Bool := es.any (fun e => v.eqvB e)
def checkConstB (c : Value) (v : Value) : Bool := v.eqvB c
def checkMultipleOfB (d : Decimal) (v : Value) : Bool :=
  match v with | .num n => n.isMultipleOfB d | _ => true
def checkMaximumB (m : Decimal) (v : Value) : Bool :=
  match v with | .num n => n.bleFast m | _ => true
def checkExclusiveMaximumB (m : Decimal) (v : Value) : Bool :=
  match v with | .num n => n.bltFast m | _ => true
def checkMinimumB (m : Decimal) (v : Value) : Bool :=
  match v with | .num n => m.bleFast n | _ => true
def checkExclusiveMinimumB (m : Decimal) (v : Value) : Bool :=
  match v with | .num n => m.bltFast n | _ => true
def checkMaxLengthB (k : Nat) (v : Value) : Bool :=
  match v with | .str s => decide (s.length ≤ k) | _ => true
def checkMinLengthB (k : Nat) (v : Value) : Bool :=
  match v with | .str s => decide (k ≤ s.length) | _ => true
def checkPatternB (pat : String) (v : Value) : Bool :=
  match v with | .str s => Regex.test pat s | _ => true
def checkMaxItemsB (k : Nat) (v : Value) : Bool :=
  match v with | .arr xs => decide (xs.length ≤ k) | _ => true
def checkMinItemsB (k : Nat) (v : Value) : Bool :=
  match v with | .arr xs => decide (k ≤ xs.length) | _ => true
def checkUniqueItemsB (u : Bool) (v : Value) : Bool :=
  if u then match v with | .arr xs => Value.allUnique xs | _ => true else true
def checkMaxPropertiesB (k : Nat) (v : Value) : Bool :=
  match v with | .obj fs => decide (fs.length ≤ k) | _ => true
def checkMinPropertiesB (k : Nat) (v : Value) : Bool :=
  match v with | .obj fs => decide (k ≤ fs.length) | _ => true
def checkRequiredB (req : List String) (v : Value) : Bool :=
  match v with
  | .obj fs => req.all fun k => (Value.lookupField fs k).isSome
  | _ => true
def checkDependentRequiredB (deps : List (String × List String)) (v : Value) : Bool :=
  match v with
  | .obj fs =>
    deps.all fun (k, reqs) =>
      if (Value.lookupField fs k).isSome then
        reqs.all fun r => (Value.lookupField fs r).isSome
      else true
  | _ => true

@[inline] def optBool {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with | none => true | some x => f x

theorem optBool_iff {α : Type} (o : Option α) (f : α → Bool) (P : α → Prop)
    (h : ∀ x, f x = true ↔ P x) : optBool o f = true ↔ optProp o P := by
  cases o <;> simp [optBool, optProp, h]

theorem checkTypeB_iff (ts : List SimpleType) (v : Value) :
    checkTypeB ts v = true ↔ SatisfiesType ts v := by
  simp [checkTypeB, SatisfiesType, SimpleType.matchesB_iff]

theorem checkEnumB_iff (es : List Value) (v : Value) :
    checkEnumB es v = true ↔ SatisfiesEnum es v := by
  simp [checkEnumB, SatisfiesEnum, Value.eqvB_iff_eqv]

theorem checkConstB_iff (c v : Value) :
    checkConstB c v = true ↔ SatisfiesConst c v :=
  Value.eqvB_iff_eqv v c

theorem checkMultipleOfB_iff (d : Decimal) (v : Value) :
    checkMultipleOfB d v = true ↔ SatisfiesMultipleOf d v := by
  cases v <;> simp [checkMultipleOfB, SatisfiesMultipleOf]
  rename_i n
  by_cases hpos : 0 < d.mantissa
  · rw [Decimal.isMultipleOfB_iff n d hpos]
    exact ⟨fun h => ⟨hpos, h⟩, fun ⟨_, h⟩ => h⟩
  · have hle : d.mantissa ≤ 0 := by omega
    simp [Decimal.isMultipleOfB, Decimal.isMultipleOfFields, hle, hpos]

theorem checkMaximumB_iff (m : Decimal) (v : Value) :
    checkMaximumB m v = true ↔ SatisfiesMaximum m v := by
  cases v <;> simp [checkMaximumB, SatisfiesMaximum, Decimal.bleFast_iff_le]

theorem checkExclusiveMaximumB_iff (m : Decimal) (v : Value) :
    checkExclusiveMaximumB m v = true ↔ SatisfiesExclusiveMaximum m v := by
  cases v <;> simp [checkExclusiveMaximumB, SatisfiesExclusiveMaximum, Decimal.bltFast_iff_lt]

theorem checkMinimumB_iff (m : Decimal) (v : Value) :
    checkMinimumB m v = true ↔ SatisfiesMinimum m v := by
  cases v <;> simp [checkMinimumB, SatisfiesMinimum, Decimal.bleFast_iff_le]

theorem checkExclusiveMinimumB_iff (m : Decimal) (v : Value) :
    checkExclusiveMinimumB m v = true ↔ SatisfiesExclusiveMinimum m v := by
  cases v <;> simp [checkExclusiveMinimumB, SatisfiesExclusiveMinimum, Decimal.bltFast_iff_lt]

theorem checkMaxLengthB_iff (k : Nat) (v : Value) :
    checkMaxLengthB k v = true ↔ SatisfiesMaxLength k v := by
  cases v <;> simp [checkMaxLengthB, SatisfiesMaxLength]

theorem checkMinLengthB_iff (k : Nat) (v : Value) :
    checkMinLengthB k v = true ↔ SatisfiesMinLength k v := by
  cases v <;> simp [checkMinLengthB, SatisfiesMinLength]

theorem checkPatternB_iff (pat : String) (v : Value) :
    checkPatternB pat v = true ↔ SatisfiesPattern pat v := by
  cases v <;> simp [checkPatternB, SatisfiesPattern]

theorem checkMaxItemsB_iff (k : Nat) (v : Value) :
    checkMaxItemsB k v = true ↔ SatisfiesMaxItems k v := by
  cases v <;> simp [checkMaxItemsB, SatisfiesMaxItems]

theorem checkMinItemsB_iff (k : Nat) (v : Value) :
    checkMinItemsB k v = true ↔ SatisfiesMinItems k v := by
  cases v <;> simp [checkMinItemsB, SatisfiesMinItems]

theorem checkUniqueItemsB_iff (u : Bool) (v : Value) :
    checkUniqueItemsB u v = true ↔ SatisfiesUniqueItems u v := by
  cases u <;> cases v <;> simp [checkUniqueItemsB, SatisfiesUniqueItems, Value.allUnique_iff]

theorem checkMaxPropertiesB_iff (k : Nat) (v : Value) :
    checkMaxPropertiesB k v = true ↔ SatisfiesMaxProperties k v := by
  cases v <;> simp [checkMaxPropertiesB, SatisfiesMaxProperties]

theorem checkMinPropertiesB_iff (k : Nat) (v : Value) :
    checkMinPropertiesB k v = true ↔ SatisfiesMinProperties k v := by
  cases v <;> simp [checkMinPropertiesB, SatisfiesMinProperties]

theorem checkRequiredB_iff (req : List String) (v : Value) :
    checkRequiredB req v = true ↔ SatisfiesRequired req v := by
  cases v <;> simp [checkRequiredB, SatisfiesRequired]

theorem checkDependentRequiredB_iff (deps : List (String × List String)) (v : Value) :
    checkDependentRequiredB deps v = true ↔ SatisfiesDependentRequired deps v := by
  cases v <;> simp [checkDependentRequiredB, SatisfiesDependentRequired]
  rename_i fs
  constructor
  · intro h a b hab hsome r hr
    rcases h a b hab with hnone | hall
    · rw [hnone] at hsome; cases hsome
    · exact hall r hr
  · intro h a b hab
    cases hl : Value.lookupField fs a with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr (h a b hab (by simp [hl]))

/-- Executable boolean check of all Validation vocabulary assertions on `o`. -/
def evalValidationB (vocabs : Vocabularies) (o : SchemaObj) (v : Value) : Bool :=
  if !vocabs.validation then true
  else
    optBool o.«type» (checkTypeB · v) &&
    optBool o.«enum» (checkEnumB · v) &&
    optBool o.«const» (checkConstB · v) &&
    optBool o.multipleOf (checkMultipleOfB · v) &&
    optBool o.maximum (checkMaximumB · v) &&
    optBool o.exclusiveMaximum (checkExclusiveMaximumB · v) &&
    optBool o.minimum (checkMinimumB · v) &&
    optBool o.exclusiveMinimum (checkExclusiveMinimumB · v) &&
    optBool o.maxLength (checkMaxLengthB · v) &&
    optBool o.minLength (checkMinLengthB · v) &&
    optBool o.pattern (checkPatternB · v) &&
    optBool o.maxItems (checkMaxItemsB · v) &&
    optBool o.minItems (checkMinItemsB · v) &&
    optBool o.uniqueItems (checkUniqueItemsB · v) &&
    optBool o.maxProperties (checkMaxPropertiesB · v) &&
    optBool o.minProperties (checkMinPropertiesB · v) &&
    optBool o.required (checkRequiredB · v) &&
    optBool o.dependentRequired (checkDependentRequiredB · v)

/-- Soundness & completeness of `evalValidationB` against declarative `SatisfiesValidation`. -/
theorem evalValidationB_iff (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalValidationB vocabs o v = true ↔ SatisfiesValidation vocabs o v := by
  unfold evalValidationB SatisfiesValidation
  cases hv : vocabs.validation
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_implies, Bool.and_eq_true,
      and_assoc]
    rw [optBool_iff _ _ _ (fun x => checkTypeB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkEnumB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkConstB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMultipleOfB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMaximumB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkExclusiveMaximumB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMinimumB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkExclusiveMinimumB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMaxLengthB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMinLengthB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkPatternB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMaxItemsB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMinItemsB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkUniqueItemsB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMaxPropertiesB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkMinPropertiesB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkRequiredB_iff x v)]
    rw [optBool_iff _ _ _ (fun x => checkDependentRequiredB_iff x v)]

def optErr {α : Type} (opt : Option α) (f : α → Bool) (mkErr : α → ValidationError) :
    List ValidationError :=
  match opt with
  | none => []
  | some x => if f x then [] else [mkErr x]

theorem optErr_isEmpty {α : Type} (opt : Option α) (f : α → Bool) (mkErr : α → ValidationError) :
    (optErr opt f mkErr).isEmpty = optBool opt f := by
  cases opt with
  | none => rfl
  | some x => cases h : f x <;> simp [optErr, optBool, h]

private theorem list_isEmpty_append {α : Type} (l1 l2 : List α) :
    (l1 ++ l2).isEmpty = (l1.isEmpty && l2.isEmpty) := by
  cases l1 <;> rfl

/-- Collect structured diagnostic errors for failing Validation vocabulary assertions. -/
def collectValidationErrors (loc : JsonPointer) (schemaLoc : String)
    (vocabs : Vocabularies) (o : SchemaObj) (v : Value) : List ValidationError :=
  if !vocabs.validation then []
  else
    optErr o.«type» (checkTypeB · v) (fun ts => ⟨loc, schemaLoc, "type", s!"expected type in {ts.map toString}, got {v.typeName}", []⟩) ++
    optErr o.«enum» (checkEnumB · v) (fun _ => ⟨loc, schemaLoc, "enum", "instance does not match any value in enum", []⟩) ++
    optErr o.«const» (checkConstB · v) (fun _ => ⟨loc, schemaLoc, "const", "instance does not match const value", []⟩) ++
    optErr o.multipleOf (checkMultipleOfB · v) (fun d => ⟨loc, schemaLoc, "multipleOf", s!"number is not a multiple of {d}", []⟩) ++
    optErr o.maximum (checkMaximumB · v) (fun m => ⟨loc, schemaLoc, "maximum", s!"number exceeds maximum {m}", []⟩) ++
    optErr o.exclusiveMaximum (checkExclusiveMaximumB · v) (fun m => ⟨loc, schemaLoc, "exclusiveMaximum", s!"number must be < {m}", []⟩) ++
    optErr o.minimum (checkMinimumB · v) (fun m => ⟨loc, schemaLoc, "minimum", s!"number is below minimum {m}", []⟩) ++
    optErr o.exclusiveMinimum (checkExclusiveMinimumB · v) (fun m => ⟨loc, schemaLoc, "exclusiveMinimum", s!"number must be > {m}", []⟩) ++
    optErr o.maxLength (checkMaxLengthB · v) (fun k => ⟨loc, schemaLoc, "maxLength", s!"string length exceeds {k}", []⟩) ++
    optErr o.minLength (checkMinLengthB · v) (fun k => ⟨loc, schemaLoc, "minLength", s!"string length below {k}", []⟩) ++
    optErr o.pattern (checkPatternB · v) (fun p => ⟨loc, schemaLoc, "pattern", s!"string does not match pattern '{p}'", []⟩) ++
    optErr o.maxItems (checkMaxItemsB · v) (fun k => ⟨loc, schemaLoc, "maxItems", s!"array length exceeds {k}", []⟩) ++
    optErr o.minItems (checkMinItemsB · v) (fun k => ⟨loc, schemaLoc, "minItems", s!"array length below {k}", []⟩) ++
    optErr o.uniqueItems (checkUniqueItemsB · v) (fun _ => ⟨loc, schemaLoc, "uniqueItems", "array items are not unique", []⟩) ++
    optErr o.maxProperties (checkMaxPropertiesB · v) (fun k => ⟨loc, schemaLoc, "maxProperties", s!"object has more than {k} properties", []⟩) ++
    optErr o.minProperties (checkMinPropertiesB · v) (fun k => ⟨loc, schemaLoc, "minProperties", s!"object has fewer than {k} properties", []⟩) ++
    optErr o.required (checkRequiredB · v) (fun _ => ⟨loc, schemaLoc, "required", "object missing required property", []⟩) ++
    optErr o.dependentRequired (checkDependentRequiredB · v) (fun _ => ⟨loc, schemaLoc, "dependentRequired", "missing dependent required property", []⟩)

theorem collectValidationErrors_isEmpty_iff (loc : JsonPointer) (schemaLoc : String)
    (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    (collectValidationErrors loc schemaLoc vocabs o v).isEmpty = evalValidationB vocabs o v := by
  unfold collectValidationErrors evalValidationB
  cases hv : vocabs.validation
  · rfl
  · simp [list_isEmpty_append, optErr_isEmpty, Bool.and_assoc]

/-! ### 2. Evaluation Context & Direct Annotations -/

/--
Dynamic evaluation context tracking the current instance location, canonical schema location,
active specification (dialect + vocabularies), and dynamic scope stack.
-/
structure EvalCtx where
  instanceLocation : JsonPointer := JsonPointer.empty
  baseUri : String := ""
  schemaPointer : JsonPointer := JsonPointer.empty
  spec : Specification := Specification.draft202012
  dynamicScope : DynamicScope := DynamicScope.singleton "" Specification.draft202012
  deriving Inhabited

namespace EvalCtx

def schemaLocation (ctx : EvalCtx) : String :=
  ctx.baseUri ++ ctx.schemaPointer.toUriFragment

def enterSubschema (reg : Registry) (ctx : EvalCtx) (kws : List String) (sub : Schema) : EvalCtx :=
  let nextPtr := kws.foldl JsonPointer.push ctx.schemaPointer
  match sub with
  | .obj o =>
    match o.id with
    | some idStr =>
      if !(Url.RFC3986.stripFragment idStr).isEmpty then
        let newBase := Url.RFC3986.stripFragment (Url.RFC3986.resolve ctx.baseUri idStr)
        let newSpec := reg.resolveSpecification ctx.spec o.schemaUri
        { ctx with
          baseUri := newBase
          schemaPointer := JsonPointer.empty
          spec := newSpec
          dynamicScope := ctx.dynamicScope.push newBase newSpec }
      else
        { ctx with schemaPointer := nextPtr }
    | none => { ctx with schemaPointer := nextPtr }
  | .bool _ => { ctx with schemaPointer := nextPtr }

def withInstanceLoc (ctx : EvalCtx) (loc : JsonPointer) : EvalCtx :=
  { ctx with instanceLocation := loc }

def fromResolved (ctx : EvalCtx) (t : ResolvedTarget) : EvalCtx :=
  { instanceLocation := ctx.instanceLocation
    baseUri := t.baseUri
    schemaPointer := t.pointer
    spec := t.spec
    dynamicScope := t.dynamicScope }

end EvalCtx

/-- Collect all direct non-applicator annotations produced by a valid `SchemaObj`. -/
def collectDirectAnnotations (ctx : EvalCtx) (o : SchemaObj) (v : Value) : List Annotation :=
  let loc := ctx.instanceLocation
  let sloc := ctx.schemaLocation
  let voc := ctx.spec.vocabularies
  let mk (kw : String) (val : Value) : Annotation := ⟨loc, sloc, kw, val⟩
  let metaAnnots : List Annotation :=
    if !voc.metaData then []
    else
      (match o.title with | some s => [mk "title" (.str s)] | none => []) ++
      (match o.description with | some s => [mk "description" (.str s)] | none => []) ++
      (match o.default with | some d => [mk "default" d] | none => []) ++
      (match o.deprecated with | some b => [mk "deprecated" (.bool b)] | none => []) ++
      (match o.readOnly with | some b => [mk "readOnly" (.bool b)] | none => []) ++
      (match o.writeOnly with | some b => [mk "writeOnly" (.bool b)] | none => []) ++
      (match o.examples with | some xs => [mk "examples" (.arr xs)] | none => [])
  let formatAnnots : List Annotation :=
    if !(voc.formatAnnotation || voc.formatAssertion) then []
    else match o.format with | some f => [mk "format" (.str f)] | none => []
  let contentAnnots : List Annotation :=
    if !voc.content then []
    else match v with
      | .str _ =>
        (match o.contentEncoding with | some s => [mk "contentEncoding" (.str s)] | none => []) ++
        (match o.contentMediaType with | some s => [mk "contentMediaType" (.str s)] | none => []) ++
        (match o.contentMediaType, o.contentSchema with
         | some _, some cs => [mk "contentSchema" cs]
         | _, _ => [])
      | _ => []
  let unknownAnnots : List Annotation :=
    o.unknown.map fun (k, val) => mk k val
  metaAnnots ++ formatAnnots ++ contentAnnots ++ unknownAnnots

/-! ### 3. StepResult & Monotonicity Infrastructure -/

/-- Three-valued step result distinguishing normal evaluation, resolution errors, and fuel exhaustion. -/
inductive StepResult (α : Type) where
  | ok (val : α)
  | err (msg : String)
  | outOfFuel
  deriving Repr, Inhabited

namespace StepResult

@[inline] def bind {α β : Type} (r : StepResult α) (f : α → StepResult β) : StepResult β :=
  match r with
  | .ok a => f a
  | .err m => .err m
  | .outOfFuel => .outOfFuel

@[inline] def map {α β : Type} (f : α → β) (r : StepResult α) : StepResult β :=
  match r with
  | .ok a => .ok (f a)
  | .err m => .err m
  | .outOfFuel => .outOfFuel

end StepResult

/-- Refinement order on `StepResult`: `outOfFuel` is bottom and refines to any result. -/
def StepRefines {α : Type} (r1 r2 : StepResult α) : Prop :=
  match r1 with
  | .outOfFuel => True
  | .ok a => r2 = .ok a
  | .err m => r2 = .err m

@[refl] theorem stepRefines_refl {α : Type} (r : StepResult α) : StepRefines r r := by
  cases r <;> simp [StepRefines]

theorem stepRefines_trans {α : Type} {r1 r2 r3 : StepResult α}
    (h12 : StepRefines r1 r2) (h23 : StepRefines r2 r3) : StepRefines r1 r3 := by
  cases r1 with
  | outOfFuel => trivial
  | ok a => simp only [StepRefines] at h12; subst h12; exact h23
  | err m => simp only [StepRefines] at h12; subst h12; exact h23

theorem stepRefines_bind {α β : Type} {r1 r2 : StepResult α} {f1 f2 : α → StepResult β}
    (hr : StepRefines r1 r2) (hf : ∀ a, StepRefines (f1 a) (f2 a)) :
    StepRefines (r1.bind f1) (r2.bind f2) := by
  cases r1 with
  | outOfFuel => trivial
  | ok a => simp only [StepRefines] at hr; subst hr; exact hf a
  | err m => simp only [StepRefines] at hr; subst hr; rfl

theorem stepRefines_map {α β : Type} {r1 r2 : StepResult α} (f : α → β)
    (hr : StepRefines r1 r2) : StepRefines (r1.map f) (r2.map f) := by
  cases r1 with
  | outOfFuel => trivial
  | ok a => simp only [StepRefines] at hr; subst hr; rfl
  | err m => simp only [StepRefines] at hr; subst hr; rfl

def foldStep {α β : Type} (f : β → α → StepResult β) : β → List α → StepResult β
  | acc, [] => .ok acc
  | acc, x :: xs => (f acc x).bind fun acc' => foldStep f acc' xs

def foldStepIdx {α β : Type} (f : β → Nat → α → StepResult β) (idx : Nat) :
    β → List α → StepResult β
  | acc, [] => .ok acc
  | acc, x :: xs => (f acc idx x).bind fun acc' => foldStepIdx f (idx + 1) acc' xs

theorem foldStep_mono {α β : Type} {f1 f2 : β → α → StepResult β}
    (hf : ∀ acc x, StepRefines (f1 acc x) (f2 acc x)) :
    ∀ (xs : List α) (acc : β), StepRefines (foldStep f1 acc xs) (foldStep f2 acc xs) := by
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    exact stepRefines_bind (hf acc x) (fun acc' => ih acc')

theorem foldStepIdx_mono {α β : Type} {f1 f2 : β → Nat → α → StepResult β}
    (hf : ∀ acc i x, StepRefines (f1 acc i x) (f2 acc i x)) :
    ∀ (xs : List α) (idx : Nat) (acc : β),
      StepRefines (foldStepIdx f1 idx acc xs) (foldStepIdx f2 idx acc xs) := by
  intro xs
  induction xs with
  | nil => intro idx acc; rfl
  | cons x rest ih =>
    intro idx acc
    exact stepRefines_bind (hf acc idx x) (fun acc' => ih (idx + 1) acc')

/-! ### 4. Modular Per-Keyword Evaluation Steps -/

/-- Accumulated state across keywords of a single `SchemaObj`. -/
structure ObjAcc where
  valid : Bool := true
  annots : List Annotation := []
  errors : List ValidationError := []
  deriving Repr, Inhabited

namespace ObjAcc

@[inline] def mergeOutcome (acc : ObjAcc) (res : EvalOutcome) : ObjAcc :=
  if res.valid then
    { acc with annots := acc.annots ++ res.annotations }
  else
    { acc with valid := false, errors := acc.errors ++ res.errors }

@[inline] def addError (acc : ObjAcc) (err : ValidationError) : ObjAcc :=
  { acc with valid := false, errors := acc.errors ++ [err] }

@[inline] def addAnnots (acc : ObjAcc) (as : List Annotation) : ObjAcc :=
  { acc with annots := acc.annots ++ as }

end ObjAcc

abbrev EvalOracle := EvalCtx → Schema → Value → StepResult EvalOutcome
def OracleRefines (r1 r2 : EvalOracle) : Prop := ∀ c s v, StepRefines (r1 c s v) (r2 c s v)

def evalRefStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.core then .ok acc
  else match o.ref with
    | none => .ok acc
    | some refStr =>
      match reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
      | none => .err s!"unresolved $ref '{refStr}' from base '{ctx.baseUri}'"
      | some target => (recur (ctx.fromResolved target) target.schema v).map acc.mergeOutcome

def evalDynamicRefStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.core then .ok acc
  else match o.dynamicRef with
    | none => .ok acc
    | some drefStr =>
      match reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
      | none => .err s!"unresolved $dynamicRef '{drefStr}' from base '{ctx.baseUri}'"
      | some target => (recur (ctx.fromResolved target) target.schema v).map acc.mergeOutcome

def evalAllOfStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.allOf with
    | none => .ok acc
    | some subs =>
      (foldStepIdx (fun (ok, an, er) i sub =>
        (recur (ctx.enterSubschema reg ["allOf", toString i] sub) sub v).map fun res =>
          if res.valid then (ok, an ++ res.annotations, er)
          else (false, an, er ++ res.errors)) 0 (true, [], []) subs).map fun (okAll, aAll, eAll) =>
        if okAll then acc.addAnnots aAll
        else acc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "allOf", "instance failed allOf", eAll⟩

def evalAnyOfStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.anyOf with
    | none => .ok acc
    | some subs =>
      (foldStepIdx (fun (ok, an, er) i sub =>
        (recur (ctx.enterSubschema reg ["anyOf", toString i] sub) sub v).map fun res =>
          if res.valid then (true, an ++ res.annotations, er)
          else (ok, an, er ++ res.errors)) 0 (false, [], []) subs).map fun (anyOk, aAny, eAny) =>
        if anyOk then acc.addAnnots aAny
        else acc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "anyOf", "instance did not match any branch in anyOf", eAny⟩

def evalOneOfStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.oneOf with
    | none => .ok acc
    | some subs =>
      (foldStepIdx (fun (cnt, an, er) i sub =>
        (recur (ctx.enterSubschema reg ["oneOf", toString i] sub) sub v).map fun res =>
          if res.valid then (cnt + 1, an ++ res.annotations, er)
          else (cnt, an, er ++ res.errors)) 0 (0, [], []) subs).map fun (cnt, aOne, eOne) =>
        if cnt == 1 then acc.addAnnots aOne
        else acc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "oneOf",
          s!"expected exactly 1 matching branch in oneOf, got {cnt}", eOne⟩

def evalNotStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.«not» with
    | none => .ok acc
    | some notS =>
      (recur (ctx.enterSubschema reg ["not"] notS) notS v).map fun res =>
        if res.valid then
          acc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "not",
            "instance unexpectedly matched 'not' subschema", []⟩
        else acc

def evalIfThenElseStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.«if» with
    | none => .ok acc
    | some ifS =>
      (recur (ctx.enterSubschema reg ["if"] ifS) ifS v).bind fun ifRes =>
        if ifRes.valid then
          let acc1 := acc.addAnnots ifRes.annotations
          match o.«then» with
          | none => .ok acc1
          | some thenS =>
            (recur (ctx.enterSubschema reg ["then"] thenS) thenS v).map acc1.mergeOutcome
        else
          match o.«else» with
          | none => .ok acc
          | some elseS =>
            (recur (ctx.enterSubschema reg ["else"] elseS) elseS v).map acc.mergeOutcome

def evalDependentSchemasStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.dependentSchemas, v with
    | some depSchemas, .obj fs =>
      (foldStep (fun (ok, an, er) (prop, sub) =>
        if (Value.lookupField fs prop).isSome then
          (recur (ctx.enterSubschema reg ["dependentSchemas", prop] sub) sub v).map fun res =>
            if res.valid then (ok, an ++ res.annotations, er)
            else (false, an, er ++ res.errors)
        else .ok (ok, an, er)) (true, [], []) depSchemas).map fun (okDep, aDep, eDep) =>
        if okDep then acc.addAnnots aDep
        else { acc with valid := false, errors := acc.errors ++ eDep }
    | _, _ => .ok acc

def evalPrefixItemsStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.prefixItems, v with
    | some ps, .arr xs =>
      (foldStepIdx (fun (ok, mIdx, an, er) i sub =>
        match xs[i]? with
        | none => .ok (ok, mIdx, an, er)
        | some item =>
          let subCtx := (ctx.enterSubschema reg ["prefixItems", toString i] sub).withInstanceLoc
            (ctx.instanceLocation.pushIndex i)
          (recur subCtx sub item).map fun res =>
            if res.valid then (ok, some i, an ++ res.annotations, er)
            else (false, some i, an, er ++ res.errors)) 0 (true, none, [], []) ps).map
        fun (okPre, maxIdx?, aPre, ePre) =>
          if okPre then
            let acc1 := acc.addAnnots aPre
            match maxIdx? with
            | none => acc1
            | some maxIdx =>
              let annotVal : Value :=
                if ps.length ≥ xs.length then .bool true else .num (Decimal.ofNat maxIdx)
              acc1.addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "prefixItems", annotVal⟩]
          else
            { acc with valid := false, errors := acc.errors ++ ePre }
    | _, _ => .ok acc

def evalItemsStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.items, v with
    | some itemsS, .arr xs =>
      let startIdx := match o.prefixItems with | some ps => ps.length | none => 0
      (foldStepIdx (fun (ok, app, an, er) i item =>
        if i < startIdx then .ok (ok, app, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["items"] itemsS).withInstanceLoc
            (ctx.instanceLocation.pushIndex i)
          (recur subCtx itemsS item).map fun res =>
            if res.valid then (ok, true, an ++ res.annotations, er)
            else (false, true, an, er ++ res.errors)) 0 (true, false, [], []) xs).map
        fun (okIt, appliedAny, aIt, eIt) =>
          if okIt then
            let acc1 := acc.addAnnots aIt
            if appliedAny then acc1.addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "items", .bool true⟩]
            else acc1
          else
            { acc with valid := false, errors := acc.errors ++ eIt }
    | _, _ => .ok acc

def evalContainsStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.contains, v with
    | some contS, .arr xs =>
      (foldStepIdx (fun (idxs, an) i item =>
        let subCtx := (ctx.enterSubschema reg ["contains"] contS).withInstanceLoc
          (ctx.instanceLocation.pushIndex i)
        (recur subCtx contS item).map fun res =>
          if res.valid then (idxs ++ [i], an ++ res.annotations)
          else (idxs, an)) 0 ([], []) xs).map fun (matchedIdxs, aCont) =>
        let minC := if ctx.spec.vocabularies.validation then o.minContains.getD 1 else 1
        let maxC? := if ctx.spec.vocabularies.validation then o.maxContains else none
        let okMin := matchedIdxs.length ≥ minC
        let okMax := match maxC? with | none => true | some maxC => matchedIdxs.length ≤ maxC
        if okMin && okMax then
          let annotVal : Value := .arr (matchedIdxs.map fun i => .num (Decimal.ofNat i))
          (acc.addAnnots aCont).addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "contains", annotVal⟩]
        else
          acc.addError ⟨ctx.instanceLocation, ctx.schemaLocation, "contains",
            s!"contains matched {matchedIdxs.length} items (expected min={minC})", []⟩
    | _, _ => .ok acc

def evalPropertiesStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.properties, v with
    | some props, .obj fs =>
      (foldStep (fun (ok, ks, an, er) (k, sub) =>
        match Value.lookupField fs k with
        | none => .ok (ok, ks, an, er)
        | some val =>
          let subCtx := (ctx.enterSubschema reg ["properties", k] sub).withInstanceLoc
            (ctx.instanceLocation.push k)
          (recur subCtx sub val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors)) (true, [], [], []) props).map
        fun (okProp, matchedKeys, aProp, eProp) =>
          if okProp then
            (acc.addAnnots aProp).addAnnots
              [⟨ctx.instanceLocation, ctx.schemaLocation, "properties", .arr (matchedKeys.map .str)⟩]
          else
            { acc with valid := false, errors := acc.errors ++ eProp }
    | _, _ => .ok acc

def evalPatternPropertiesStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.patternProperties, v with
    | some patProps, .obj fs =>
      (foldStep (fun state (pat, sub) =>
        foldStep (fun (ok1, ks1, an1, er1) (k, val) =>
          if Regex.test pat k then
            let subCtx := (ctx.enterSubschema reg ["patternProperties", pat] sub).withInstanceLoc
              (ctx.instanceLocation.push k)
            (recur subCtx sub val).map fun res =>
              let ks2 := if ks1.contains k then ks1 else ks1 ++ [k]
              if res.valid then (ok1, ks2, an1 ++ res.annotations, er1)
              else (false, ks2, an1, er1 ++ res.errors)
          else .ok (ok1, ks1, an1, er1)) state fs) (true, [], [], []) patProps).map
        fun (okPat, matchedKeys, aPat, ePat) =>
          if okPat then
            (acc.addAnnots aPat).addAnnots
              [⟨ctx.instanceLocation, ctx.schemaLocation, "patternProperties", .arr (matchedKeys.map .str)⟩]
          else
            { acc with valid := false, errors := acc.errors ++ ePat }
    | _, _ => .ok acc

def evalAdditionalPropertiesStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.additionalProperties, v with
    | some addS, .obj fs =>
      let propList := o.properties.getD []
      let patList := o.patternProperties.getD []
      let isCovered (k : String) : Bool :=
        propList.any (fun (pk, _) => pk == k) ||
        patList.any (fun (pat, _) => Regex.test pat k)
      (foldStep (fun (ok, ks, an, er) (k, val) =>
        if isCovered k then .ok (ok, ks, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["additionalProperties"] addS).withInstanceLoc
            (ctx.instanceLocation.push k)
          (recur subCtx addS val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors)) (true, [], [], []) fs).map
        fun (okAdd, addKeys, aAdd, eAdd) =>
          if okAdd then
            (acc.addAnnots aAdd).addAnnots
              [⟨ctx.instanceLocation, ctx.schemaLocation, "additionalProperties", .arr (addKeys.map .str)⟩]
          else
            { acc with valid := false, errors := acc.errors ++ eAdd }
    | _, _ => .ok acc

def evalPropertyNamesStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.applicator then .ok acc
  else match o.propertyNames, v with
    | some pnS, .obj fs =>
      (foldStep (fun (ok, er) (k, _) =>
        (recur (ctx.enterSubschema reg ["propertyNames"] pnS) pnS (.str k)).map fun res =>
          if res.valid then (ok, er) else (false, er ++ res.errors)) (true, []) fs).map
        fun (okPn, ePn) =>
          if okPn then acc else { acc with valid := false, errors := acc.errors ++ ePn }
    | _, _ => .ok acc

def evalUnevaluatedItemsStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.unevaluated then .ok acc
  else match o.unevaluatedItems, v with
    | some uiS, .arr xs =>
      let priorAnnots := acc.annots
      (foldStepIdx (fun (ok, app, an, er) i item =>
        if Annotation.isItemEvaluatedAt priorAnnots ctx.instanceLocation i then
          .ok (ok, app, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["unevaluatedItems"] uiS).withInstanceLoc
            (ctx.instanceLocation.pushIndex i)
          (recur subCtx uiS item).map fun res =>
            if res.valid then (ok, true, an ++ res.annotations, er)
            else (false, true, an, er ++ res.errors)) 0 (true, false, [], []) xs).map
        fun (okUi, appliedAny, aUi, eUi) =>
          if okUi then
            let acc1 := acc.addAnnots aUi
            if appliedAny then
              acc1.addAnnots [⟨ctx.instanceLocation, ctx.schemaLocation, "unevaluatedItems", .bool true⟩]
            else acc1
          else
            { acc with valid := false, errors := acc.errors ++ eUi }
    | _, _ => .ok acc

def evalUnevaluatedPropertiesStep (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) (acc : ObjAcc) : StepResult ObjAcc :=
  if !ctx.spec.vocabularies.unevaluated then .ok acc
  else match o.unevaluatedProperties, v with
    | some upS, .obj fs =>
      let priorAnnots := acc.annots
      (foldStep (fun (ok, ks, an, er) (k, val) =>
        if Annotation.isPropEvaluatedAt priorAnnots ctx.instanceLocation k then
          .ok (ok, ks, an, er)
        else
          let subCtx := (ctx.enterSubschema reg ["unevaluatedProperties"] upS).withInstanceLoc
            (ctx.instanceLocation.push k)
          (recur subCtx upS val).map fun res =>
            if res.valid then (ok, ks ++ [k], an ++ res.annotations, er)
            else (false, ks ++ [k], an, er ++ res.errors)) (true, [], [], []) fs).map
        fun (okUp, evalKeys, aUp, eUp) =>
          if okUp then
            (acc.addAnnots aUp).addAnnots
              [⟨ctx.instanceLocation, ctx.schemaLocation, "unevaluatedProperties", .arr (evalKeys.map .str)⟩]
          else
            { acc with valid := false, errors := acc.errors ++ eUp }
    | _, _ => .ok acc

/-- Evaluate all keywords of a `SchemaObj` in specification order, returning accumulated `ObjAcc`. -/
def evalObjBody (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx)
    (o : SchemaObj) (v : Value) : StepResult ObjAcc :=
  let valErrs := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v
  let initAcc : ObjAcc := { valid := valErrs.isEmpty, annots := [], errors := valErrs }
  StepResult.bind (evalRefStep reg recur ctx o v initAcc) fun a1 =>
  StepResult.bind (evalDynamicRefStep reg recur ctx o v a1) fun a2 =>
  StepResult.bind (evalAllOfStep reg recur ctx o v a2) fun a3 =>
  StepResult.bind (evalAnyOfStep reg recur ctx o v a3) fun a4 =>
  StepResult.bind (evalOneOfStep reg recur ctx o v a4) fun a5 =>
  StepResult.bind (evalNotStep reg recur ctx o v a5) fun a6 =>
  StepResult.bind (evalIfThenElseStep reg recur ctx o v a6) fun a7 =>
  StepResult.bind (evalDependentSchemasStep reg recur ctx o v a7) fun a8 =>
  StepResult.bind (evalPrefixItemsStep reg recur ctx o v a8) fun a9 =>
  StepResult.bind (evalItemsStep reg recur ctx o v a9) fun a10 =>
  StepResult.bind (evalContainsStep reg recur ctx o v a10) fun a11 =>
  StepResult.bind (evalPropertiesStep reg recur ctx o v a11) fun a12 =>
  StepResult.bind (evalPatternPropertiesStep reg recur ctx o v a12) fun a13 =>
  StepResult.bind (evalAdditionalPropertiesStep reg recur ctx o v a13) fun a14 =>
  StepResult.bind (evalPropertyNamesStep reg recur ctx o v a14) fun a15 =>
  StepResult.bind (evalUnevaluatedItemsStep reg recur ctx o v a15) fun a16 =>
  evalUnevaluatedPropertiesStep reg recur ctx o v a16

/--
Single-node normative JSON Schema evaluation operator.
Finalize step enforces JSON Schema Core §7.7.1.1: if `valid = false`, ALL annotations are dropped.
-/
def evalNode (reg : Registry) (recur : EvalOracle) (ctx : EvalCtx) (s : Schema) (v : Value) :
    StepResult EvalOutcome :=
  match s with
  | .bool true => .ok (EvalOutcome.pass [])
  | .bool false =>
    .ok (EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "$schema",
      "false schema rejects all instances", []⟩])
  | .obj o =>
    (evalObjBody reg recur ctx o v).map fun acc =>
      if acc.valid then
        EvalOutcome.pass (acc.annots ++ collectDirectAnnotations ctx o v)
      else
        EvalOutcome.fail acc.errors

/-- Step-indexed evaluation iterating `evalNode` up to `fuel` levels. -/
def evalFuel (reg : Registry) : Nat → EvalCtx → Schema → Value → StepResult EvalOutcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, ctx, s, v => evalNode reg (evalFuel reg fuel) ctx s v

/-- Declarative big-step JSON Schema evaluation relation (`EvaluatesTo`). -/
def EvaluatesTo (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome) : Prop :=
  ∃ fuel : Nat, evalFuel reg fuel ctx s v = .ok out

/-- Declarative JSON Schema validity predicate (`Validates`). -/
def Validates (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value) : Prop :=
  ∃ out : EvalOutcome, EvaluatesTo reg ctx s v out ∧ out.valid = true

/-- Validity predicate for a closed (self-contained) schema under a `Specification`. -/
def ValidatesClosed (spec : Specification) (s : Schema) (v : Value) : Prop :=
  Validates Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v

/-! ### 5. Per-Step Monotonicity & Core Meta-Theorems -/

theorem evalRefStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalRefStep reg r1 ctx o v acc) (evalRefStep reg r2 ctx o v acc) := by
  unfold evalRefStep; split
  · rfl
  · cases o.ref with
    | none => rfl
    | some refStr =>
      dsimp only
      cases reg.resolveRef ctx.dynamicScope ctx.spec.dialect refStr with
      | none => rfl
      | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalDynamicRefStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalDynamicRefStep reg r1 ctx o v acc) (evalDynamicRefStep reg r2 ctx o v acc) := by
  unfold evalDynamicRefStep; split
  · rfl
  · cases o.dynamicRef with
    | none => rfl
    | some drefStr =>
      dsimp only
      cases reg.resolveDynamicRef ctx.dynamicScope ctx.spec.dialect drefStr with
      | none => rfl
      | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalAllOfStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalAllOfStep reg r1 ctx o v acc) (evalAllOfStep reg r2 ctx o v acc) := by
  unfold evalAllOfStep; split
  · rfl
  · cases o.allOf with
    | none => rfl
    | some subs =>
      exact stepRefines_map _ (foldStepIdx_mono (fun _ _ _ => stepRefines_map _ (hr _ _ _)) subs 0 _)

theorem evalAnyOfStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalAnyOfStep reg r1 ctx o v acc) (evalAnyOfStep reg r2 ctx o v acc) := by
  unfold evalAnyOfStep; split
  · rfl
  · cases o.anyOf with
    | none => rfl
    | some subs =>
      exact stepRefines_map _ (foldStepIdx_mono (fun _ _ _ => stepRefines_map _ (hr _ _ _)) subs 0 _)

theorem evalOneOfStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalOneOfStep reg r1 ctx o v acc) (evalOneOfStep reg r2 ctx o v acc) := by
  unfold evalOneOfStep; split
  · rfl
  · cases o.oneOf with
    | none => rfl
    | some subs =>
      exact stepRefines_map _ (foldStepIdx_mono (fun _ _ _ => stepRefines_map _ (hr _ _ _)) subs 0 _)

theorem evalNotStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalNotStep reg r1 ctx o v acc) (evalNotStep reg r2 ctx o v acc) := by
  unfold evalNotStep; split
  · rfl
  · cases o.«not» with
    | none => rfl
    | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalIfThenElseStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalIfThenElseStep reg r1 ctx o v acc) (evalIfThenElseStep reg r2 ctx o v acc) := by
  unfold evalIfThenElseStep; split
  · rfl
  · cases o.«if» with
    | none => rfl
    | some _ =>
      refine stepRefines_bind (hr _ _ _) fun ifRes => ?_
      split
      · cases o.«then» with | none => rfl | some _ => exact stepRefines_map _ (hr _ _ _)
      · cases o.«else» with | none => rfl | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalDependentSchemasStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalDependentSchemasStep reg r1 ctx o v acc) (evalDependentSchemasStep reg r2 ctx o v acc) := by
  unfold evalDependentSchemasStep; split
  · rfl
  · cases o.dependentSchemas <;> cases v <;> try rfl
    rename_i deps fs
    refine stepRefines_map _ (foldStep_mono (fun ⟨ok, an, er⟩ ⟨prop, sub⟩ => ?_) deps _)
    by_cases h : (Value.lookupField fs prop).isSome = true
    · simp only [h, ↓reduceIte]; exact stepRefines_map _ (hr _ _ _)
    · simp only [h]; rfl

theorem evalPrefixItemsStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalPrefixItemsStep reg r1 ctx o v acc) (evalPrefixItemsStep reg r2 ctx o v acc) := by
  unfold evalPrefixItemsStep; split
  · rfl
  · cases o.prefixItems <;> cases v <;> try rfl
    rename_i ps xs
    refine stepRefines_map _ (foldStepIdx_mono (fun ⟨ok, mIdx, an, er⟩ i sub => ?_) ps 0 _)
    cases xs[i]? with
    | none => rfl
    | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalItemsStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalItemsStep reg r1 ctx o v acc) (evalItemsStep reg r2 ctx o v acc) := by
  unfold evalItemsStep; split
  · rfl
  · cases o.items <;> cases v <;> try rfl
    rename_i itemsS xs
    refine stepRefines_map _ (foldStepIdx_mono (fun ⟨ok, app, an, er⟩ i item => ?_) xs 0 _)
    dsimp only
    by_cases h : i < (match o.prefixItems with | some ps => ps.length | none => 0)
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; exact stepRefines_map _ (hr _ _ _)

theorem evalContainsStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalContainsStep reg r1 ctx o v acc) (evalContainsStep reg r2 ctx o v acc) := by
  unfold evalContainsStep; split
  · rfl
  · cases o.contains <;> cases v <;> try rfl
    rename_i contS xs
    exact stepRefines_map _ (foldStepIdx_mono (fun _ _ _ => stepRefines_map _ (hr _ _ _)) xs 0 _)

theorem evalPropertiesStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalPropertiesStep reg r1 ctx o v acc) (evalPropertiesStep reg r2 ctx o v acc) := by
  unfold evalPropertiesStep; split
  · rfl
  · cases o.properties <;> cases v <;> try rfl
    rename_i props fs
    refine stepRefines_map _ (foldStep_mono (fun ⟨ok, ks, an, er⟩ ⟨k, sub⟩ => ?_) props _)
    dsimp only
    cases Value.lookupField fs k with
    | none => rfl
    | some _ => exact stepRefines_map _ (hr _ _ _)

theorem evalPatternPropertiesStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalPatternPropertiesStep reg r1 ctx o v acc) (evalPatternPropertiesStep reg r2 ctx o v acc) := by
  unfold evalPatternPropertiesStep; split
  · rfl
  · cases o.patternProperties <;> cases v <;> try rfl
    rename_i patProps fs
    refine stepRefines_map _ (foldStep_mono (fun st ⟨pat, sub⟩ => ?_) patProps _)
    refine foldStep_mono (fun ⟨ok1, ks1, an1, er1⟩ ⟨k, val⟩ => ?_) fs st
    dsimp only
    by_cases h : Regex.test pat k = true
    · simp only [h, ↓reduceIte]; exact stepRefines_map _ (hr _ _ _)
    · simp only [h]; rfl

theorem evalAdditionalPropertiesStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalAdditionalPropertiesStep reg r1 ctx o v acc) (evalAdditionalPropertiesStep reg r2 ctx o v acc) := by
  unfold evalAdditionalPropertiesStep; split
  · rfl
  · cases o.additionalProperties <;> cases v <;> try rfl
    rename_i addS fs
    refine stepRefines_map _ (foldStep_mono (fun ⟨ok, ks, an, er⟩ ⟨k, val⟩ => ?_) fs _)
    dsimp only
    split
    · rfl
    · exact stepRefines_map _ (hr _ _ _)

theorem evalPropertyNamesStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalPropertyNamesStep reg r1 ctx o v acc) (evalPropertyNamesStep reg r2 ctx o v acc) := by
  unfold evalPropertyNamesStep; split
  · rfl
  · cases o.propertyNames <;> cases v <;> try rfl
    rename_i pnS fs
    exact stepRefines_map _ (foldStep_mono (fun _ _ => stepRefines_map _ (hr _ _ _)) fs _)

theorem evalUnevaluatedItemsStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalUnevaluatedItemsStep reg r1 ctx o v acc) (evalUnevaluatedItemsStep reg r2 ctx o v acc) := by
  unfold evalUnevaluatedItemsStep; split
  · rfl
  · cases o.unevaluatedItems <;> cases v <;> try rfl
    rename_i uiS xs
    refine stepRefines_map _ (foldStepIdx_mono (fun ⟨ok, app, an, er⟩ i item => ?_) xs 0 _)
    dsimp only
    by_cases h : Annotation.isItemEvaluatedAt acc.annots ctx.instanceLocation i = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h]; exact stepRefines_map _ (hr _ _ _)

theorem evalUnevaluatedPropertiesStep_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (o : SchemaObj) (v : Value) (acc : ObjAcc) :
    StepRefines (evalUnevaluatedPropertiesStep reg r1 ctx o v acc) (evalUnevaluatedPropertiesStep reg r2 ctx o v acc) := by
  unfold evalUnevaluatedPropertiesStep; split
  · rfl
  · cases o.unevaluatedProperties <;> cases v <;> try rfl
    rename_i upS fs
    refine stepRefines_map _ (foldStep_mono (fun ⟨ok, ks, an, er⟩ ⟨k, val⟩ => ?_) fs _)
    dsimp only
    by_cases h : Annotation.isPropEvaluatedAt acc.annots ctx.instanceLocation k = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h]; exact stepRefines_map _ (hr _ _ _)

/-- Monotonicity of `evalNode`: improving the recursive oracle preserves all non-`outOfFuel` results. -/
theorem evalNode_mono (reg : Registry) {r1 r2 : EvalOracle} (hr : OracleRefines r1 r2)
    (ctx : EvalCtx) (s : Schema) (v : Value) :
    StepRefines (evalNode reg r1 ctx s v) (evalNode reg r2 ctx s v) := by
  cases s with
  | bool b => cases b <;> rfl
  | obj o =>
    unfold evalNode evalObjBody
    apply stepRefines_map
    apply stepRefines_bind (evalRefStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalDynamicRefStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalAllOfStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalAnyOfStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalOneOfStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalNotStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalIfThenElseStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalDependentSchemasStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalPrefixItemsStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalItemsStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalContainsStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalPropertiesStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalPatternPropertiesStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalAdditionalPropertiesStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalPropertyNamesStep_mono reg hr ctx o v _); intro _
    apply stepRefines_bind (evalUnevaluatedItemsStep_mono reg hr ctx o v _); intro _
    exact evalUnevaluatedPropertiesStep_mono reg hr ctx o v _

theorem evalFuel_mono_step (reg : Registry) (n : Nat) (ctx : EvalCtx) (s : Schema) (v : Value) :
    StepRefines (evalFuel reg n ctx s v) (evalFuel reg (n + 1) ctx s v) := by
  induction n generalizing ctx s v with
  | zero => trivial
  | succ k ih => exact evalNode_mono reg ih ctx s v

theorem evalFuel_mono (reg : Registry) {n m : Nat} (hle : n ≤ m)
    (ctx : EvalCtx) (s : Schema) (v : Value) :
    StepRefines (evalFuel reg n ctx s v) (evalFuel reg m ctx s v) := by
  induction hle with
  | refl => exact stepRefines_refl _
  | @step k _ ih => exact stepRefines_trans ih (evalFuel_mono_step reg k ctx s v)

/-- **Determinism Theorem**: JSON Schema evaluation is completely deterministic. -/
theorem evaluatesTo_det {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out1 out2 : EvalOutcome}
    (h1 : EvaluatesTo reg ctx s v out1) (h2 : EvaluatesTo reg ctx s v out2) :
    out1 = out2 := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  have hm1 := evalFuel_mono reg (Nat.le_max_left n1 n2) ctx s v
  have hm2 := evalFuel_mono reg (Nat.le_max_right n1 n2) ctx s v
  rw [hn1] at hm1
  rw [hn2] at hm2
  simp only [StepRefines] at hm1 hm2
  rw [hm1] at hm2
  exact StepResult.ok.inj hm2

/-- **Annotation Soundness Theorem** (Core §7.7.1.1):
An invalid evaluation NEVER emits annotations (all annotations from failed evaluations are dropped). -/
theorem evalNode_invalid_no_annots (reg : Registry) (recur : EvalOracle)
    (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome)
    (h : evalNode reg recur ctx s v = .ok out) (hinv : out.valid = false) :
    out.annotations = [] := by
  cases s with
  | bool b =>
    cases b
    · simp only [evalNode] at h; cases h; rfl
    · simp only [evalNode] at h; cases h; simp [EvalOutcome.pass] at hinv
  | obj o =>
    unfold evalNode at h
    cases hb : evalObjBody reg recur ctx o v with
    | outOfFuel => simp [hb, StepResult.map] at h
    | err _ => simp [hb, StepResult.map] at h
    | ok acc =>
      simp only [hb, StepResult.map] at h
      cases hval : acc.valid with
      | true =>
        simp only [hval, ↓reduceIte] at h
        cases h
        simp [EvalOutcome.pass] at hinv
      | false =>
        simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        rfl

theorem evaluatesTo_invalid_no_annots {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome}
    (h : EvaluatesTo reg ctx s v out) (hinv : out.valid = false) :
    out.annotations = [] := by
  rcases h with ⟨fuel, hfuel⟩
  cases fuel with
  | zero => simp [evalFuel] at hfuel
  | succ k => exact evalNode_invalid_no_annots reg (evalFuel reg k) ctx s v out hfuel hinv

/-- **Error Soundness Theorem** (dual of `evaluatesTo_invalid_no_annots`):
A valid evaluation NEVER emits validation errors. -/
theorem evalNode_valid_no_errors (reg : Registry) (recur : EvalOracle)
    (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome)
    (h : evalNode reg recur ctx s v = .ok out) (hval : out.valid = true) :
    out.errors = [] := by
  cases s with
  | bool b =>
    cases b
    · simp only [evalNode] at h; cases h; simp [EvalOutcome.fail] at hval
    · simp only [evalNode] at h; cases h; rfl
  | obj o =>
    unfold evalNode at h
    cases hb : evalObjBody reg recur ctx o v with
    | outOfFuel => simp [hb, StepResult.map] at h
    | err _ => simp [hb, StepResult.map] at h
    | ok acc =>
      simp only [hb, StepResult.map] at h
      cases hok : acc.valid with
      | true =>
        simp only [hok, ↓reduceIte] at h
        cases h; rfl
      | false =>
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        cases h; simp [EvalOutcome.fail] at hval

theorem evaluatesTo_valid_no_errors {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome}
    (h : EvaluatesTo reg ctx s v out) (hval : out.valid = true) :
    out.errors = [] := by
  rcases h with ⟨fuel, hfuel⟩
  cases fuel with
  | zero => simp [evalFuel] at hfuel
  | succ k => exact evalNode_valid_no_errors reg (evalFuel reg k) ctx s v out hfuel hval

private def ObjAccErrComplete (acc : ObjAcc) : Prop :=
  acc.valid = false → acc.errors ≠ []

private theorem objAccErrComplete_addAnnots {acc : ObjAcc} (h : ObjAccErrComplete acc)
    (an : List Annotation) : ObjAccErrComplete (acc.addAnnots an) := h

private theorem objAccErrComplete_addError (acc : ObjAcc) (e : ValidationError) :
    ObjAccErrComplete (acc.addError e) := by
  intro _ hnil
  simp [ObjAcc.addError] at hnil

private theorem objAccErrComplete_mergeOutcome {acc : ObjAcc} {res : EvalOutcome}
    (hacc : ObjAccErrComplete acc) (hres : res.valid = false → res.errors ≠ []) :
    ObjAccErrComplete (acc.mergeOutcome res) := by
  unfold ObjAcc.mergeOutcome
  cases hv : res.valid with
  | true => simp; exact hacc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro _ hnil
    have ⟨_, h2⟩ := List.append_eq_nil_iff.mp hnil
    exact hres hv h2

private theorem foldStep_inv {α β : Type} (P : α → Prop) (f : α → β → StepResult α)
    (hstep : ∀ a b a', P a → f a b = .ok a' → P a') :
    ∀ (xs : List β) (a a' : α), P a → foldStep f a xs = .ok a' → P a' := by
  intro xs
  induction xs with
  | nil => intro a a' ha h; cases h; exact ha
  | cons x rest ih =>
    intro a a' ha h
    simp only [foldStep] at h
    cases hf : f a x with
    | outOfFuel => simp [hf, StepResult.bind] at h
    | err _ => simp [hf, StepResult.bind] at h
    | ok mid =>
      simp only [hf, StepResult.bind] at h
      exact ih mid a' (hstep a x mid ha hf) h

private theorem foldStepIdx_inv {α β : Type} (P : α → Prop) (f : α → Nat → β → StepResult α)
    (hstep : ∀ a i b a', P a → f a i b = .ok a' → P a') :
    ∀ (xs : List β) (idx : Nat) (a a' : α), P a → foldStepIdx f idx a xs = .ok a' → P a' := by
  intro xs
  induction xs with
  | nil => intro idx a a' ha h; cases h; exact ha
  | cons x rest ih =>
    intro idx a a' ha h
    simp only [foldStepIdx] at h
    cases hf : f a idx x with
    | outOfFuel => simp [hf, StepResult.bind] at h
    | err _ => simp [hf, StepResult.bind] at h
    | ok mid =>
      simp only [hf, StepResult.bind] at h
      exact ih (idx + 1) mid a' (hstep a idx x mid ha hf) h

private theorem stepResult_bind_ok_elim {α β : Type} {r : StepResult α} {f : α → StepResult β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem stepResult_map_ok_elim {α β : Type} {r : StepResult α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp only [StepResult.map, StepResult.ok.injEq] at h; exact ⟨a, rfl, h⟩
  | err _ => cases h
  | outOfFuel => cases h

private theorem evalNode_invalid_nonempty_errors (reg : Registry) (recur : EvalOracle)
    (hrec : ∀ c s v out, recur c s v = .ok out → out.valid = false → out.errors ≠ [])
    (ctx : EvalCtx) (s : Schema) (v : Value) (out : EvalOutcome)
    (h : evalNode reg recur ctx s v = .ok out) (hinv : out.valid = false) :
    out.errors ≠ [] := by
  cases s with
  | bool b =>
    cases b with
    | true => simp only [evalNode] at h; cases h; simp [EvalOutcome.pass] at hinv
    | false => simp only [evalNode] at h; cases h; simp [EvalOutcome.fail]
  | obj o =>
    unfold evalNode at h
    rcases stepResult_map_ok_elim h with ⟨acc, hbody, hout⟩
    have hfin : ObjAccErrComplete acc → out.errors ≠ [] := by
      intro hacc
      cases hv : acc.valid with
      | true => rw [hv] at hout; simp only [↓reduceIte] at hout; subst hout; simp [EvalOutcome.pass] at hinv
      | false => rw [hv] at hout; simp only [Bool.false_eq_true, ↓reduceIte] at hout; subst hout; exact hacc hv
    apply hfin
    unfold evalObjBody at hbody
    have h0 : ObjAccErrComplete {
        valid := (collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v).isEmpty
        annots := []
        errors := collectValidationErrors ctx.instanceLocation ctx.schemaLocation ctx.spec.vocabularies o v } := by
      intro hf hnil
      dsimp only at hf hnil
      rw [hnil] at hf
      cases hf
    rcases stepResult_bind_ok_elim hbody with ⟨a1, hs1, hbody⟩
    have h1 : ObjAccErrComplete a1 := by
      unfold evalRefStep at hs1
      split at hs1
      · cases hs1; exact h0
      · split at hs1
        · cases hs1; exact h0
        · split at hs1
          · cases hs1
          · rcases stepResult_map_ok_elim hs1 with ⟨r, hr, rfl⟩
            exact objAccErrComplete_mergeOutcome h0 (hrec _ _ _ r hr)
    rcases stepResult_bind_ok_elim hbody with ⟨a2, hs2, hbody⟩
    have h2 : ObjAccErrComplete a2 := by
      unfold evalDynamicRefStep at hs2
      split at hs2
      · cases hs2; exact h1
      · split at hs2
        · cases hs2; exact h1
        · split at hs2
          · cases hs2
          · rcases stepResult_map_ok_elim hs2 with ⟨r, hr, rfl⟩
            exact objAccErrComplete_mergeOutcome h1 (hrec _ _ _ r hr)
    rcases stepResult_bind_ok_elim hbody with ⟨a3, hs3, hbody⟩
    have h3 : ObjAccErrComplete a3 := by
      unfold evalAllOfStep at hs3
      split at hs3
      · cases hs3; exact h2
      · split at hs3
        · cases hs3; exact h2
        · rcases stepResult_map_ok_elim hs3 with ⟨⟨ok, an, er⟩, _, rfl⟩
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact objAccErrComplete_addError _ _
          · exact objAccErrComplete_addAnnots h2 _
    rcases stepResult_bind_ok_elim hbody with ⟨a4, hs4, hbody⟩
    have h4 : ObjAccErrComplete a4 := by
      unfold evalAnyOfStep at hs4
      split at hs4
      · cases hs4; exact h3
      · split at hs4
        · cases hs4; exact h3
        · rcases stepResult_map_ok_elim hs4 with ⟨⟨ok, an, er⟩, _, rfl⟩
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact objAccErrComplete_addError _ _
          · exact objAccErrComplete_addAnnots h3 _
    rcases stepResult_bind_ok_elim hbody with ⟨a5, hs5, hbody⟩
    have h5 : ObjAccErrComplete a5 := by
      unfold evalOneOfStep at hs5
      split at hs5
      · cases hs5; exact h4
      · split at hs5
        · cases hs5; exact h4
        · rcases stepResult_map_ok_elim hs5 with ⟨⟨cnt, an, er⟩, _, rfl⟩
          dsimp only
          split
          · exact objAccErrComplete_addAnnots h4 _
          · exact objAccErrComplete_addError _ _
    rcases stepResult_bind_ok_elim hbody with ⟨a6, hs6, hbody⟩
    have h6 : ObjAccErrComplete a6 := by
      unfold evalNotStep at hs6
      split at hs6
      · cases hs6; exact h5
      · split at hs6
        · cases hs6; exact h5
        · rcases stepResult_map_ok_elim hs6 with ⟨r, _, rfl⟩
          cases r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact h5
          · exact objAccErrComplete_addError _ _
    rcases stepResult_bind_ok_elim hbody with ⟨a7, hs7, hbody⟩
    have h7 : ObjAccErrComplete a7 := by
      unfold evalIfThenElseStep at hs7
      split at hs7
      · cases hs7; exact h6
      · split at hs7
        · cases hs7; exact h6
        · rcases stepResult_bind_ok_elim hs7 with ⟨ifRes, _, hbr⟩
          dsimp only at hbr
          cases hifv : ifRes.valid with
          | true =>
            rw [hifv] at hbr
            simp only [↓reduceIte] at hbr
            cases hth : o.«then» with
            | none => rw [hth] at hbr; cases hbr; exact objAccErrComplete_addAnnots h6 _
            | some thenS =>
              rw [hth] at hbr
              rcases stepResult_map_ok_elim hbr with ⟨r, hr, rfl⟩
              exact objAccErrComplete_mergeOutcome (objAccErrComplete_addAnnots h6 _) (hrec _ _ _ r hr)
          | false =>
            rw [hifv] at hbr
            simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            cases hel : o.«else» with
            | none => rw [hel] at hbr; cases hbr; exact h6
            | some elseS =>
              rw [hel] at hbr
              rcases stepResult_map_ok_elim hbr with ⟨r, hr, rfl⟩
              exact objAccErrComplete_mergeOutcome h6 (hrec _ _ _ r hr)
    rcases stepResult_bind_ok_elim hbody with ⟨a8, hs8, hbody⟩
    have h8 : ObjAccErrComplete a8 := by
      unfold evalDependentSchemasStep at hs8
      split at hs8
      · cases hs8; exact h7
      · split at hs8
        · rcases stepResult_map_ok_elim hs8 with ⟨⟨ok, an, er⟩, hfold, rfl⟩
          have hinv8 := foldStep_inv (fun st : Bool × List Annotation × List ValidationError => st.1 = false → st.2.2 ≠ [])
            _ (fun ⟨ok0, an0, er0⟩ ⟨prop, sub⟩ st' hp hst => by
              dsimp only at hst
              split at hst
              · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp
              · cases hst; exact hp) _ (true, [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv8 rfl (List.append_eq_nil_iff.mp hnil).2
          · exact objAccErrComplete_addAnnots h7 _
        · cases hs8; exact h7
    rcases stepResult_bind_ok_elim hbody with ⟨a9, hs9, hbody⟩
    have h9 : ObjAccErrComplete a9 := by
      unfold evalPrefixItemsStep at hs9
      split at hs9
      · cases hs9; exact h8
      · split at hs9
        · rcases stepResult_map_ok_elim hs9 with ⟨⟨ok, mIdx, an, er⟩, hfold, rfl⟩
          have hinv9 := foldStepIdx_inv
            (fun st : Bool × Option Nat × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun ⟨ok0, m0, an0, er0⟩ i sub st' hp hst => by
              dsimp only at hst
              split at hst
              · cases hst; exact hp
              · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp) _ 0 (true, none, [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv9 rfl (List.append_eq_nil_iff.mp hnil).2
          · cases mIdx <;> exact h8
        · cases hs9; exact h8
    rcases stepResult_bind_ok_elim hbody with ⟨a10, hs10, hbody⟩
    have h10 : ObjAccErrComplete a10 := by
      unfold evalItemsStep at hs10
      split at hs10
      · cases hs10; exact h9
      · split at hs10
        · rcases stepResult_map_ok_elim hs10 with ⟨⟨ok, app, an, er⟩, hfold, rfl⟩
          have hinv10 := foldStepIdx_inv
            (fun st : Bool × Bool × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun ⟨ok0, app0, an0, er0⟩ i item st' hp hst => by
              dsimp only at hst
              by_cases hlt : i < (match o.prefixItems with | some ps => ps.length | none => 0)
              · simp only [hlt, ↓reduceIte] at hst; cases hst; exact hp
              · simp only [hlt, ↓reduceIte] at hst
                rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp) _ 0 (true, false, [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv10 rfl (List.append_eq_nil_iff.mp hnil).2
          · cases app <;> exact h9
        · cases hs10; exact h9
    rcases stepResult_bind_ok_elim hbody with ⟨a11, hs11, hbody⟩
    have h11 : ObjAccErrComplete a11 := by
      unfold evalContainsStep at hs11
      split at hs11
      · cases hs11; exact h10
      · split at hs11
        · rcases stepResult_map_ok_elim hs11 with ⟨⟨idxs, an⟩, _, rfl⟩
          dsimp only
          generalize (if ctx.spec.vocabularies.validation = true then o.minContains.getD 1 else 1) = minC
          generalize (if ctx.spec.vocabularies.validation = true then o.maxContains else none) = maxC?
          cases maxC? <;> (dsimp only; split)
          · exact h10
          · exact objAccErrComplete_addError _ _
          · exact h10
          · exact objAccErrComplete_addError _ _
        · cases hs11; exact h10
    rcases stepResult_bind_ok_elim hbody with ⟨a12, hs12, hbody⟩
    have h12 : ObjAccErrComplete a12 := by
      unfold evalPropertiesStep at hs12
      split at hs12
      · cases hs12; exact h11
      · split at hs12
        · rcases stepResult_map_ok_elim hs12 with ⟨⟨ok, ks, an, er⟩, hfold, rfl⟩
          have hinv12 := foldStep_inv
            (fun st : Bool × List String × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun ⟨ok0, ks0, an0, er0⟩ ⟨k, sub⟩ st' hp hst => by
              dsimp only at hst
              split at hst
              · cases hst; exact hp
              · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp) _ (true, [], [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv12 rfl (List.append_eq_nil_iff.mp hnil).2
          · exact objAccErrComplete_addAnnots (objAccErrComplete_addAnnots h11 _) _
        · cases hs12; exact h11
    rcases stepResult_bind_ok_elim hbody with ⟨a13, hs13, hbody⟩
    have h13 : ObjAccErrComplete a13 := by
      unfold evalPatternPropertiesStep at hs13
      split at hs13
      · cases hs13; exact h12
      · split at hs13
        · rcases stepResult_map_ok_elim hs13 with ⟨⟨ok, ks, an, er⟩, hfold, rfl⟩
          have hinv13 := foldStep_inv
            (fun st : Bool × List String × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun st0 ⟨pat, sub⟩ st1 hp hst =>
              foldStep_inv
                (fun st : Bool × List String × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
                _ (fun ⟨ok0, ks0, an0, er0⟩ ⟨k, val⟩ st' hp' hst' => by
                  dsimp only at hst'
                  split at hst'
                  · rcases stepResult_map_ok_elim hst' with ⟨r, hr, rfl⟩
                    cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                    · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                    · exact hp'
                  · cases hst'; exact hp') _ st0 st1 hp hst)
            _ (true, [], [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv13 rfl (List.append_eq_nil_iff.mp hnil).2
          · exact objAccErrComplete_addAnnots (objAccErrComplete_addAnnots h12 _) _
        · cases hs13; exact h12
    rcases stepResult_bind_ok_elim hbody with ⟨a14, hs14, hbody⟩
    have h14 : ObjAccErrComplete a14 := by
      unfold evalAdditionalPropertiesStep at hs14
      split at hs14
      · cases hs14; exact h13
      · split at hs14
        · rcases stepResult_map_ok_elim hs14 with ⟨⟨ok, ks, an, er⟩, hfold, rfl⟩
          have hinv14 := foldStep_inv
            (fun st : Bool × List String × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun ⟨ok0, ks0, an0, er0⟩ ⟨k, val⟩ st' hp hst => by
              dsimp only at hst
              split at hst
              · cases hst; exact hp
              · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp) _ (true, [], [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv14 rfl (List.append_eq_nil_iff.mp hnil).2
          · exact objAccErrComplete_addAnnots (objAccErrComplete_addAnnots h13 _) _
        · cases hs14; exact h13
    rcases stepResult_bind_ok_elim hbody with ⟨a15, hs15, hbody⟩
    have h15 : ObjAccErrComplete a15 := by
      unfold evalPropertyNamesStep at hs15
      split at hs15
      · cases hs15; exact h14
      · split at hs15
        · rcases stepResult_map_ok_elim hs15 with ⟨⟨ok, er⟩, hfold, rfl⟩
          have hinv15 := foldStep_inv
            (fun st : Bool × List ValidationError => st.1 = false → st.2 ≠ [])
            _ (fun ⟨ok0, er0⟩ ⟨k, _⟩ st' hp hst => by
              dsimp only at hst
              rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
              cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
              · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
              · exact hp) _ (true, []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv15 rfl (List.append_eq_nil_iff.mp hnil).2
          · exact h14
        · cases hs15; exact h14
    rcases stepResult_bind_ok_elim hbody with ⟨a16, hs16, hbody⟩
    have h16 : ObjAccErrComplete a16 := by
      unfold evalUnevaluatedItemsStep at hs16
      split at hs16
      · cases hs16; exact h15
      · split at hs16
        · rcases stepResult_map_ok_elim hs16 with ⟨⟨ok, app, an, er⟩, hfold, rfl⟩
          have hinv16 := foldStepIdx_inv
            (fun st : Bool × Bool × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
            _ (fun ⟨ok0, app0, an0, er0⟩ i item st' hp hst => by
              dsimp only at hst
              split at hst
              · cases hst; exact hp
              · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
                cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
                · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
                · exact hp) _ 0 (true, false, [], []) _ (fun h => by cases h) hfold
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          · intro _ hnil; exact hinv16 rfl (List.append_eq_nil_iff.mp hnil).2
          · cases app <;> exact h15
        · cases hs16; exact h15
    unfold evalUnevaluatedPropertiesStep at hbody
    split at hbody
    · cases hbody; exact h16
    · split at hbody
      · rcases stepResult_map_ok_elim hbody with ⟨⟨ok, ks, an, er⟩, hfold, rfl⟩
        have hinv17 := foldStep_inv
          (fun st : Bool × List String × List Annotation × List ValidationError => st.1 = false → st.2.2.2 ≠ [])
          _ (fun ⟨ok0, ks0, an0, er0⟩ ⟨k, val⟩ st' hp hst => by
            dsimp only at hst
            split at hst
            · cases hst; exact hp
            · rcases stepResult_map_ok_elim hst with ⟨r, hr, rfl⟩
              cases hrv : r.valid <;> simp only [↓reduceIte, Bool.false_eq_true]
              · intro _ hnil; exact hrec _ _ _ r hr hrv (List.append_eq_nil_iff.mp hnil).2
              · exact hp) _ (true, [], [], []) _ (fun h => by cases h) hfold
        cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
        · intro _ hnil; exact hinv17 rfl (List.append_eq_nil_iff.mp hnil).2
        · exact objAccErrComplete_addAnnots (objAccErrComplete_addAnnots h16 _) _
      · cases hbody; exact h16

/-- **Error Completeness Theorem** (converse of `evaluatesTo_valid_no_errors`):
an invalid JSON Schema evaluation ALWAYS emits at least one structured `ValidationError`. -/
theorem evaluatesTo_invalid_nonempty_errors {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome}
    (h : EvaluatesTo reg ctx s v out) (hinv : out.valid = false) :
    out.errors ≠ [] := by
  rcases h with ⟨fuel, hfuel⟩
  induction fuel generalizing ctx s v out with
  | zero => simp [evalFuel] at hfuel
  | succ k ih =>
    exact evalNode_invalid_nonempty_errors reg (evalFuel reg k)
      (fun c' s' v' o' ho' hi' => ih hi' ho') ctx s v out hfuel hinv

/-- **Combined Error Soundness & Completeness**: an evaluation outcome is valid iff its error list
is empty. -/
theorem evaluatesTo_errors_isEmpty_iff_valid {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome} (h : EvaluatesTo reg ctx s v out) :
    out.errors.isEmpty = true ↔ out.valid = true := by
  cases hv : out.valid with
  | true =>
    have hnil := evaluatesTo_valid_no_errors h hv
    simp [hnil]
  | false =>
    have hne := evaluatesTo_invalid_nonempty_errors h hv
    cases herr : out.errors with
    | nil => exact absurd herr hne
    | cons _ _ => simp

theorem evaluatesTo_valid_iff_validates {reg : Registry} {ctx : EvalCtx} {s : Schema} {v : Value}
    {out : EvalOutcome} (h : EvaluatesTo reg ctx s v out) :
    out.valid = true ↔ Validates reg ctx s v := by
  constructor
  · intro hv; exact ⟨out, h, hv⟩
  · rintro ⟨out', h', hv⟩
    have heq := evaluatesTo_det h h'
    rw [heq]; exact hv

theorem validates_bool_true (reg : Registry) (ctx : EvalCtx) (v : Value) :
    Validates reg ctx (.bool true) v :=
  ⟨EvalOutcome.pass [], ⟨1, rfl⟩, rfl⟩

theorem not_validates_bool_false (reg : Registry) (ctx : EvalCtx) (v : Value) :
    ¬Validates reg ctx (.bool false) v := by
  rintro ⟨out, hEv, hval⟩
  have hfalse : EvaluatesTo reg ctx (.bool false) v
      (EvalOutcome.fail [⟨ctx.instanceLocation, ctx.schemaLocation, "$schema",
        "false schema rejects all instances", []⟩]) := ⟨1, rfl⟩
  have heq := evaluatesTo_det hEv hfalse
  subst heq
  simp [EvalOutcome.fail] at hval

end Jsonschema.Spec
