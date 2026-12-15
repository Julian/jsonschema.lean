module

public import Jsonschema.Optimize.AnnotationElision

@[expose] public section

namespace Jsonschema.Optimize

open Jsonschema.Referencing Jsonschema.Spec

/-!
# Verified Schema-to-Schema Optimization Passes

Every optimization pass `opt : Schema → Schema` is accompanied by:
1. Preservation of `mayNeedAnnotations = false`
2. Exact behavioral equivalence on `evalFastNoAnnot`
3. Lifted specification equivalence:
   `∀ inst, Validates reg ctx (opt s) inst ↔ Validates reg ctx s inst`

Passes implemented and formally verified:
1. **`tightenBounds`**: merges redundant `minimum`/`exclusiveMinimum` and `maximum`/`exclusiveMaximum`
   bounds unconditionally, and collapses provably unsatisfiable combinations (`type: []`, `enum: []`,
   `type` vs `const`/`enum` contradictions, contradictory numeric/string/array/object bounds under
   matching `type`) to `Schema.bool false`.
2. **`pruneDeadKeywords`**: eliminates validation & applicator keywords provably vacuous under
   the schema's `type` constraint (e.g., drops `minLength`/`pattern`/`properties`/`items` on a
   `type: "integer"` schema!).
3. **`simplifyBool`**: bottom-up boolean algebra & constant folding (`not (bool b)`, `allOf`/`anyOf`/`oneOf`
   with `true`/`false`, `if`/`then`/`else` constant folding, collapsing empty/trivial objects to `bool true`).
4. **`simplify`**: fused bottom-up pass `bottomUp (simplifyBoolLocal ∘ tightenBoundsLocal ∘ pruneDeadKeywordsLocal)`
   combining dead-keyword pruning, numeric bound tightening, unsatisfiability folding, and boolean algebra simplification.
-/

/-! ### 1. Bound Tightening & Unsatisfiability Folding (`tightenBounds`) -/

def onlyAllowsNumbers (ts : List SimpleType) : Bool :=
  ts.all fun t => t == .number || t == .integer

def onlyAllowsType (target : SimpleType) (ts : List SimpleType) : Bool :=
  ts.all (· == target)

/-- Tighten numeric bounds on a single `SchemaObj` (preserving semantics unconditionally). -/
def mergeNumBounds (o : SchemaObj) : SchemaObj :=
  let (min', emin') :=
    match o.minimum, o.exclusiveMinimum with
    | some lo, some elo =>
      if lo.bleFast elo then (none, some elo) else (some lo, none)
    | a, b => (a, b)
  let (max', emax') :=
    match o.maximum, o.exclusiveMaximum with
    | some hi, some ehi =>
      if ehi.bleFast hi then (none, some ehi) else (some hi, none)
    | a, b => (a, b)
  { o with minimum := min', exclusiveMinimum := emin', maximum := max', exclusiveMaximum := emax' }

/-- Check whether `o`'s validation constraints are provably unsatisfiable for EVERY `Value`. -/
def isProvablyUnsat (o : SchemaObj) : Bool :=
  -- Empty `type` or `enum` accepts nothing
  (match o.«type» with | some [] => true | _ => false) ||
  (match o.«enum» with | some [] => true | _ => false) ||
  -- `const` contradicts `type`
  (match o.«const», o.«type» with
   | some c, some ts => !(checkTypeB ts c)
   | _, _ => false) ||
  -- `const` contradicts `enum`
  (match o.«const», o.«enum» with
   | some c, some es => !(checkEnumB es c)
   | _, _ => false) ||
  -- Contradictory numeric bounds when `type` restricts to numbers/integers
  (match o.«type» with
   | some ts =>
     if onlyAllowsNumbers ts then
       (match o.minimum, o.maximum with | some lo, some hi => hi.bltFast lo | _, _ => false) ||
       (match o.minimum, o.exclusiveMaximum with | some lo, some ehi => ehi.bleFast lo | _, _ => false) ||
       (match o.exclusiveMinimum, o.maximum with | some elo, some hi => hi.bleFast elo | _, _ => false) ||
       (match o.exclusiveMinimum, o.exclusiveMaximum with | some elo, some ehi => ehi.bleFast elo | _, _ => false)
     else false
   | none => false) ||
  -- Contradictory string length bounds under `type: "string"`
  (match o.«type», o.minLength, o.maxLength with
   | some ts, some lo, some hi => onlyAllowsType .string ts && decide (hi < lo)
   | _, _, _ => false) ||
  -- Contradictory array length bounds under `type: "array"`
  (match o.«type», o.minItems, o.maxItems with
   | some ts, some lo, some hi => onlyAllowsType .array ts && decide (hi < lo)
   | _, _, _ => false) ||
  -- Contradictory object property count bounds under `type: "object"`
  (match o.«type», o.minProperties, o.maxProperties with
   | some ts, some lo, some hi => onlyAllowsType .object ts && decide (hi < lo)
   | _, _, _ => false)

/-- Local bound tightening + unsatisfiability folding on a single `Schema`. -/
def tightenBoundsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o =>
    let o1 := mergeNumBounds o
    if isProvablyUnsat o1 then .bool false
    else .obj o1

private theorem mergeNumBounds_evalValidationB (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalValidationB vocabs (mergeNumBounds o) v = evalValidationB vocabs o v := by
  unfold mergeNumBounds evalValidationB
  cases vocabs.validation
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | num n =>
      -- Show `(minimum, exclusiveMinimum)` and `(maximum, exclusiveMaximum)` pairs are equivalent
      have hmin :
          (optBool (match o.minimum, o.exclusiveMinimum with
            | some lo, some elo => if lo.bleFast elo then (none, some elo) else (some lo, none)
            | a, b => (a, b)).1 (checkMinimumB · (.num n)) &&
           optBool (match o.minimum, o.exclusiveMinimum with
            | some lo, some elo => if lo.bleFast elo then (none, some elo) else (some lo, none)
            | a, b => (a, b)).2 (checkExclusiveMinimumB · (.num n))) =
          (optBool o.minimum (checkMinimumB · (.num n)) &&
           optBool o.exclusiveMinimum (checkExclusiveMinimumB · (.num n))) := by
        cases h1 : o.minimum <;> cases h2 : o.exclusiveMinimum <;> try rfl
        rename_i lo elo
        simp only [optBool, checkMinimumB, checkExclusiveMinimumB]
        cases hcmp : lo.bleFast elo with
        | true =>
          simp only [↓reduceIte, Bool.true_and]
          have hle : lo.le elo := (Decimal.bleFast_iff_le lo elo).mp hcmp
          cases hen : elo.bltFast n with
          | false => simp
          | true =>
            have hlt : elo.lt n := (Decimal.bltFast_iff_lt elo n).mp hen
            have hlon : lo.le n := Decimal.le_of_lt (Decimal.lt_of_le_of_lt hle hlt)
            simp [(Decimal.bleFast_iff_le lo n).mpr hlon]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          have hnle : ¬lo.le elo := fun h => by rw [(Decimal.bleFast_iff_le lo elo).mpr h] at hcmp; cases hcmp
          have helt : elo.lt lo := by
            have := Decimal.le_total lo elo
            cases this with
            | inl h => exact absurd h hnle
            | inr h => exact Decimal.lt_iff_le_not_le.mpr ⟨h, hnle⟩
          cases hln : lo.bleFast n with
          | false => simp
          | true =>
            have hlon : lo.le n := (Decimal.bleFast_iff_le lo n).mp hln
            have heln : elo.lt n := Decimal.lt_of_lt_of_le helt hlon
            simp [(Decimal.bltFast_iff_lt elo n).mpr heln]
      have hmax :
          (optBool (match o.maximum, o.exclusiveMaximum with
            | some hi, some ehi => if ehi.bleFast hi then (none, some ehi) else (some hi, none)
            | a, b => (a, b)).1 (checkMaximumB · (.num n)) &&
           optBool (match o.maximum, o.exclusiveMaximum with
            | some hi, some ehi => if ehi.bleFast hi then (none, some ehi) else (some hi, none)
            | a, b => (a, b)).2 (checkExclusiveMaximumB · (.num n))) =
          (optBool o.maximum (checkMaximumB · (.num n)) &&
           optBool o.exclusiveMaximum (checkExclusiveMaximumB · (.num n))) := by
        cases h1 : o.maximum <;> cases h2 : o.exclusiveMaximum <;> try rfl
        rename_i hi ehi
        simp only [optBool, checkMaximumB, checkExclusiveMaximumB]
        cases hcmp : ehi.bleFast hi with
        | true =>
          simp only [↓reduceIte, Bool.true_and]
          have hle : ehi.le hi := (Decimal.bleFast_iff_le ehi hi).mp hcmp
          cases hne : n.bltFast ehi with
          | false => simp
          | true =>
            have hlt : n.lt ehi := (Decimal.bltFast_iff_lt n ehi).mp hne
            have hnhi : n.le hi := Decimal.le_of_lt (Decimal.lt_of_lt_of_le hlt hle)
            simp [(Decimal.bleFast_iff_le n hi).mpr hnhi]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          have hnle : ¬ehi.le hi := fun h => by rw [(Decimal.bleFast_iff_le ehi hi).mpr h] at hcmp; cases hcmp
          have hilt : hi.lt ehi := by
            have := Decimal.le_total ehi hi
            cases this with
            | inl h => exact absurd h hnle
            | inr h => exact Decimal.lt_iff_le_not_le.mpr ⟨h, hnle⟩
          cases hnh : n.bleFast hi with
          | false => simp
          | true =>
            have hnhi : n.le hi := (Decimal.bleFast_iff_le n hi).mp hnh
            have hnehi : n.lt ehi := Decimal.lt_of_le_of_lt hnhi hilt
            simp [(Decimal.bltFast_iff_lt n ehi).mpr hnehi]
      have hre : ∀ {p1 p2 p3 p4 q1 q2 q3 q4 p5 : Bool},
          (p1 && p2) = (q1 && q2) → (p3 && p4) = (q3 && q4) →
          (p1 && (p2 && (p3 && (p4 && p5)))) = (q1 && (q2 && (q3 && (q4 && p5)))) := by
        intro p1 p2 p3 p4 q1 q2 q3 q4 p5 h1 h2
        calc (p1 && (p2 && (p3 && (p4 && p5))))
            = ((p1 && p2) && ((p3 && p4) && p5)) := by simp [Bool.and_assoc]
          _ = ((q1 && q2) && ((q3 && q4) && p5)) := by rw [h1, h2]
          _ = (q1 && (q2 && (q3 && (q4 && p5)))) := by simp [Bool.and_assoc]
      have hcongr : ∀ {a b c d : Bool}, a = b → c = d → (a && c) = (b && d) := fun h1 h2 => by rw [h1, h2]
      simp only [Bool.and_assoc]
      apply hcongr rfl; apply hcongr rfl; apply hcongr rfl; apply hcongr rfl
      exact hre hmax hmin
    | null | bool _ | str _ | arr _ | obj _ =>
      have hopt : ∀ {α : Type} (x : Option α), optBool x (fun _ => true) = true := fun x => by cases x <;> rfl
      simp [checkMaximumB, checkExclusiveMaximumB, checkMinimumB, checkExclusiveMinimumB,
        hopt, Bool.and_assoc]

private theorem isProvablyUnsat_implies_evalValidationB_false
    {vocabs : Vocabularies} (hv : vocabs.validation = true) {o : SchemaObj}
    (hunsat : isProvablyUnsat o = true) (v : Value) :
    evalValidationB vocabs o v = false := by
  cases htrue : evalValidationB vocabs o v
  · rfl
  exfalso
  have hsat := (evalValidationB_iff vocabs o v).mp htrue hv
  rcases hsat with ⟨htype, henum, hconst, hmof, hmax, hemax, hmin, hemin,
    hmaxl, hminl, hpat, hmaxi, hmini, huniq, hmaxp, hminp, hreq, hdepreq⟩
  unfold isProvablyUnsat at hunsat
  simp only [Bool.or_eq_true] at hunsat
  -- Case split on each unsatisfiability witness
  rcases hunsat with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · -- type = some []
    cases ht : o.«type» with
    | none => simp [ht] at h1
    | some ts =>
      cases ts with
      | nil => rw [ht] at htype; rcases htype with ⟨t, hmem, _⟩; cases hmem
      | cons _ _ => simp [ht] at h1
  · -- enum = some []
    cases he : o.«enum» with
    | none => simp [he] at h2
    | some es =>
      cases es with
      | nil => rw [he] at henum; rcases henum with ⟨e, hmem, _⟩; cases hmem
      | cons _ _ => simp [he] at h2
  · -- const contradicts type
    cases hc : o.«const» <;> cases ht : o.«type» <;> simp [hc, ht] at h3
    rename_i c ts
    rw [hc] at hconst; rw [ht] at htype
    rcases htype with ⟨t, htmem, htm⟩
    have hcm : t.matchesProp c := (SimpleType.matchesProp_eqv hconst).mp htm
    have hct : checkTypeB ts c = true := (checkTypeB_iff ts c).mpr ⟨t, htmem, hcm⟩
    rw [hct] at h3; cases h3
  · -- const contradicts enum
    cases hc : o.«const» <;> cases he : o.«enum» <;> simp [hc, he] at h4
    rename_i c es
    rw [hc] at hconst; rw [he] at henum
    rcases henum with ⟨e, hemem, hve⟩
    have hce : c.eqv e := Value.eqv_trans (Value.eqv_symm hconst) hve
    have hceB : checkEnumB es c = true := (checkEnumB_iff es c).mpr ⟨e, hemem, hce⟩
    rw [hceB] at h4; cases h4
  · -- contradictory numeric bounds under numeric type
    cases ht : o.«type» with
    | none => simp [ht] at h5
    | some ts =>
      simp only [ht] at h5
      split at h5
      · rename_i honly
        rw [ht] at htype
        rcases htype with ⟨t, htmem, htm⟩
        have hnum : (t == .number || t == .integer) = true := List.all_eq_true.mp honly t htmem
        have hvnum : ∃ n, v = .num n := by
          cases t <;> first
            | exact absurd hnum (by decide)
            | (cases v <;> simp [SimpleType.matchesProp] at htm; exact ⟨_, rfl⟩)
        rcases hvnum with ⟨n, rfl⟩
        simp only [Bool.or_eq_true] at h5
        rcases h5 with (((hb1 | hb2) | hb3) | hb4)
        · cases hlo : o.minimum <;> cases hhi : o.maximum <;> simp [hlo, hhi] at hb1
          rename_i lo hi
          rw [hlo] at hmin; rw [hhi] at hmax
          have h1 := hmin n rfl; have h2 := hmax n rfl
          have hlt := (Decimal.bltFast_iff_lt hi lo).mp hb1
          exact Decimal.lt_irrefl lo (Decimal.lt_of_le_of_lt (Decimal.le_trans h1 h2) hlt)
        · cases hlo : o.minimum <;> cases hhi : o.exclusiveMaximum <;> simp [hlo, hhi] at hb2
          rename_i lo ehi
          rw [hlo] at hmin; rw [hhi] at hemax
          have h1 := hmin n rfl; have h2 := hemax n rfl
          have hle := (Decimal.bleFast_iff_le ehi lo).mp hb2
          exact Decimal.lt_irrefl lo (Decimal.lt_of_lt_of_le (Decimal.lt_of_le_of_lt h1 h2) hle)
        · cases hlo : o.exclusiveMinimum <;> cases hhi : o.maximum <;> simp [hlo, hhi] at hb3
          rename_i elo hi
          rw [hlo] at hemin; rw [hhi] at hmax
          have h1 := hemin n rfl; have h2 := hmax n rfl
          have hle := (Decimal.bleFast_iff_le hi elo).mp hb3
          exact Decimal.lt_irrefl elo (Decimal.lt_of_lt_of_le (Decimal.lt_of_lt_of_le h1 h2) hle)
        · cases hlo : o.exclusiveMinimum <;> cases hhi : o.exclusiveMaximum <;> simp [hlo, hhi] at hb4
          rename_i elo ehi
          rw [hlo] at hemin; rw [hhi] at hemax
          have h1 := hemin n rfl; have h2 := hemax n rfl
          have hle := (Decimal.bleFast_iff_le ehi elo).mp hb4
          exact Decimal.lt_irrefl elo (Decimal.lt_of_lt_of_le (Decimal.lt_trans h1 h2) hle)
      · simp at h5
  · -- contradictory string length bounds under `type: "string"`
    cases ht : o.«type» <;> cases hlo : o.minLength <;> cases hhi : o.maxLength <;> simp [ht, hlo, hhi] at h6
    rename_i ts lo hi
    rcases h6 with ⟨honly, hlt⟩
    rw [ht] at htype; rcases htype with ⟨t, htmem, htm⟩
    have hts : t = .string := by
      have h := List.all_eq_true.mp honly t htmem
      cases t <;> first | rfl | exact absurd h (by decide)
    subst hts
    cases v <;> simp [SimpleType.matchesProp] at htm
    rename_i str
    rw [hlo] at hminl; rw [hhi] at hmaxl
    have := hminl str rfl; have := hmaxl str rfl; omega
  · -- contradictory array length bounds under `type: "array"`
    cases ht : o.«type» <;> cases hlo : o.minItems <;> cases hhi : o.maxItems <;> simp [ht, hlo, hhi] at h7
    rename_i ts lo hi
    rcases h7 with ⟨honly, hlt⟩
    rw [ht] at htype; rcases htype with ⟨t, htmem, htm⟩
    have hts : t = .array := by
      have h := List.all_eq_true.mp honly t htmem
      cases t <;> first | rfl | exact absurd h (by decide)
    subst hts
    cases v <;> simp [SimpleType.matchesProp] at htm
    rename_i xs
    rw [hlo] at hmini; rw [hhi] at hmaxi
    have := hmini xs rfl; have := hmaxi xs rfl; omega
  · -- contradictory object property count bounds under `type: "object"`
    cases ht : o.«type» <;> cases hlo : o.minProperties <;> cases hhi : o.maxProperties <;> simp [ht, hlo, hhi] at h8
    rename_i ts lo hi
    rcases h8 with ⟨honly, hlt⟩
    rw [ht] at htype; rcases htype with ⟨t, htmem, htm⟩
    have hts : t = .object := by
      have h := List.all_eq_true.mp honly t htmem
      cases t <;> first | rfl | exact absurd h (by decide)
    subst hts
    cases v <;> simp [SimpleType.matchesProp] at htm
    rename_i fs
    rw [hlo] at hminp; rw [hhi] at hmaxp
    have := hminp fs rfl; have := hmaxp fs rfl; omega

private theorem evalFastNoAnnot_bool (vocabs : Vocabularies) (b : Bool) (v : Value) :
    evalFastNoAnnot vocabs (.bool b) v = b := by
  rw [evalFastNoAnnot.eq_def]

theorem tightenBoundsLocal_evalFast_eq {vocabs : Vocabularies} (hv : vocabs.validation = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (tightenBoundsLocal s) v = evalFastNoAnnot vocabs s v := by
  cases s with
  | bool b => rfl
  | obj o =>
    dsimp only [tightenBoundsLocal]
    split
    · rename_i hunsat
      rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
      have hfalse := isProvablyUnsat_implies_evalValidationB_false hv hunsat v
      rw [mergeNumBounds_evalValidationB] at hfalse
      simp [evalFastNoAnnot_bool, hfalse]
    · simp only [evalFastNoAnnot_obj_unfold, evalValidationFast_eq, mergeNumBounds_evalValidationB]
      rfl

/-! ### 2. Type-Directed Dead-Keyword Elimination (`pruneDeadKeywords`) -/

/-- Drop validation & applicator keywords provably vacuous under `o.«type»`. -/
def pruneDeadKeywordsObj (o : SchemaObj) : SchemaObj :=
  match o.«type» with
  | none => o
  | some ts =>
    let allowsNum := ts.any fun t => t == .number || t == .integer
    let allowsStr := ts.any (· == .string)
    let allowsArr := ts.any (· == .array)
    let allowsObj := ts.any (· == .object)
    { o with
      multipleOf := if allowsNum then o.multipleOf else none
      maximum := if allowsNum then o.maximum else none
      exclusiveMaximum := if allowsNum then o.exclusiveMaximum else none
      minimum := if allowsNum then o.minimum else none
      exclusiveMinimum := if allowsNum then o.exclusiveMinimum else none
      maxLength := if allowsStr then o.maxLength else none
      minLength := if allowsStr then o.minLength else none
      pattern := if allowsStr then o.pattern else none
      maxItems := if allowsArr then o.maxItems else none
      minItems := if allowsArr then o.minItems else none
      uniqueItems := if allowsArr then o.uniqueItems else none
      prefixItems := if allowsArr then o.prefixItems else none
      items := if allowsArr then o.items else none
      contains := if allowsArr then o.contains else none
      maxContains := if allowsArr then o.maxContains else none
      minContains := if allowsArr then o.minContains else none
      maxProperties := if allowsObj then o.maxProperties else none
      minProperties := if allowsObj then o.minProperties else none
      required := if allowsObj then o.required else none
      dependentRequired := if allowsObj then o.dependentRequired else none
      dependentSchemas := if allowsObj then o.dependentSchemas else none
      properties := if allowsObj then o.properties else none
      patternProperties := if allowsObj then o.patternProperties else none
      additionalProperties := if allowsObj then o.additionalProperties else none
      propertyNames := if allowsObj then o.propertyNames else none }

def pruneDeadKeywordsLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => .obj (pruneDeadKeywordsObj o)

theorem pruneDeadKeywordsLocal_evalFast_eq {vocabs : Vocabularies} (hv : vocabs.validation = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (pruneDeadKeywordsLocal s) v = evalFastNoAnnot vocabs s v := by
  cases s with
  | bool b => rfl
  | obj o =>
    dsimp only [pruneDeadKeywordsLocal]
    cases ht : o.«type» with
    | none => simp [pruneDeadKeywordsObj, ht]
    | some ts =>
      cases hct : checkTypeB ts v with
      | false =>
        simp only [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
        have hf1 : evalValidationB vocabs (pruneDeadKeywordsObj o) v = false := by
          unfold pruneDeadKeywordsObj
          simp [ht, evalValidationB, hv, optBool, hct]
        have hf2 : evalValidationB vocabs o v = false := by
          simp [evalValidationB, hv, ht, optBool, hct]
        rw [hf1, hf2]; rfl
      | true =>
        unfold pruneDeadKeywordsObj
        simp only [ht, evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
        have ⟨t, htmem, htm⟩ := (checkTypeB_iff ts v).mp hct
        have hopt : ∀ {α : Type} (x : Option α), optBool x (fun _ => true) = true := fun x => by cases x <;> rfl
        cases v with
        | null =>
          simp [evalValidationB, hv, ht, checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB,
            checkMinimumB, checkExclusiveMinimumB, checkMaxLengthB, checkMinLengthB, checkPatternB,
            checkMaxItemsB, checkMinItemsB, checkUniqueItemsB, checkMaxPropertiesB, checkMinPropertiesB,
            checkRequiredB, checkDependentRequiredB, hopt]
        | bool _ =>
          simp [evalValidationB, hv, ht, checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB,
            checkMinimumB, checkExclusiveMinimumB, checkMaxLengthB, checkMinLengthB, checkPatternB,
            checkMaxItemsB, checkMinItemsB, checkUniqueItemsB, checkMaxPropertiesB, checkMinPropertiesB,
            checkRequiredB, checkDependentRequiredB, hopt]
        | num _ =>
          have han : (ts.any fun t => t == .number || t == .integer) = true := by
            refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
            cases t <;> simp [SimpleType.matchesProp] at htm <;> decide
          simp [han, evalValidationB, hv, ht, checkMaxLengthB, checkMinLengthB, checkPatternB,
            checkMaxItemsB, checkMinItemsB, checkUniqueItemsB, checkMaxPropertiesB, checkMinPropertiesB,
            checkRequiredB, checkDependentRequiredB, hopt]
        | str _ =>
          have has : ts.any (· == .string) = true := by
            refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
            cases t <;> simp [SimpleType.matchesProp] at htm <;> decide
          simp [has, evalValidationB, hv, ht, checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB,
            checkMinimumB, checkExclusiveMinimumB, checkMaxItemsB, checkMinItemsB, checkUniqueItemsB,
            checkMaxPropertiesB, checkMinPropertiesB, checkRequiredB, checkDependentRequiredB, hopt]
        | arr _ =>
          have haa : ts.any (· == .array) = true := by
            refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
            cases t <;> simp [SimpleType.matchesProp] at htm <;> decide
          simp [haa, evalValidationB, hv, ht, checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB,
            checkMinimumB, checkExclusiveMinimumB, checkMaxLengthB, checkMinLengthB, checkPatternB,
            checkMaxPropertiesB, checkMinPropertiesB, checkRequiredB, checkDependentRequiredB, hopt]
        | obj _ =>
          have hao : ts.any (· == .object) = true := by
            refine List.any_eq_true.mpr ⟨t, htmem, ?_⟩
            cases t <;> simp [SimpleType.matchesProp] at htm <;> decide
          simp [hao, evalValidationB, hv, ht, checkMultipleOfB, checkMaximumB, checkExclusiveMaximumB,
            checkMinimumB, checkExclusiveMinimumB, checkMaxLengthB, checkMinLengthB, checkPatternB,
            checkMaxItemsB, checkMinItemsB, checkUniqueItemsB, hopt]

/-! ### 3. Boolean Algebra & Constant Folding (`simplifyBool`) -/

def isBoolTrue : Schema → Bool | .bool true => true | _ => false
def isBoolFalse : Schema → Bool | .bool false => true | _ => false

/-- Check whether `o` imposes zero validation, reference, unevaluated, or applicator constraints
(so it accepts every value without resolving refs or checking unevaluated items/properties). -/
def isTrivialObj (o : SchemaObj) : Bool :=
  o.ref.isNone && o.dynamicRef.isNone &&
  o.unevaluatedItems.isNone && o.unevaluatedProperties.isNone &&
  o.«type».isNone && o.«enum».isNone && o.«const».isNone &&
  o.multipleOf.isNone && o.maximum.isNone && o.exclusiveMaximum.isNone &&
  o.minimum.isNone && o.exclusiveMinimum.isNone &&
  o.maxLength.isNone && o.minLength.isNone && o.pattern.isNone &&
  o.maxItems.isNone && o.minItems.isNone && o.uniqueItems.isNone &&
  o.maxProperties.isNone && o.minProperties.isNone && o.required.isNone && o.dependentRequired.isNone &&
  o.allOf.isNone && o.anyOf.isNone && o.oneOf.isNone && o.«not».isNone && o.«if».isNone &&
  o.dependentSchemas.isNone && o.prefixItems.isNone && o.items.isNone && o.contains.isNone &&
  o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone &&
  o.propertyNames.isNone

def simplifyNotObj (o : SchemaObj) : Option SchemaObj :=
  match o.«not» with
  | some (.bool true) => none
  | some (.bool false) => some { o with «not» := none }
  | _ => some o

def simplifyAllOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.allOf with
  | none => some o
  | some subs =>
    if subs.any isBoolFalse then none
    else
      let filtered := subs.filter (fun s => !isBoolTrue s)
      some { o with allOf := if filtered.isEmpty then none else some filtered }

def simplifyAnyOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.anyOf with
  | none => some o
  | some subs =>
    if subs.any isBoolTrue then some { o with anyOf := none }
    else
      let filtered := subs.filter (fun s => !isBoolFalse s)
      if filtered.isEmpty then none else some { o with anyOf := some filtered }

def simplifyOneOfObj (o : SchemaObj) : Option SchemaObj :=
  match o.oneOf with
  | none => some o
  | some subs =>
    let filtered := subs.filter (fun s => !isBoolFalse s)
    if filtered.isEmpty then none
    else if filtered.countP isBoolTrue ≥ 2 then none
    else some { o with oneOf := some filtered }

def simplifyIteObj (o : SchemaObj) : SchemaObj :=
  match o.«if», o.«then», o.«else» with
  | some _, none, none => { o with «if» := none }
  | some (.bool true), none, some _ => { o with «if» := none, «else» := none }
  | some (.bool false), some _, none => { o with «if» := none, «then» := none }
  | _, _, _ => o

def collapseDoubleNot? (o : SchemaObj) : Option Schema :=
  match o.«not» with
  | some (.obj inner) =>
    if isTrivialObj { o with «not» := none } && isTrivialObj { inner with «not» := none } then
      inner.«not»
    else none
  | _ => none

def collapseSingletonAllOf? (o : SchemaObj) : Option Schema :=
  match o.allOf with
  | some [s] => if isTrivialObj { o with allOf := none } then some s else none
  | _ => none

def collapseSingletonAnyOf? (o : SchemaObj) : Option Schema :=
  match o.anyOf with
  | some [s] => if isTrivialObj { o with anyOf := none } then some s else none
  | _ => none

def collapseSingletonOneOf? (o : SchemaObj) : Option Schema :=
  match o.oneOf with
  | some [s] => if isTrivialObj { o with oneOf := none } then some s else none
  | _ => none

def collapseConstIte? (o : SchemaObj) : Option Schema :=
  match o.«if», o.«then», o.«else» with
  | some (.bool true), some t, _ => if isTrivialObj { o with «if» := none } then some t else none
  | some (.bool false), _, some e => if isTrivialObj { o with «if» := none } then some e else none
  | _, _, _ => none

/-- Collapse trivial objects and pure single-applicator wrappers (`not (not s)`,
singleton `allOf`/`anyOf`/`oneOf`, and constant `if: true, then: t` / `if: false, else: e`). -/
def collapseWrapperObj (o : SchemaObj) : Schema :=
  if isTrivialObj o then .bool true
  else
    match collapseDoubleNot? o with
    | some s => s
    | none =>
      match collapseSingletonAllOf? o with
      | some s => s
      | none =>
        match collapseSingletonAnyOf? o with
        | some s => s
        | none =>
          match collapseSingletonOneOf? o with
          | some s => s
          | none =>
            match collapseConstIte? o with
            | some s => s
            | none => .obj o

/-- Local boolean algebra simplification on a single `SchemaObj` (assuming `applicator = true`). -/
def simplifyBoolObj (o : SchemaObj) : Schema :=
  match simplifyNotObj o with
  | none => .bool false
  | some o1 =>
    match simplifyAllOfObj o1 with
    | none => .bool false
    | some o2 =>
      match simplifyAnyOfObj o2 with
      | none => .bool false
      | some o3 =>
        match simplifyOneOfObj o3 with
        | none => .bool false
        | some o4 => collapseWrapperObj (simplifyIteObj o4)

def simplifyBoolLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o => simplifyBoolObj o

private theorem list_all_filter_not_true (vocabs : Vocabularies) (v : Value) (subs : List Schema) :
    (subs.filter (fun s => !isBoolTrue s)).all (evalFastNoAnnot vocabs · v) =
    subs.all (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    rw [List.filter_cons, List.all_cons]
    cases s with
    | bool b =>
      cases b with
      | true =>
        change (rest.filter (fun s => !isBoolTrue s)).all _ = _
        rw [ih, evalFastNoAnnot_bool, Bool.true_and]
      | false =>
        change (.bool false :: rest.filter (fun s => !isBoolTrue s)).all _ = _
        rw [List.all_cons, ih]
    | obj o =>
      change (.obj o :: rest.filter (fun s => !isBoolTrue s)).all _ = _
      rw [List.all_cons, ih]

private theorem list_any_filter_not_false (vocabs : Vocabularies) (v : Value) (subs : List Schema) :
    (subs.filter (fun s => !isBoolFalse s)).any (evalFastNoAnnot vocabs · v) =
    subs.any (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    rw [List.filter_cons, List.any_cons]
    cases s with
    | bool b =>
      cases b with
      | false =>
        change (rest.filter (fun s => !isBoolFalse s)).any _ = _
        rw [ih, evalFastNoAnnot_bool, Bool.false_or]
      | true =>
        change (.bool true :: rest.filter (fun s => !isBoolFalse s)).any _ = _
        rw [List.any_cons, ih]
    | obj o =>
      change (.obj o :: rest.filter (fun s => !isBoolFalse s)).any _ = _
      rw [List.any_cons, ih]

private theorem list_countP_filter_not_false (vocabs : Vocabularies) (v : Value) (subs : List Schema) :
    (subs.filter (fun s => !isBoolFalse s)).countP (evalFastNoAnnot vocabs · v) =
    subs.countP (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    rw [List.filter_cons, List.countP_cons]
    cases s with
    | bool b =>
      cases b with
      | false =>
        change (rest.filter (fun s => !isBoolFalse s)).countP _ = _
        rw [ih, evalFastNoAnnot_bool]; simp
      | true =>
        change (.bool true :: rest.filter (fun s => !isBoolFalse s)).countP _ = _
        rw [List.countP_cons, ih]
    | obj o =>
      change (.obj o :: rest.filter (fun s => !isBoolFalse s)).countP _ = _
      rw [List.countP_cons, ih]

private theorem list_countP_true_le (vocabs : Vocabularies) (v : Value) (subs : List Schema) :
    subs.countP isBoolTrue ≤ subs.countP (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
    cases s with
    | bool b =>
      cases b <;>
        simp only [List.countP_cons, isBoolTrue, evalFastNoAnnot_bool, Bool.false_eq_true, ↓reduceIte] <;>
        omega
    | obj o =>
      simp only [List.countP_cons, isBoolTrue, Bool.false_eq_true, ↓reduceIte]
      split <;> omega

private theorem list_all_false_of_any_boolFalse (vocabs : Vocabularies) (v : Value) {subs : List Schema}
    (h : subs.any isBoolFalse = true) : subs.all (evalFastNoAnnot vocabs · v) = false := by
  rcases List.any_eq_true.mp h with ⟨s, hmem, hf⟩
  cases s with
  | obj _ => simp [isBoolFalse] at hf
  | bool b =>
    cases b with
    | true => simp [isBoolFalse] at hf
    | false =>
      cases htrue : subs.all (evalFastNoAnnot vocabs · v)
      · rfl
      · have := List.all_eq_true.mp htrue (.bool false) hmem
        rw [evalFastNoAnnot_bool] at this
        cases this

private theorem list_any_true_of_any_boolTrue (vocabs : Vocabularies) (v : Value) {subs : List Schema}
    (h : subs.any isBoolTrue = true) : subs.any (evalFastNoAnnot vocabs · v) = true := by
  rcases List.any_eq_true.mp h with ⟨s, hmem, ht⟩
  cases s with
  | obj _ => simp [isBoolTrue] at ht
  | bool b =>
    cases b with
    | false => simp [isBoolTrue] at ht
    | true => exact List.any_eq_true.mpr ⟨.bool true, hmem, evalFastNoAnnot_bool vocabs true v⟩

private theorem isTrivialObj_evalFast_true (vocabs : Vocabularies) {o : SchemaObj}
    (htriv : isTrivialObj o = true) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v = true := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases vocabs.applicator <;> cases v <;>
    simp [h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]

private theorem simplifyNotObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (match simplifyNotObj o with | none => .bool false | some o' => .obj o') v =
      evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyNotObj
  cases hn : o.«not» with
  | none => rfl
  | some s =>
    cases s with
    | obj _ => rfl
    | bool b =>
      cases b with
      | true =>
        simp only [evalFastNoAnnot_bool, evalFastNoAnnot_obj_unfold, ha, hn, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
      | false =>
        simp only [evalFastNoAnnot_obj_unfold, ha, hn, evalFastNoAnnot_bool, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
        rfl

private theorem simplifyAllOfObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (match simplifyAllOfObj o with | none => .bool false | some o' => .obj o') v =
      evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyAllOfObj
  cases hall : o.allOf with
  | none => rfl
  | some subs =>
    dsimp only
    cases hbf : subs.any isBoolFalse with
    | true =>
      have hf := list_all_false_of_any_boolFalse vocabs v hbf
      simp only [↓reduceIte, evalFastNoAnnot_bool, evalFastNoAnnot_obj_unfold, ha, hall, hf,
        Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hflt := list_all_filter_not_true vocabs v subs
      cases hemp : (subs.filter (fun s => !isBoolTrue s)).isEmpty with
      | true =>
        have hnil : subs.filter (fun s => !isBoolTrue s) = [] := List.isEmpty_iff.mp hemp
        rw [hnil] at hflt
        simp only [List.all_nil] at hflt
        simp only [↓reduceIte, evalFastNoAnnot_obj_unfold, ha, hall, ← hflt]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalFastNoAnnot_obj_unfold, ha, hall, hflt]
        rfl

private theorem simplifyAnyOfObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (match simplifyAnyOfObj o with | none => .bool false | some o' => .obj o') v =
      evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyAnyOfObj
  cases hany : o.anyOf with
  | none => rfl
  | some subs =>
    dsimp only
    cases hbt : subs.any isBoolTrue with
    | true =>
      have ht := list_any_true_of_any_boolTrue vocabs v hbt
      simp only [↓reduceIte, evalFastNoAnnot_obj_unfold, ha, hany, ht]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hflt := list_any_filter_not_false vocabs v subs
      cases hemp : (subs.filter (fun s => !isBoolFalse s)).isEmpty with
      | true =>
        have hnil : subs.filter (fun s => !isBoolFalse s) = [] := List.isEmpty_iff.mp hemp
        rw [hnil] at hflt
        simp only [List.any_nil] at hflt
        simp only [↓reduceIte, evalFastNoAnnot_bool, evalFastNoAnnot_obj_unfold, ha, hany, ← hflt,
          Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalFastNoAnnot_obj_unfold, ha, hany, hflt]
        rfl

private theorem simplifyOneOfObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (match simplifyOneOfObj o with | none => .bool false | some o' => .obj o') v =
      evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyOneOfObj
  cases hone : o.oneOf with
  | none => rfl
  | some subs =>
    dsimp only
    have hflt := list_countP_filter_not_false vocabs v subs
    cases hemp : (subs.filter (fun s => !isBoolFalse s)).isEmpty with
    | true =>
      have hnil : subs.filter (fun s => !isBoolFalse s) = [] := List.isEmpty_iff.mp hemp
      rw [hnil] at hflt
      simp only [List.countP_nil] at hflt
      simp only [↓reduceIte, evalFastNoAnnot_bool, evalFastNoAnnot_obj_unfold, ha, hone, ← hflt,
        Bool.not_true, Bool.false_eq_true]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hge : (subs.filter (fun s => !isBoolFalse s)).countP isBoolTrue ≥ 2
      · simp only [hge, ↓reduceIte, evalFastNoAnnot_bool, evalFastNoAnnot_obj_unfold, ha, hone]
        have hle := list_countP_true_le vocabs v (subs.filter (fun s => !isBoolFalse s))
        rw [hflt] at hle
        have hne : (subs.countP (evalFastNoAnnot vocabs · v) == 1) = false := beq_false_of_ne (by omega)
        simp [hne]
      · simp only [hge, ↓reduceIte, evalFastNoAnnot_obj_unfold, ha, hone, hflt]
        rfl

private theorem simplifyIteObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj (simplifyIteObj o)) v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyIteObj
  cases hi : o.«if» with
  | none => rfl
  | some ifS =>
    cases ht : o.«then» with
    | none =>
      cases he : o.«else» with
      | none =>
        simp only [evalFastNoAnnot_obj_unfold, ha, hi, ht, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases evalFastNoAnnot vocabs ifS v <;> rfl
      | some elseS =>
        cases ifS with
        | obj _ => rfl
        | bool b =>
          cases b with
          | false => rfl
          | true =>
            simp only [evalFastNoAnnot_obj_unfold, ha, hi, ht, evalFastNoAnnot_bool,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
    | some thenS =>
      cases he : o.«else» with
      | some _ =>
        cases ifS with
        | obj _ => rfl
        | bool b => cases b <;> rfl
      | none =>
        cases ifS with
        | obj _ => rfl
        | bool b =>
          cases b with
          | true => rfl
          | false =>
            simp only [evalFastNoAnnot_obj_unfold, ha, hi, he, evalFastNoAnnot_bool,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl

private theorem isTrivialObj_except_not_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {sn : Schema}
    (htriv : isTrivialObj { o with «not» := none } = true) (hnot : o.«not» = some sn) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v = !(evalFastNoAnnot vocabs sn v) := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, _⟩, h23⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases v <;> simp [ha, hnot, h19, h20, h21, h23, h24, h25, h26, h27, h28, h29, h30, h31]

private theorem isTrivialObj_except_allOf_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema}
    (htriv : isTrivialObj { o with allOf := none } = true) (hall : o.allOf = some [s]) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v = evalFastNoAnnot vocabs s v := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, _⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases v <;> simp [ha, hall, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]

private theorem isTrivialObj_except_anyOf_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema}
    (htriv : isTrivialObj { o with anyOf := none } = true) (hany : o.anyOf = some [s]) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v = evalFastNoAnnot vocabs s v := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, _⟩, h21⟩, h22⟩, h23⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases v <;> simp [ha, hany, h19, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]

private theorem isTrivialObj_except_oneOf_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema}
    (htriv : isTrivialObj { o with oneOf := none } = true) (hone : o.oneOf = some [s]) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v = evalFastNoAnnot vocabs s v := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, _⟩, h22⟩, h23⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases v <;> (simp [ha, hone, h19, h20, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]; cases evalFastNoAnnot vocabs s _ <;> rfl)

private theorem isTrivialObj_except_if_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {b : Bool}
    (htriv : isTrivialObj { o with «if» := none } = true) (hif : o.«if» = some (.bool b)) (v : Value) :
    evalFastNoAnnot vocabs (.obj o) v =
      (if b then match o.«then» with | none => true | some t => evalFastNoAnnot vocabs t v
       else match o.«else» with | none => true | some e => evalFastNoAnnot vocabs e v) := by
  unfold isTrivialObj at htriv
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htriv
  rcases htriv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, _⟩, h24⟩,
    h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
  rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
  have hval : evalValidationB vocabs o v = true := by
    unfold evalValidationB
    cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
  rw [hval]
  cases v <;> (simp [ha, hif, evalFastNoAnnot_bool, h19, h20, h21, h22, h24, h25, h26, h27, h28, h29, h30, h31]; rfl)

private theorem collapseDoubleNot?_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema} (h : collapseDoubleNot? o = some s) (v : Value) :
    evalFastNoAnnot vocabs s v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseDoubleNot? at h
  cases hn : o.«not» with
  | none => simp [hn] at h
  | some sn =>
    cases sn with
    | bool _ => simp [hn] at h
    | obj inner =>
      simp only [hn] at h
      split at h
      · rename_i htr
        simp only [Bool.and_eq_true] at htr
        rw [isTrivialObj_except_not_evalFast ha htr.1 hn v,
            isTrivialObj_except_not_evalFast ha htr.2 h v, Bool.not_not]
      · cases h

private theorem collapseSingletonAllOf?_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema} (h : collapseSingletonAllOf? o = some s) (v : Value) :
    evalFastNoAnnot vocabs s v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseSingletonAllOf? at h
  cases ha1 : o.allOf with
  | none => simp [ha1] at h
  | some ss =>
    cases ss with
    | nil => simp [ha1] at h
    | cons x rest =>
      cases rest with
      | cons _ _ => simp [ha1] at h
      | nil =>
        simp only [ha1] at h
        split at h
        · rename_i htr; injection h with he; subst he
          exact (isTrivialObj_except_allOf_evalFast ha htr ha1 v).symm
        · cases h

private theorem collapseSingletonAnyOf?_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema} (h : collapseSingletonAnyOf? o = some s) (v : Value) :
    evalFastNoAnnot vocabs s v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseSingletonAnyOf? at h
  cases ha1 : o.anyOf with
  | none => simp [ha1] at h
  | some ss =>
    cases ss with
    | nil => simp [ha1] at h
    | cons x rest =>
      cases rest with
      | cons _ _ => simp [ha1] at h
      | nil =>
        simp only [ha1] at h
        split at h
        · rename_i htr; injection h with he; subst he
          exact (isTrivialObj_except_anyOf_evalFast ha htr ha1 v).symm
        · cases h

private theorem collapseSingletonOneOf?_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema} (h : collapseSingletonOneOf? o = some s) (v : Value) :
    evalFastNoAnnot vocabs s v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseSingletonOneOf? at h
  cases ha1 : o.oneOf with
  | none => simp [ha1] at h
  | some ss =>
    cases ss with
    | nil => simp [ha1] at h
    | cons x rest =>
      cases rest with
      | cons _ _ => simp [ha1] at h
      | nil =>
        simp only [ha1] at h
        split at h
        · rename_i htr; injection h with he; subst he
          exact (isTrivialObj_except_oneOf_evalFast ha htr ha1 v).symm
        · cases h

private theorem collapseConstIte?_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    {o : SchemaObj} {s : Schema} (h : collapseConstIte? o = some s) (v : Value) :
    evalFastNoAnnot vocabs s v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseConstIte? at h
  cases hi : o.«if» with
  | none => simp [hi] at h
  | some ifS =>
    cases ifS with
    | obj _ => simp [hi] at h
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => simp [hi, ht] at h
        | some t =>
          simp only [hi, ht] at h
          split at h
          · rename_i htr; injection h with he; subst he
            have := isTrivialObj_except_if_evalFast ha htr hi v
            simp [ht] at this; exact this.symm
          · cases h
      | false =>
        cases he : o.«else» with
        | none => simp [hi, he] at h
        | some e =>
          simp only [hi, he] at h
          split at h
          · rename_i htr; injection h with heq; subst heq
            have := isTrivialObj_except_if_evalFast ha htr hi v
            simp [he] at this; exact this.symm
          · cases h

private theorem collapseWrapperObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (collapseWrapperObj o) v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold collapseWrapperObj
  cases h : isTrivialObj o with
  | true => simp [evalFastNoAnnot_bool, isTrivialObj_evalFast_true vocabs h v]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : collapseDoubleNot? o with
    | some s => exact collapseDoubleNot?_evalFast ha h1 v
    | none =>
      cases h2 : collapseSingletonAllOf? o with
      | some s => exact collapseSingletonAllOf?_evalFast ha h2 v
      | none =>
        cases h3 : collapseSingletonAnyOf? o with
        | some s => exact collapseSingletonAnyOf?_evalFast ha h3 v
        | none =>
          cases h4 : collapseSingletonOneOf? o with
          | some s => exact collapseSingletonOneOf?_evalFast ha h4 v
          | none =>
            cases h5 : collapseConstIte? o with
            | some s => exact collapseConstIte?_evalFast ha h5 v
            | none => rfl

theorem simplifyBoolObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (simplifyBoolObj o) v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold simplifyBoolObj
  have h1 := simplifyNotObj_evalFast_eq ha o v
  cases hn : simplifyNotObj o with
  | none => dsimp only; simpa [hn] using h1
  | some o1 =>
    dsimp only; simp only [hn] at h1; rw [← h1]
    have h2 := simplifyAllOfObj_evalFast_eq ha o1 v
    cases ha1 : simplifyAllOfObj o1 with
    | none => dsimp only; simpa [ha1] using h2
    | some o2 =>
      dsimp only; simp only [ha1] at h2; rw [← h2]
      have h3 := simplifyAnyOfObj_evalFast_eq ha o2 v
      cases ha2 : simplifyAnyOfObj o2 with
      | none => dsimp only; simpa [ha2] using h3
      | some o3 =>
        dsimp only; simp only [ha2] at h3; rw [← h3]
        have h4 := simplifyOneOfObj_evalFast_eq ha o3 v
        cases ha3 : simplifyOneOfObj o3 with
        | none => dsimp only; simpa [ha3] using h4
        | some o4 =>
          dsimp only; simp only [ha3] at h4
          rw [← h4, collapseWrapperObj_evalFast_eq ha, simplifyIteObj_evalFast_eq ha]

theorem simplifyBoolLocal_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplifyBoolLocal s) v = evalFastNoAnnot vocabs s v := by
  cases s with
  | bool _ => rfl
  | obj o => exact simplifyBoolObj_evalFast_eq ha o v

/-! ### 4. Generic Bottom-Up Schema Transformer & Preservation Theorems -/

def optMapH {α β : Type} : (x : Option α) → (∀ a, x = some a → β) → Option β
  | none, _ => none
  | some a, f => some (f a rfl)

theorem optMapH_eq {α β : Type} (x : Option α) (f : α → β) :
    optMapH x (fun a _ => f a) = x.map f := by
  cases x <;> rfl

def listMapH {α β : Type} : (xs : List α) → (∀ x ∈ xs, β) → List β
  | [], _ => []
  | x :: rest, f => f x List.mem_cons_self :: listMapH rest (fun y hy => f y (List.mem_cons_of_mem _ hy))

theorem listMapH_eq {α β : Type} (xs : List α) (f : α → β) :
    listMapH xs (fun x _ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listMapH, ih]

/-- Recursively apply a local transformation `f` bottom-up to every subschema of `s`. -/
def bottomUp (f : Schema → Schema) : Schema → Schema
  | .bool b => f (.bool b)
  | .obj o =>
    let o' : SchemaObj :=
      { o with
        allOf := optMapH o.allOf fun ss h =>
          listMapH ss fun sub hm => have := obj_size_allOf_lt h hm; bottomUp f sub
        anyOf := optMapH o.anyOf fun ss h =>
          listMapH ss fun sub hm => have := obj_size_anyOf_lt h hm; bottomUp f sub
        oneOf := optMapH o.oneOf fun ss h =>
          listMapH ss fun sub hm => have := obj_size_oneOf_lt h hm; bottomUp f sub
        «not» := optMapH o.«not» fun sub h => have := obj_size_not_lt h; bottomUp f sub
        «if» := optMapH o.«if» fun sub h => have := obj_size_if_lt h; bottomUp f sub
        «then» := optMapH o.«then» fun sub h => have := obj_size_then_lt h; bottomUp f sub
        «else» := optMapH o.«else» fun sub h => have := obj_size_else_lt h; bottomUp f sub
        dependentSchemas := optMapH o.dependentSchemas fun ps h =>
          listMapH ps fun p hm => have := obj_size_dep_lt h hm; (p.1, bottomUp f p.2)
        prefixItems := optMapH o.prefixItems fun ss h =>
          listMapH ss fun sub hm => have := obj_size_prefix_lt h hm; bottomUp f sub
        items := optMapH o.items fun sub h => have := obj_size_items_lt h; bottomUp f sub
        contains := optMapH o.contains fun sub h => have := obj_size_contains_lt h; bottomUp f sub
        properties := optMapH o.properties fun ps h =>
          listMapH ps fun p hm => have := obj_size_props_lt h hm; (p.1, bottomUp f p.2)
        patternProperties := optMapH o.patternProperties fun ps h =>
          listMapH ps fun p hm => have := obj_size_patProps_lt h hm; (p.1, bottomUp f p.2)
        additionalProperties := optMapH o.additionalProperties fun sub h => have := obj_size_addProps_lt h; bottomUp f sub
        propertyNames := optMapH o.propertyNames fun sub h => have := obj_size_propNames_lt h; bottomUp f sub }
    f (.obj o')
termination_by s => s.size

theorem bottomUp_bool (f : Schema → Schema) (b : Bool) :
    bottomUp f (.bool b) = f (.bool b) := by
  rw [bottomUp.eq_def]

theorem bottomUp_obj_unfold (f : Schema → Schema) (o : SchemaObj) :
    bottomUp f (.obj o) =
      f (.obj { o with
        allOf := o.allOf.map (List.map (bottomUp f))
        anyOf := o.anyOf.map (List.map (bottomUp f))
        oneOf := o.oneOf.map (List.map (bottomUp f))
        «not» := o.«not».map (bottomUp f)
        «if» := o.«if».map (bottomUp f)
        «then» := o.«then».map (bottomUp f)
        «else» := o.«else».map (bottomUp f)
        dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, bottomUp f p.2))
        prefixItems := o.prefixItems.map (List.map (bottomUp f))
        items := o.items.map (bottomUp f)
        contains := o.contains.map (bottomUp f)
        properties := o.properties.map (List.map fun p => (p.1, bottomUp f p.2))
        patternProperties := o.patternProperties.map (List.map fun p => (p.1, bottomUp f p.2))
        additionalProperties := o.additionalProperties.map (bottomUp f)
        propertyNames := o.propertyNames.map (bottomUp f) }) := by
  rw [bottomUp.eq_def]
  simp only [optMapH_eq, listMapH_eq]

private theorem prefixItemsFast_map {g : Schema → Schema} {eval : Schema → Value → Bool}
    (ps : List Schema) (xs : List Value)
    (heq : ∀ s ∈ ps, ∀ x, eval (g s) x = eval s x) :
    prefixItemsFast eval (ps.map g) xs = prefixItemsFast eval ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    cases xs with
    | nil => rfl
    | cons x rxs =>
      simp only [List.map_cons, prefixItemsFast]
      rw [heq p List.mem_cons_self x, ih rxs (fun s hs => heq s (List.mem_cons_of_mem _ hs))]

private theorem list_all_map_eq {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.all_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem list_any_map_eq {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.any_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem list_countP_map_eq {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (q : α → Bool)
    (heq : ∀ x ∈ xs, p (g x) = q x) :
    (xs.map g).countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.countP_cons]
    rw [heq x List.mem_cons_self, ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))]

private theorem list_any_fst_map_snd {α β γ : Type} (xs : List (α × β)) (g : β → γ) (p : α → Bool) :
    (xs.map fun kv => (kv.1, g kv.2)).any (fun kv => p kv.1) = xs.any (fun kv => p kv.1) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

/--
**Generic Bottom-Up Correctness Theorem**:
If a local pass `f` preserves `evalFastNoAnnot vocabs`, then `bottomUp f` preserves
`evalFastNoAnnot vocabs` on EVERY schema and EVERY instance!
-/
theorem bottomUp_evalFast_eq {vocabs : Vocabularies} {f : Schema → Schema}
    (hf : ∀ s v, evalFastNoAnnot vocabs (f s) v = evalFastNoAnnot vocabs s v)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (bottomUp f s) v = evalFastNoAnnot vocabs s v := by
  have hstrong : ∀ (n : Nat) (s : Schema) (v : Value), s.size ≤ n →
      evalFastNoAnnot vocabs (bottomUp f s) v = evalFastNoAnnot vocabs s v := by
    intro n
    induction n with
    | zero => intro s _ hle; have := Schema.size_pos s; omega
    | succ k ih =>
      intro s v hle
      cases s with
      | bool b =>
        rw [bottomUp.eq_def]
        exact hf (.bool b) v
      | obj o =>
        rw [bottomUp_obj_unfold, hf, evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold]
        have hsub : ∀ (sub : Schema) (w : Value), sub.size < (Schema.obj o).size →
            evalFastNoAnnot vocabs (bottomUp f sub) w = evalFastNoAnnot vocabs sub w :=
          fun sub w hlt => ih sub w (by omega)
        -- `evalValidationFast` does not inspect subschemas, so it is definitionally equal!
        congr 1
        cases vocabs.applicator
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hand : ∀ {a b c d : Bool}, a = b → c = d → (a && c) = (b && d) := fun h1 h2 => by rw [h1, h2]
          apply hand
          · apply hand
            · apply hand
              · apply hand
                · apply hand
                  · -- allOf
                    cases h : o.allOf with
                    | none => rfl
                    | some subs =>
                      exact list_all_map_eq subs (bottomUp f) _ _ fun sub hm => hsub sub v (obj_size_allOf_lt h hm)
                  · -- anyOf
                    cases h : o.anyOf with
                    | none => rfl
                    | some subs =>
                      exact list_any_map_eq subs (bottomUp f) _ _ fun sub hm => hsub sub v (obj_size_anyOf_lt h hm)
                · -- oneOf
                  cases h : o.oneOf with
                  | none => rfl
                  | some subs =>
                    dsimp only [Option.map]
                    rw [list_countP_map_eq subs (bottomUp f) _ _ fun sub hm => hsub sub v (obj_size_oneOf_lt h hm)]
              · -- not
                cases h : o.«not» with
                | none => rfl
                | some sub =>
                  dsimp only [Option.map]; rw [hsub sub v (obj_size_not_lt h)]
            · -- if/then/else
              cases hi : o.«if» with
              | none => rfl
              | some ifS =>
                dsimp only [Option.map]
                rw [hsub ifS v (obj_size_if_lt hi)]
                cases evalFastNoAnnot vocabs ifS v with
                | true =>
                  simp only [↓reduceIte]
                  cases ht : o.«then» with
                  | none => rfl
                  | some s => exact hsub s v (obj_size_then_lt ht)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases he : o.«else» with
                  | none => rfl
                  | some s => exact hsub s v (obj_size_else_lt he)
          · -- value-type dispatched applicators
            cases v with
            | null | bool _ | num _ | str _ => rfl
            | arr xs =>
              apply hand
              · apply hand
                · -- prefixItems
                  cases h : o.prefixItems with
                  | none => rfl
                  | some ps =>
                    exact prefixItemsFast_map ps xs fun sub hm x => hsub sub x (obj_size_prefix_lt h hm)
                · -- items
                  cases h : o.items with
                  | none => rfl
                  | some itemsS =>
                    dsimp only [Option.map]
                    cases o.prefixItems <;>
                      · dsimp only
                        try rw [List.length_map]
                        congr 1; funext x; exact hsub itemsS x (obj_size_items_lt h)
              · -- contains
                cases h : o.contains with
                | none => rfl
                | some contS =>
                  dsimp only [Option.map]
                  have hfn : evalFastNoAnnot vocabs (bottomUp f contS) = evalFastNoAnnot vocabs contS :=
                    funext fun x => hsub contS x (obj_size_contains_lt h)
                  rw [hfn]
            | obj fs =>
              apply hand
              · apply hand
                · apply hand
                  · apply hand
                    · -- dependentSchemas
                      cases h : o.dependentSchemas with
                      | none => rfl
                      | some deps =>
                        exact list_all_map_eq deps (fun p => (p.1, bottomUp f p.2)) _ _ fun ⟨k, sub⟩ hm => by
                          dsimp only; split
                          · exact hsub sub (.obj fs) (obj_size_dep_lt h hm)
                          · rfl
                    · -- properties
                      cases h : o.properties with
                      | none => rfl
                      | some props =>
                        exact list_all_map_eq props (fun p => (p.1, bottomUp f p.2)) _ _ fun ⟨k, sub⟩ hm => by
                          dsimp only; cases Value.lookupField fs k with
                          | none => rfl
                          | some val => exact hsub sub val (obj_size_props_lt h hm)
                  · -- patternProperties
                    cases h : o.patternProperties with
                    | none => rfl
                    | some patProps =>
                      exact list_all_map_eq patProps (fun p => (p.1, bottomUp f p.2)) _ _ fun ⟨pat, sub⟩ hm => by
                        dsimp only; congr 1; funext ⟨k, val⟩; split
                        · exact hsub sub val (obj_size_patProps_lt h hm)
                        · rfl
                · -- additionalProperties
                  cases h : o.additionalProperties with
                  | none => rfl
                  | some addS =>
                    dsimp only [Option.map]
                    congr 1; funext ⟨k, val⟩
                    cases o.properties <;> cases o.patternProperties <;>
                      · simp only [Option.getD, List.any_map, Function.comp_def]
                        split
                        · rfl
                        · exact hsub addS val (obj_size_addProps_lt h)
              · -- propertyNames
                cases h : o.propertyNames with
                | none => rfl
                | some pnS =>
                  dsimp only [Option.map]
                  congr 1; funext ⟨k, _⟩; exact hsub pnS (.str k) (obj_size_propNames_lt h)
  exact hstrong s.size s v (Nat.le_refl _)

/-! ### 5. Preservation of `mayNeedAnnotations = false` and `noVocabSwitch = true` -/

private theorem listMayNeed_false_iff (ss : List Schema) :
    Schema.listMayNeed ss = false ↔ ∀ s ∈ ss, s.mayNeedAnnotations = false := by
  induction ss with
  | nil => simp [Schema.listMayNeed]
  | cons x rest ih =>
    simp [Schema.listMayNeed, Bool.or_eq_false_iff, ih]

private theorem assocMayNeed_false_iff (ps : List (String × Schema)) :
    Schema.assocMayNeed ps = false ↔ ∀ k s, (k, s) ∈ ps → s.mayNeedAnnotations = false := by
  induction ps with
  | nil => simp [Schema.assocMayNeed]
  | cons p rest ih =>
    rcases p with ⟨k0, s0⟩
    simp only [Schema.assocMayNeed, Bool.or_eq_false_iff, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩ k s (⟨_, rfl⟩ | hm)
      · exact h1
      · exact h2 k s hm
    · intro h
      exact ⟨h k0 s0 (Or.inl ⟨rfl, rfl⟩), fun k s hm => h k s (Or.inr hm)⟩

private theorem listMayNeed_filter {ss : List Schema} (p : Schema → Bool)
    (h : Schema.listMayNeed ss = false) : Schema.listMayNeed (ss.filter p) = false := by
  rw [listMayNeed_false_iff] at h ⊢
  intro s hs
  exact h s (List.mem_filter.mp hs).1

private theorem listMayNeed_map {f : Schema → Schema} {ss : List Schema}
    (h : ∀ s ∈ ss, (f s).mayNeedAnnotations = false) :
    Schema.listMayNeed (ss.map f) = false := by
  rw [listMayNeed_false_iff]
  intro s hs
  rcases List.mem_map.mp hs with ⟨s0, hm, rfl⟩
  exact h s0 hm

private theorem assocMayNeed_map {f : Schema → Schema} {ps : List (String × Schema)}
    (h : ∀ k s, (k, s) ∈ ps → (f s).mayNeedAnnotations = false) :
    Schema.assocMayNeed (ps.map fun p => (p.1, f p.2)) = false := by
  rw [assocMayNeed_false_iff]
  intro k s hs
  rcases List.mem_map.mp hs with ⟨⟨k0, s0⟩, hm, heq⟩
  cases heq
  exact h k0 s0 hm

private theorem optMayNeed_map {f : Schema → Schema} {x : Option Schema}
    (h : ∀ s, x = some s → (f s).mayNeedAnnotations = false) :
    Schema.optMayNeed (x.map f) = false := by
  cases x with
  | none => rfl
  | some s => exact h s rfl

private theorem optListMayNeed_map {f : Schema → Schema} {x : Option (List Schema)}
    (h : ∀ ss, x = some ss → ∀ s ∈ ss, (f s).mayNeedAnnotations = false) :
    Schema.optListMayNeed (x.map (List.map f)) = false := by
  cases x with
  | none => rfl
  | some ss => exact listMayNeed_map (h ss rfl)

private theorem optAssocMayNeed_map {f : Schema → Schema} {x : Option (List (String × Schema))}
    (h : ∀ ps, x = some ps → ∀ k s, (k, s) ∈ ps → (f s).mayNeedAnnotations = false) :
    Schema.optAssocMayNeed (x.map (List.map fun p => (p.1, f p.2))) = false := by
  cases x with
  | none => rfl
  | some ps => exact assocMayNeed_map (h ps rfl)

private theorem obj_mayNeed_eq (o : SchemaObj) :
    (Schema.obj o).mayNeedAnnotations =
      (o.unevaluatedItems.isSome || o.unevaluatedProperties.isSome || o.ref.isSome || o.dynamicRef.isSome ||
       Schema.optListMayNeed o.allOf || Schema.optListMayNeed o.anyOf || Schema.optListMayNeed o.oneOf ||
       Schema.optMayNeed o.«not» || Schema.optMayNeed o.«if» || Schema.optMayNeed o.«then» ||
       Schema.optMayNeed o.«else» || Schema.optAssocMayNeed o.dependentSchemas ||
       Schema.optListMayNeed o.prefixItems || Schema.optMayNeed o.items || Schema.optMayNeed o.contains ||
       Schema.optAssocMayNeed o.properties || Schema.optAssocMayNeed o.patternProperties ||
       Schema.optMayNeed o.additionalProperties || Schema.optMayNeed o.propertyNames) := by
  cases o; rfl

theorem tightenBoundsLocal_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (tightenBoundsLocal s).mayNeedAnnotations = false := by
  cases s with
  | bool _ => exact h
  | obj o =>
    dsimp only [tightenBoundsLocal]
    split
    · rfl
    · rw [obj_mayNeed_eq] at h ⊢; exact h

theorem pruneDeadKeywordsLocal_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (pruneDeadKeywordsLocal s).mayNeedAnnotations = false := by
  cases s with
  | bool _ => exact h
  | obj o =>
    dsimp only [pruneDeadKeywordsLocal, pruneDeadKeywordsObj]
    cases o.«type» with
    | none => exact h
    | some ts =>
      rw [obj_mayNeed_eq] at h ⊢
      simp only [Bool.or_eq_false_iff] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
        h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals split <;> first | assumption | rfl

theorem simplifyBoolLocal_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (simplifyBoolLocal s).mayNeedAnnotations = false := by
  cases s with
  | bool _ => exact h
  | obj o =>
    have hnot : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        ∀ o', simplifyNotObj o = some o' → (Schema.obj o').mayNeedAnnotations = false := by
      intro o ho o' hstep
      unfold simplifyNotObj at hstep
      cases hn : o.«not» with
      | none => simp [hn] at hstep; subst hstep; exact ho
      | some sn =>
        cases sn with
        | obj _ => simp [hn] at hstep; subst hstep; exact ho
        | bool b =>
          cases b with
          | true => simp [hn] at hstep
          | false =>
            simp [hn] at hstep; subst hstep
            rw [obj_mayNeed_eq] at ho ⊢
            simp only [Bool.or_eq_false_iff] at ho ⊢
            rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, rfl⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
    have hall : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        ∀ o', simplifyAllOfObj o = some o' → (Schema.obj o').mayNeedAnnotations = false := by
      intro o ho o' hstep
      unfold simplifyAllOfObj at hstep
      cases ha : o.allOf with
      | none => simp [ha] at hstep; subst hstep; exact ho
      | some subs =>
        simp only [ha] at hstep
        split at hstep
        · cases hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          rw [obj_mayNeed_eq] at ho ⊢
          simp only [Bool.or_eq_false_iff] at ho ⊢
          rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          rw [ha] at h5
          split
          · rfl
          · exact listMayNeed_filter _ h5
    have hany : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        ∀ o', simplifyAnyOfObj o = some o' → (Schema.obj o').mayNeedAnnotations = false := by
      intro o ho o' hstep
      unfold simplifyAnyOfObj at hstep
      cases ha : o.anyOf with
      | none => simp [ha] at hstep; subst hstep; exact ho
      | some subs =>
        simp only [ha] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          rw [obj_mayNeed_eq] at ho ⊢
          simp only [Bool.or_eq_false_iff] at ho ⊢
          rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, rfl⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
        · split at hstep
          · cases hstep
          · simp only [Option.some.injEq] at hstep; subst hstep
            rw [obj_mayNeed_eq] at ho ⊢
            simp only [Bool.or_eq_false_iff] at ho ⊢
            rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩, h7⟩, h8⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            rw [ha] at h6
            exact listMayNeed_filter _ h6
    have hone : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        ∀ o', simplifyOneOfObj o = some o' → (Schema.obj o').mayNeedAnnotations = false := by
      intro o ho o' hstep
      unfold simplifyOneOfObj at hstep
      cases ha : o.oneOf with
      | none => simp [ha] at hstep; subst hstep; exact ho
      | some subs =>
        simp only [ha] at hstep
        split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · simp only [Option.some.injEq] at hstep; subst hstep
            rw [obj_mayNeed_eq] at ho ⊢
            simp only [Bool.or_eq_false_iff] at ho ⊢
            rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, h8⟩, h9⟩, h10⟩,
              h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            rw [ha] at h7
            exact listMayNeed_filter _ h7
    have hite : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        (Schema.obj (simplifyIteObj o)).mayNeedAnnotations = false := by
      intro o ho
      have hdrop : (Schema.obj { o with «if» := none, «then» := none, «else» := none }).mayNeedAnnotations = false := by
        rw [obj_mayNeed_eq] at ho ⊢
        simp only [Bool.or_eq_false_iff] at ho ⊢
        rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, _⟩,
          _⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, rfl⟩, rfl⟩, rfl⟩,
          h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
      unfold simplifyIteObj
      cases hi : o.«if» with
      | none => exact ho
      | some ifS =>
        cases ht : o.«then» with
        | none =>
          cases he : o.«else» with
          | none => exact hdrop
          | some elseS =>
            cases ifS with
            | obj _ => exact ho
            | bool b =>
              cases b with
              | false => exact ho
              | true => exact hdrop
        | some thenS =>
          cases he : o.«else» with
          | some _ =>
            cases ifS with
            | obj _ => exact ho
            | bool b => cases b <;> exact ho
          | none =>
            cases ifS with
            | obj _ => exact ho
            | bool b =>
              cases b with
              | true => exact ho
              | false => exact hdrop
    have hwrap : ∀ o, (Schema.obj o).mayNeedAnnotations = false →
        (collapseWrapperObj o).mayNeedAnnotations = false := by
      intro o ho
      have hfields := ho
      rw [obj_mayNeed_eq] at hfields
      simp only [Bool.or_eq_false_iff] at hfields
      rcases hfields with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAll⟩, hAny⟩, hOne⟩, hNot⟩, _⟩, hThen⟩,
        hElse⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      unfold collapseWrapperObj
      split
      · rfl
      · cases hd : collapseDoubleNot? o with
        | some s =>
          unfold collapseDoubleNot? at hd
          cases hn : o.«not» with
          | none => simp [hn] at hd
          | some sn =>
            cases sn with
            | bool _ => simp [hn] at hd
            | obj inner =>
              simp only [hn] at hd; split at hd
              · rw [hn] at hNot; simp only [Schema.optMayNeed] at hNot
                rw [obj_mayNeed_eq] at hNot; simp only [Bool.or_eq_false_iff] at hNot
                have hin := hNot.1.1.1.1.1.1.1.1.1.1.1.2
                rw [hd] at hin; exact hin
              · cases hd
        | none =>
          cases ha : collapseSingletonAllOf? o with
          | some s =>
            unfold collapseSingletonAllOf? at ha
            cases h1 : o.allOf with
            | none => simp [h1] at ha
            | some ss =>
              cases ss with
              | nil => simp [h1] at ha
              | cons x rest =>
                cases rest with
                | cons _ _ => simp [h1] at ha
                | nil =>
                  simp only [h1] at ha; split at ha
                  · injection ha with he; subst he
                    rw [h1] at hAll; simp [Schema.optListMayNeed, Schema.listMayNeed] at hAll; exact hAll
                  · cases ha
          | none =>
            cases hy : collapseSingletonAnyOf? o with
            | some s =>
              unfold collapseSingletonAnyOf? at hy
              cases h1 : o.anyOf with
              | none => simp [h1] at hy
              | some ss =>
                cases ss with
                | nil => simp [h1] at hy
                | cons x rest =>
                  cases rest with
                  | cons _ _ => simp [h1] at hy
                  | nil =>
                    simp only [h1] at hy; split at hy
                    · injection hy with he; subst he
                      rw [h1] at hAny; simp [Schema.optListMayNeed, Schema.listMayNeed] at hAny; exact hAny
                    · cases hy
            | none =>
              cases ho1 : collapseSingletonOneOf? o with
              | some s =>
                unfold collapseSingletonOneOf? at ho1
                cases h1 : o.oneOf with
                | none => simp [h1] at ho1
                | some ss =>
                  cases ss with
                  | nil => simp [h1] at ho1
                  | cons x rest =>
                    cases rest with
                    | cons _ _ => simp [h1] at ho1
                    | nil =>
                      simp only [h1] at ho1; split at ho1
                      · injection ho1 with he; subst he
                        rw [h1] at hOne; simp [Schema.optListMayNeed, Schema.listMayNeed] at hOne; exact hOne
                      · cases ho1
              | none =>
                cases hi : collapseConstIte? o with
                | some s =>
                  unfold collapseConstIte? at hi
                  cases hif : o.«if» with
                  | none => simp [hif] at hi
                  | some ifS =>
                    cases ifS with
                    | obj _ => simp [hif] at hi
                    | bool b =>
                      cases b with
                      | true =>
                        cases ht : o.«then» with
                        | none => simp [hif, ht] at hi
                        | some t =>
                          simp only [hif, ht] at hi; split at hi
                          · injection hi with he; subst he; rw [ht] at hThen; exact hThen
                          · cases hi
                      | false =>
                        cases he' : o.«else» with
                        | none => simp [hif, he'] at hi
                        | some e =>
                          simp only [hif, he'] at hi; split at hi
                          · injection hi with heq; subst heq; rw [he'] at hElse; exact hElse
                          · cases hi
                | none => exact ho
    dsimp only [simplifyBoolLocal, simplifyBoolObj]
    cases h1 : simplifyNotObj o with
    | none => rfl
    | some o1 =>
      dsimp only
      have ho1 := hnot o h o1 h1
      cases h2 : simplifyAllOfObj o1 with
      | none => rfl
      | some o2 =>
        dsimp only
        have ho2 := hall o1 ho1 o2 h2
        cases h3 : simplifyAnyOfObj o2 with
        | none => rfl
        | some o3 =>
          dsimp only
          have ho3 := hany o2 ho2 o3 h3
          cases h4 : simplifyOneOfObj o3 with
          | none => rfl
          | some o4 =>
            dsimp only
            exact hwrap _ (hite o4 (hone o3 ho3 o4 h4))

theorem bottomUp_preserves_mayNeed {f : Schema → Schema}
    (hf : ∀ s, s.mayNeedAnnotations = false → (f s).mayNeedAnnotations = false)
    (s : Schema) (h : s.mayNeedAnnotations = false) :
    (bottomUp f s).mayNeedAnnotations = false := by
  have hstrong : ∀ (n : Nat) (s : Schema), s.size ≤ n →
      s.mayNeedAnnotations = false → (bottomUp f s).mayNeedAnnotations = false := by
    intro n
    induction n with
    | zero => intro s hle _; have := Schema.size_pos s; omega
    | succ k ih =>
      intro s hle hs
      cases s with
      | bool b => rw [bottomUp.eq_def]; exact hf (.bool b) hs
      | obj o =>
        rw [bottomUp_obj_unfold]
        apply hf
        rw [obj_mayNeed_eq] at hs ⊢
        simp only [Bool.or_eq_false_iff] at hs ⊢
        rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
          h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
        have hsub : ∀ sub, sub.mayNeedAnnotations = false → sub.size < (Schema.obj o).size →
            (bottomUp f sub).mayNeedAnnotations = false :=
          fun sub hm hlt => ih sub (by omega) hm
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact optListMayNeed_map fun ss he sub hm => hsub sub ((listMayNeed_false_iff ss).mp (by rw [he] at h5; exact h5) sub hm) (obj_size_allOf_lt he hm)
        · exact optListMayNeed_map fun ss he sub hm => hsub sub ((listMayNeed_false_iff ss).mp (by rw [he] at h6; exact h6) sub hm) (obj_size_anyOf_lt he hm)
        · exact optListMayNeed_map fun ss he sub hm => hsub sub ((listMayNeed_false_iff ss).mp (by rw [he] at h7; exact h7) sub hm) (obj_size_oneOf_lt he hm)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h8; exact h8) (obj_size_not_lt he)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h9; exact h9) (obj_size_if_lt he)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h10; exact h10) (obj_size_then_lt he)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h11; exact h11) (obj_size_else_lt he)
        · exact optAssocMayNeed_map fun ps he k sub hm => hsub sub ((assocMayNeed_false_iff ps).mp (by rw [he] at h12; exact h12) k sub hm) (obj_size_dep_lt he hm)
        · exact optListMayNeed_map fun ss he sub hm => hsub sub ((listMayNeed_false_iff ss).mp (by rw [he] at h13; exact h13) sub hm) (obj_size_prefix_lt he hm)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h14; exact h14) (obj_size_items_lt he)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h15; exact h15) (obj_size_contains_lt he)
        · exact optAssocMayNeed_map fun ps he k sub hm => hsub sub ((assocMayNeed_false_iff ps).mp (by rw [he] at h16; exact h16) k sub hm) (obj_size_props_lt he hm)
        · exact optAssocMayNeed_map fun ps he k sub hm => hsub sub ((assocMayNeed_false_iff ps).mp (by rw [he] at h17; exact h17) k sub hm) (obj_size_patProps_lt he hm)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h18; exact h18) (obj_size_addProps_lt he)
        · exact optMayNeed_map fun sub he => hsub sub (by rw [he] at h19; exact h19) (obj_size_propNames_lt he)
  exact hstrong s.size s (Nat.le_refl _) h

-- Preservation of `noSubVocabSwitch` and `noVocabSwitch`

private theorem list_all_filter_true {α : Type} {p q : α → Bool} {xs : List α}
    (h : xs.all q = true) : (xs.filter p).all q = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  exact h x (List.mem_filter.mp hx).1

private theorem tightenBoundsLocal_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (tightenBoundsLocal s) = true := by
  cases s with
  | bool _ => rfl
  | obj o =>
    dsimp only [tightenBoundsLocal]
    split
    · rfl
    · exact h

private theorem tightenBoundsLocal_preserves_noVocab (s : Schema) (h : noVocabSwitch s = true) :
    noVocabSwitch (tightenBoundsLocal s) = true := by
  cases s with
  | bool b => exact noVocabSwitch_bool b
  | obj o =>
    dsimp only [tightenBoundsLocal]
    split
    · exact noVocabSwitch_bool false
    · rw [noVocabSwitch_obj_unfold] at h ⊢; exact h

private theorem pruneDeadKeywordsLocal_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (pruneDeadKeywordsLocal s) = true := by
  cases s with
  | bool _ => rfl
  | obj o =>
    dsimp only [pruneDeadKeywordsLocal, pruneDeadKeywordsObj]
    cases o.«type» with
    | none => exact h
    | some ts =>
      unfold noSubVocabSwitch at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals split <;> first | assumption | rfl

private theorem pruneDeadKeywordsLocal_preserves_noVocab (s : Schema) (h : noVocabSwitch s = true) :
    noVocabSwitch (pruneDeadKeywordsLocal s) = true := by
  cases s with
  | bool b => exact noVocabSwitch_bool b
  | obj o =>
    rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at h
    have hsub := pruneDeadKeywordsLocal_preserves_noSub (.obj o) h.2
    dsimp only [pruneDeadKeywordsLocal] at hsub ⊢
    rw [noVocabSwitch_obj_unfold, Bool.and_eq_true]
    refine ⟨?_, hsub⟩
    dsimp only [pruneDeadKeywordsObj]
    cases o.«type» <;> exact h.1

private theorem simplifyBoolLocal_preserves_noSub_and_noVocab (o : SchemaObj)
    (h : noSubVocabSwitch (.obj o) = true) :
    noSubVocabSwitch (simplifyBoolObj o) = true ∧
    (noVocabSwitch (.obj o) = true → noVocabSwitch (simplifyBoolObj o) = true) := by
  have hnot : ∀ o, noSubVocabSwitch (.obj o) = true → ∀ o', simplifyNotObj o = some o' →
      noSubVocabSwitch (.obj o') = true ∧ o'.id = o.id ∧ o'.schemaUri = o.schemaUri := by
    intro o ho o' hs; unfold simplifyNotObj at hs
    cases hn : o.«not» with
    | none => simp [hn] at hs; subst hs; exact ⟨ho, rfl, rfl⟩
    | some sn =>
      cases sn with
      | obj _ => simp [hn] at hs; subst hs; exact ⟨ho, rfl, rfl⟩
      | bool b =>
        cases b with
        | true => simp [hn] at hs
        | false =>
          simp [hn] at hs; subst hs
          refine ⟨?_, rfl, rfl⟩
          unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
          rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have hall : ∀ o, noSubVocabSwitch (.obj o) = true → ∀ o', simplifyAllOfObj o = some o' →
      noSubVocabSwitch (.obj o') = true ∧ o'.id = o.id ∧ o'.schemaUri = o.schemaUri := by
    intro o ho o' hs; unfold simplifyAllOfObj at hs
    cases ha : o.allOf with
    | none => simp [ha] at hs; subst hs; exact ⟨ho, rfl, rfl⟩
    | some subs =>
      simp only [ha] at hs
      split at hs
      · cases hs
      · simp only [Option.some.injEq] at hs; subst hs
        refine ⟨?_, rfl, rfl⟩
        unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
        rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
        rw [ha] at h1; split
        · rfl
        · exact list_all_filter_true h1
  have hany : ∀ o, noSubVocabSwitch (.obj o) = true → ∀ o', simplifyAnyOfObj o = some o' →
      noSubVocabSwitch (.obj o') = true ∧ o'.id = o.id ∧ o'.schemaUri = o.schemaUri := by
    intro o ho o' hs; unfold simplifyAnyOfObj at hs
    cases ha : o.anyOf with
    | none => simp [ha] at hs; subst hs; exact ⟨ho, rfl, rfl⟩
    | some subs =>
      simp only [ha] at hs
      split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        refine ⟨?_, rfl, rfl⟩
        unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
        rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      · split at hs
        · cases hs
        · simp only [Option.some.injEq] at hs; subst hs
          refine ⟨?_, rfl, rfl⟩
          unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
          rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          rw [ha] at h2; exact list_all_filter_true h2
  have hone : ∀ o, noSubVocabSwitch (.obj o) = true → ∀ o', simplifyOneOfObj o = some o' →
      noSubVocabSwitch (.obj o') = true ∧ o'.id = o.id ∧ o'.schemaUri = o.schemaUri := by
    intro o ho o' hs; unfold simplifyOneOfObj at hs
    cases ha : o.oneOf with
    | none => simp [ha] at hs; subst hs; exact ⟨ho, rfl, rfl⟩
    | some subs =>
      simp only [ha] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · simp only [Option.some.injEq] at hs; subst hs
          refine ⟨?_, rfl, rfl⟩
          unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
          rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          rw [ha] at h3; exact list_all_filter_true h3
  have hite : ∀ o, noSubVocabSwitch (.obj o) = true →
      noSubVocabSwitch (.obj (simplifyIteObj o)) = true ∧
      (simplifyIteObj o).id = o.id ∧ (simplifyIteObj o).schemaUri = o.schemaUri := by
    intro o ho
    have hdrop : noSubVocabSwitch (.obj { o with «if» := none, «then» := none, «else» := none }) = true ∧
        ({ o with «if» := none, «then» := none, «else» := none } : SchemaObj).id = o.id ∧
        ({ o with «if» := none, «then» := none, «else» := none } : SchemaObj).schemaUri = o.schemaUri := by
      refine ⟨?_, rfl, rfl⟩
      unfold noSubVocabSwitch at ho ⊢; simp only [Bool.and_eq_true] at ho ⊢
      rcases ho with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩, rfl⟩, rfl⟩,
        h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    unfold simplifyIteObj
    cases hi : o.«if» with
    | none => exact ⟨ho, rfl, rfl⟩
    | some ifS =>
      cases ht : o.«then» with
      | none =>
        cases he : o.«else» with
        | none => exact hdrop
        | some elseS =>
          cases ifS with
          | obj _ => exact ⟨ho, rfl, rfl⟩
          | bool b =>
            cases b with
            | false => exact ⟨ho, rfl, rfl⟩
            | true => exact hdrop
      | some thenS =>
        cases he : o.«else» with
        | some _ =>
          cases ifS with
          | obj _ => exact ⟨ho, rfl, rfl⟩
          | bool b => cases b <;> exact ⟨ho, rfl, rfl⟩
        | none =>
          cases ifS with
          | obj _ => exact ⟨ho, rfl, rfl⟩
          | bool b =>
            cases b with
            | true => exact ⟨ho, rfl, rfl⟩
            | false => exact hdrop
  have hwrap : ∀ o', noSubVocabSwitch (.obj o') = true →
      o'.id = o.id → o'.schemaUri = o.schemaUri →
      noSubVocabSwitch (collapseWrapperObj o') = true ∧
      (noVocabSwitch (.obj o) = true → noVocabSwitch (collapseWrapperObj o') = true) := by
    intro o' ho' hid' hsu'
    have hfields := ho'
    unfold noSubVocabSwitch at hfields
    simp only [Bool.and_eq_true] at hfields
    rcases hfields with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAll, hAny⟩, hOne⟩, hNot⟩, _⟩, hThen⟩, hElse⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    unfold collapseWrapperObj
    split
    · exact ⟨rfl, fun _ => noVocabSwitch_bool true⟩
    · cases hd : collapseDoubleNot? o' with
      | some s =>
        have hnv : noVocabSwitch s = true := by
          unfold collapseDoubleNot? at hd
          cases hn : o'.«not» with
          | none => simp [hn] at hd
          | some sn =>
            cases sn with
            | bool _ => simp [hn] at hd
            | obj inner =>
              simp only [hn] at hd; split at hd
              · rw [hn] at hNot; simp only [optBool] at hNot
                rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at hNot
                have hin := hNot.2
                unfold noSubVocabSwitch at hin; simp only [Bool.and_eq_true] at hin
                have hinN := hin.1.1.1.1.1.1.1.1.1.1.1.2
                rw [hd] at hinN; exact hinN
              · cases hd
        exact ⟨noVocabSwitch_imp_noSub s hnv, fun _ => hnv⟩
      | none =>
        cases ha : collapseSingletonAllOf? o' with
        | some s =>
          have hnv : noVocabSwitch s = true := by
            unfold collapseSingletonAllOf? at ha
            cases h1 : o'.allOf with
            | none => simp [h1] at ha
            | some ss =>
              cases ss with
              | nil => simp [h1] at ha
              | cons x rest =>
                cases rest with
                | cons _ _ => simp [h1] at ha
                | nil =>
                  simp only [h1] at ha; split at ha
                  · injection ha with he; subst he
                    rw [h1] at hAll; simp [optBool] at hAll; exact hAll
                  · cases ha
          exact ⟨noVocabSwitch_imp_noSub s hnv, fun _ => hnv⟩
        | none =>
          cases hy : collapseSingletonAnyOf? o' with
          | some s =>
            have hnv : noVocabSwitch s = true := by
              unfold collapseSingletonAnyOf? at hy
              cases h1 : o'.anyOf with
              | none => simp [h1] at hy
              | some ss =>
                cases ss with
                | nil => simp [h1] at hy
                | cons x rest =>
                  cases rest with
                  | cons _ _ => simp [h1] at hy
                  | nil =>
                    simp only [h1] at hy; split at hy
                    · injection hy with he; subst he
                      rw [h1] at hAny; simp [optBool] at hAny; exact hAny
                    · cases hy
            exact ⟨noVocabSwitch_imp_noSub s hnv, fun _ => hnv⟩
          | none =>
            cases ho1 : collapseSingletonOneOf? o' with
            | some s =>
              have hnv : noVocabSwitch s = true := by
                unfold collapseSingletonOneOf? at ho1
                cases h1 : o'.oneOf with
                | none => simp [h1] at ho1
                | some ss =>
                  cases ss with
                  | nil => simp [h1] at ho1
                  | cons x rest =>
                    cases rest with
                    | cons _ _ => simp [h1] at ho1
                    | nil =>
                      simp only [h1] at ho1; split at ho1
                      · injection ho1 with he; subst he
                        rw [h1] at hOne; simp [optBool] at hOne; exact hOne
                      · cases ho1
              exact ⟨noVocabSwitch_imp_noSub s hnv, fun _ => hnv⟩
            | none =>
              cases hi : collapseConstIte? o' with
              | some s =>
                have hnv : noVocabSwitch s = true := by
                  unfold collapseConstIte? at hi
                  cases hif : o'.«if» with
                  | none => simp [hif] at hi
                  | some ifS =>
                    cases ifS with
                    | obj _ => simp [hif] at hi
                    | bool b =>
                      cases b with
                      | true =>
                        cases ht : o'.«then» with
                        | none => simp [hif, ht] at hi
                        | some t =>
                          simp only [hif, ht] at hi; split at hi
                          · injection hi with he; subst he; rw [ht] at hThen; exact hThen
                          · cases hi
                      | false =>
                        cases he' : o'.«else» with
                        | none => simp [hif, he'] at hi
                        | some e =>
                          simp only [hif, he'] at hi; split at hi
                          · injection hi with heq; subst heq; rw [he'] at hElse; exact hElse
                          · cases hi
                exact ⟨noVocabSwitch_imp_noSub s hnv, fun _ => hnv⟩
              | none =>
                refine ⟨ho', fun hnv => ?_⟩
                rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at hnv ⊢
                rw [hid', hsu']
                exact ⟨hnv.1, ho'⟩
  dsimp only [simplifyBoolObj]
  cases h1 : simplifyNotObj o with
  | none => dsimp only; exact ⟨rfl, fun _ => noVocabSwitch_bool false⟩
  | some o1 =>
    dsimp only
    rcases hnot o h o1 h1 with ⟨hs1, hid1, hsu1⟩
    cases h2 : simplifyAllOfObj o1 with
    | none => dsimp only; exact ⟨rfl, fun _ => noVocabSwitch_bool false⟩
    | some o2 =>
      dsimp only
      rcases hall o1 hs1 o2 h2 with ⟨hs2, hid2, hsu2⟩
      cases h3 : simplifyAnyOfObj o2 with
      | none => dsimp only; exact ⟨rfl, fun _ => noVocabSwitch_bool false⟩
      | some o3 =>
        dsimp only
        rcases hany o2 hs2 o3 h3 with ⟨hs3, hid3, hsu3⟩
        cases h4 : simplifyOneOfObj o3 with
        | none => dsimp only; exact ⟨rfl, fun _ => noVocabSwitch_bool false⟩
        | some o4 =>
          dsimp only
          rcases hone o3 hs3 o4 h4 with ⟨hs4, hid4, hsu4⟩
          rcases hite o4 hs4 with ⟨hs5, hid5, hsu5⟩
          exact hwrap (simplifyIteObj o4) hs5 (by rw [hid5, hid4, hid3, hid2, hid1]) (by rw [hsu5, hsu4, hsu3, hsu2, hsu1])

private theorem simplifyBoolLocal_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (simplifyBoolLocal s) = true := by
  cases s with
  | bool _ => rfl
  | obj o => exact (simplifyBoolLocal_preserves_noSub_and_noVocab o h).1

private theorem simplifyBoolLocal_preserves_noVocab (s : Schema) (h : noVocabSwitch s = true) :
    noVocabSwitch (simplifyBoolLocal s) = true := by
  cases s with
  | bool b => exact noVocabSwitch_bool b
  | obj o => exact (simplifyBoolLocal_preserves_noSub_and_noVocab o (noVocabSwitch_imp_noSub _ h)).2 h

private theorem optBool_map_list {α β : Type} {x : Option (List α)} {g : α → β} {p : β → Bool}
    (h : ∀ ss, x = some ss → ∀ s ∈ ss, p (g s) = true) :
    optBool (x.map (List.map g)) (fun ss => ss.all p) = true := by
  cases x with
  | none => rfl
  | some ss =>
    simp only [Option.map, optBool, List.all_eq_true]
    intro y hy
    rcases List.mem_map.mp hy with ⟨s, hm, rfl⟩
    exact h ss rfl s hm

private theorem optBool_map_assoc {α β : Type} {x : Option (List (String × α))} {g : α → β} {p : β → Bool}
    (h : ∀ ps, x = some ps → ∀ k s, (k, s) ∈ ps → p (g s) = true) :
    optBool (x.map (List.map fun kv => (kv.1, g kv.2))) (fun ps => ps.all fun kv => p kv.2) = true := by
  cases x with
  | none => rfl
  | some ps =>
    simp only [Option.map, optBool, List.all_eq_true]
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨k, s⟩, hm, rfl⟩
    exact h ps rfl k s hm

private theorem optBool_map_opt {α β : Type} {x : Option α} {g : α → β} {p : β → Bool}
    (h : ∀ a, x = some a → p (g a) = true) :
    optBool (x.map g) p = true := by
  cases x with
  | none => rfl
  | some a => exact h a rfl

private theorem bottomUp_preserves_noVocab_strong {f : Schema → Schema}
    (hfV : ∀ s, noVocabSwitch s = true → noVocabSwitch (f s) = true)
    (hfS : ∀ s, noSubVocabSwitch s = true → noSubVocabSwitch (f s) = true) :
    ∀ (n : Nat) (s : Schema), s.size ≤ n →
      (noVocabSwitch s = true → noVocabSwitch (bottomUp f s) = true) ∧
      (noSubVocabSwitch s = true → noSubVocabSwitch (bottomUp f s) = true) := by
  intro n
  induction n with
  | zero => intro s hle; have := Schema.size_pos s; omega
  | succ k ih =>
    intro s hle
    cases s with
    | bool b =>
      rw [bottomUp.eq_def]
      exact ⟨fun h => hfV _ h, fun h => hfS _ h⟩
    | obj o =>
      have hchildren : noSubVocabSwitch (.obj o) = true →
          noSubVocabSwitch (.obj { o with
            allOf := o.allOf.map (List.map (bottomUp f))
            anyOf := o.anyOf.map (List.map (bottomUp f))
            oneOf := o.oneOf.map (List.map (bottomUp f))
            «not» := o.«not».map (bottomUp f)
            «if» := o.«if».map (bottomUp f)
            «then» := o.«then».map (bottomUp f)
            «else» := o.«else».map (bottomUp f)
            dependentSchemas := o.dependentSchemas.map (List.map fun p => (p.1, bottomUp f p.2))
            prefixItems := o.prefixItems.map (List.map (bottomUp f))
            items := o.items.map (bottomUp f)
            contains := o.contains.map (bottomUp f)
            properties := o.properties.map (List.map fun p => (p.1, bottomUp f p.2))
            patternProperties := o.patternProperties.map (List.map fun p => (p.1, bottomUp f p.2))
            additionalProperties := o.additionalProperties.map (bottomUp f)
            propertyNames := o.propertyNames.map (bottomUp f) }) = true := by
        intro hsub
        unfold noSubVocabSwitch at hsub ⊢
        simp only [Bool.and_eq_true] at hsub ⊢
        rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
        have ihV : ∀ sub, sub.size < (Schema.obj o).size → noVocabSwitch sub = true →
            noVocabSwitch (bottomUp f sub) = true := fun sub hlt hv => (ih sub (by omega)).1 hv
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact optBool_map_list fun ss he sub hm => ihV sub (obj_size_allOf_lt he hm) (List.all_eq_true.mp (by rw [he] at h1; exact h1) sub hm)
        · exact optBool_map_list fun ss he sub hm => ihV sub (obj_size_anyOf_lt he hm) (List.all_eq_true.mp (by rw [he] at h2; exact h2) sub hm)
        · exact optBool_map_list fun ss he sub hm => ihV sub (obj_size_oneOf_lt he hm) (List.all_eq_true.mp (by rw [he] at h3; exact h3) sub hm)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_not_lt he) (by rw [he] at h4; exact h4)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_if_lt he) (by rw [he] at h5; exact h5)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_then_lt he) (by rw [he] at h6; exact h6)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_else_lt he) (by rw [he] at h7; exact h7)
        · exact optBool_map_assoc fun ps he p sub hm => ihV sub (obj_size_dep_lt he hm) (List.all_eq_true.mp (by rw [he] at h8; exact h8) (p, sub) hm)
        · exact optBool_map_list fun ss he sub hm => ihV sub (obj_size_prefix_lt he hm) (List.all_eq_true.mp (by rw [he] at h9; exact h9) sub hm)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_items_lt he) (by rw [he] at h10; exact h10)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_contains_lt he) (by rw [he] at h11; exact h11)
        · exact optBool_map_assoc fun ps he p sub hm => ihV sub (obj_size_props_lt he hm) (List.all_eq_true.mp (by rw [he] at h12; exact h12) (p, sub) hm)
        · exact optBool_map_assoc fun ps he p sub hm => ihV sub (obj_size_patProps_lt he hm) (List.all_eq_true.mp (by rw [he] at h13; exact h13) (p, sub) hm)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_addProps_lt he) (by rw [he] at h14; exact h14)
        · exact optBool_map_opt fun sub he => ihV sub (obj_size_propNames_lt he) (by rw [he] at h15; exact h15)
      constructor
      · intro hv
        rw [bottomUp_obj_unfold]
        apply hfV
        rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at hv ⊢
        exact ⟨hv.1, hchildren hv.2⟩
      · intro hs
        rw [bottomUp_obj_unfold]
        exact hfS _ (hchildren hs)

theorem bottomUp_preserves_noSubVocabSwitch {f : Schema → Schema}
    (hfV : ∀ s, noVocabSwitch s = true → noVocabSwitch (f s) = true)
    (hfS : ∀ s, noSubVocabSwitch s = true → noSubVocabSwitch (f s) = true)
    (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (bottomUp f s) = true :=
  (bottomUp_preserves_noVocab_strong hfV hfS s.size s (Nat.le_refl _)).2 h

/-! ### 6. Public Verified Optimization Passes & Lifted Specification Theorems -/

/-- Recursive bound-tightening & unsatisfiability-folding pass. -/
def tightenBounds : Schema → Schema := bottomUp tightenBoundsLocal

/-- Recursive type-directed dead-keyword elimination pass. -/
def pruneDeadKeywords : Schema → Schema := bottomUp pruneDeadKeywordsLocal

/-- Recursive bottom-up boolean algebra & constant-folding pass. -/
def simplifyBool : Schema → Schema := bottomUp simplifyBoolLocal

/-- Fused single-traversal local optimization kernel: dead-keyword pruning → bound tightening → boolean folding. -/
def simplifyLocal (s : Schema) : Schema :=
  simplifyBoolLocal (tightenBoundsLocal (pruneDeadKeywordsLocal s))

/-- Full verified schema optimizer (single bottom-up traversal fusing all passes). -/
def simplify : Schema → Schema := bottomUp simplifyLocal

theorem tightenBounds_evalFast_eq {vocabs : Vocabularies} (hv : vocabs.validation = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (tightenBounds s) v = evalFastNoAnnot vocabs s v :=
  bottomUp_evalFast_eq (tightenBoundsLocal_evalFast_eq hv) s v

theorem pruneDeadKeywords_evalFast_eq {vocabs : Vocabularies} (hv : vocabs.validation = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (pruneDeadKeywords s) v = evalFastNoAnnot vocabs s v :=
  bottomUp_evalFast_eq (pruneDeadKeywordsLocal_evalFast_eq hv) s v

theorem simplifyBool_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplifyBool s) v = evalFastNoAnnot vocabs s v :=
  bottomUp_evalFast_eq (simplifyBoolLocal_evalFast_eq ha) s v

theorem simplifyLocal_evalFast_eq {vocabs : Vocabularies}
    (hv : vocabs.validation = true) (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplifyLocal s) v = evalFastNoAnnot vocabs s v := by
  unfold simplifyLocal
  rw [simplifyBoolLocal_evalFast_eq ha, tightenBoundsLocal_evalFast_eq hv,
      pruneDeadKeywordsLocal_evalFast_eq hv]

theorem simplify_evalFast_eq {vocabs : Vocabularies}
    (hv : vocabs.validation = true) (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplify s) v = evalFastNoAnnot vocabs s v :=
  bottomUp_evalFast_eq (simplifyLocal_evalFast_eq hv ha) s v

theorem tightenBounds_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (tightenBounds s).mayNeedAnnotations = false :=
  bottomUp_preserves_mayNeed tightenBoundsLocal_preserves_mayNeed s h

theorem pruneDeadKeywords_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (pruneDeadKeywords s).mayNeedAnnotations = false :=
  bottomUp_preserves_mayNeed pruneDeadKeywordsLocal_preserves_mayNeed s h

theorem simplifyBool_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (simplifyBool s).mayNeedAnnotations = false :=
  bottomUp_preserves_mayNeed simplifyBoolLocal_preserves_mayNeed s h

theorem simplify_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (simplify s).mayNeedAnnotations = false :=
  bottomUp_preserves_mayNeed (fun s hs =>
    simplifyBoolLocal_preserves_mayNeed _
      (tightenBoundsLocal_preserves_mayNeed _
        (pruneDeadKeywordsLocal_preserves_mayNeed s hs))) s h

theorem tightenBounds_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (tightenBounds s) = true :=
  bottomUp_preserves_noSubVocabSwitch tightenBoundsLocal_preserves_noVocab tightenBoundsLocal_preserves_noSub s h

theorem pruneDeadKeywords_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (pruneDeadKeywords s) = true :=
  bottomUp_preserves_noSubVocabSwitch pruneDeadKeywordsLocal_preserves_noVocab pruneDeadKeywordsLocal_preserves_noSub s h

theorem simplifyBool_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (simplifyBool s) = true :=
  bottomUp_preserves_noSubVocabSwitch simplifyBoolLocal_preserves_noVocab simplifyBoolLocal_preserves_noSub s h

theorem simplify_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (simplify s) = true :=
  bottomUp_preserves_noSubVocabSwitch
    (fun s hv => simplifyBoolLocal_preserves_noVocab _ (tightenBoundsLocal_preserves_noVocab _ (pruneDeadKeywordsLocal_preserves_noVocab s hv)))
    (fun s hs => simplifyBoolLocal_preserves_noSub _ (tightenBoundsLocal_preserves_noSub _ (pruneDeadKeywordsLocal_preserves_noSub s hs)))
    s h

/-- **Verified Bound Tightening Theorem**: `tightenBounds s` validates the exact same instances as `s`. -/
theorem tightenBounds_validates_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hv : ctx.spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    Validates reg ctx (tightenBounds s) v ↔ Validates reg ctx s v := by
  rw [← evalFastNoAnnot_iff_validates reg ctx (tightenBounds s) v
        (tightenBounds_preserves_mayNeed s hno) (tightenBounds_preserves_noSub s hns),
      ← evalFastNoAnnot_iff_validates reg ctx s v hno hns,
      tightenBounds_evalFast_eq hv s v]

/-- **Verified Dead-Keyword Pruning Theorem**: `pruneDeadKeywords s` validates the exact same instances as `s`. -/
theorem pruneDeadKeywords_validates_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hv : ctx.spec.vocabularies.validation = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    Validates reg ctx (pruneDeadKeywords s) v ↔ Validates reg ctx s v := by
  rw [← evalFastNoAnnot_iff_validates reg ctx (pruneDeadKeywords s) v
        (pruneDeadKeywords_preserves_mayNeed s hno) (pruneDeadKeywords_preserves_noSub s hns),
      ← evalFastNoAnnot_iff_validates reg ctx s v hno hns,
      pruneDeadKeywords_evalFast_eq hv s v]

/-- **Verified Boolean Simplification Theorem**: `simplifyBool s` validates the exact same instances as `s`. -/
theorem simplifyBool_validates_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (ha : ctx.spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    Validates reg ctx (simplifyBool s) v ↔ Validates reg ctx s v := by
  rw [← evalFastNoAnnot_iff_validates reg ctx (simplifyBool s) v
        (simplifyBool_preserves_mayNeed s hno) (simplifyBool_preserves_noSub s hns),
      ← evalFastNoAnnot_iff_validates reg ctx s v hno hns,
      simplifyBool_evalFast_eq ha s v]

/--
**Master Verified Simplifier Equivalence Theorem**:
An instance `v` is valid under the simplified schema `simplify s` if and only if
it is valid under the original schema `s`!
-/
theorem simplify_validates_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hv : ctx.spec.vocabularies.validation = true)
    (ha : ctx.spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    Validates reg ctx (simplify s) v ↔ Validates reg ctx s v := by
  rw [← evalFastNoAnnot_iff_validates reg ctx (simplify s) v
        (simplify_preserves_mayNeed s hno) (simplify_preserves_noSub s hns),
      ← evalFastNoAnnot_iff_validates reg ctx s v hno hns,
      simplify_evalFast_eq hv ha s v]

/-- Closed-schema corollary: `ValidatesClosed spec (simplify s) v ↔ ValidatesClosed spec s v`. -/
theorem simplify_validatesClosed_iff (spec : Specification) (s : Schema) (v : Value)
    (hv : spec.vocabularies.validation = true)
    (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    ValidatesClosed spec (simplify s) v ↔ ValidatesClosed spec s v :=
  simplify_validates_iff Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v hv ha hno hns

/-! ### 5. Extended Verified Compiler-Focused Simplification (`simplifyForCompile`)

Applies additional sound algebraic normalizations beyond `simplify` before compiling to
`CompiledSchema` (keeping `simplify` bit-for-bit aligned with `Draft202012.simplify`/`V1.simplify`):
1. Drop vacuous keywords (`additionalProperties: true`, `items: true`, `propertyNames: true`,
   `minLength: 0`, `minItems: 0`, `minProperties: 0`, `uniqueItems: false`, empty `required`/
   `dependentRequired`/`dependentSchemas`/`properties`/`patternProperties`/`prefixItems`).
2. Normalize `type`: drop redundant `.integer` when `.number` is present; drop `type` entirely
   when all 6 primitive types (`null`, `boolean`, `object`, `array`, `number`, `string`) are allowed.
3. Normalize `Decimal` constants (`minimum`, `exclusiveMinimum`, `maximum`, `exclusiveMaximum`,
   `multipleOf`) via `Decimal.normalize`.
4. Collapse singleton `enum: [c]` to `const: c` (when `const` is absent), and drop redundant
   `enum` when `const` is present and already satisfies `enum`.
5. Sibling-aware `if: true` / `if: false` folding into `allOf`.
6. Flatten nested pure-wrapper `allOf` / `anyOf` lists.
7. Merge disjoint singleton `allOf: [.obj inner]` directly into the parent `SchemaObj`
   (eliminating wrapper overhead created by `$ref` inlining!).
-/

def dropVacuousType : Option (List SimpleType) → Option (List SimpleType)
  | none => none
  | some ts =>
    let ts1 := if ts.any (· == .number) then ts.filter (· != .integer) else ts
    if ts1.any (· == .null) && ts1.any (· == .boolean) && ts1.any (· == .object) &&
       ts1.any (· == .array) && ts1.any (· == .number) && ts1.any (· == .string) then
      none
    else
      some ts1

def dropVacuousEnumConst :
    Option (List Value) → Option Value → Option (List Value) × Option Value
  | some [c], none => (none, some c)
  | some es, some c => if checkEnumB es c then (none, some c) else (some es, some c)
  | e, c => (e, c)

def dropEmptyList {α : Type} : Option (List α) → Option (List α)
  | some [] => none
  | x => x

private theorem dropEmptyList_getD {α : Type} (x : Option (List α)) :
    (dropEmptyList x).getD [] = x.getD [] := by
  cases x with | none => rfl | some xs => cases xs <;> rfl

def dropZero : Option Nat → Option Nat
  | some 0 => none
  | x => x

def dropFalse : Option Bool → Option Bool
  | some false => none
  | x => x

def dropVacuousObj (o : SchemaObj) : SchemaObj :=
  let (enum', const') := dropVacuousEnumConst o.«enum» o.«const»
  { o with
    «type» := dropVacuousType o.«type»
    «enum» := enum'
    «const» := const'
    multipleOf := o.multipleOf.map Decimal.normalize
    maximum := o.maximum.map Decimal.normalize
    exclusiveMaximum := o.exclusiveMaximum.map Decimal.normalize
    minimum := o.minimum.map Decimal.normalize
    exclusiveMinimum := o.exclusiveMinimum.map Decimal.normalize
    minLength := dropZero o.minLength
    minItems := dropZero o.minItems
    uniqueItems := dropFalse o.uniqueItems
    minProperties := dropZero o.minProperties
    required := dropEmptyList o.required
    dependentRequired := dropEmptyList o.dependentRequired
    dependentSchemas := dropEmptyList o.dependentSchemas
    prefixItems := dropEmptyList o.prefixItems
    items := match o.items with | some (.bool true) => none | x => x
    properties := dropEmptyList o.properties
    patternProperties := dropEmptyList o.patternProperties
    additionalProperties := match o.additionalProperties with | some (.bool true) => none | x => x
    propertyNames := match o.propertyNames with | some (.bool true) => none | x => x }

def foldSiblingIteObj (o : SchemaObj) : SchemaObj :=
  match o.«if», o.«then», o.«else» with
  | some (.bool true), some t, _ =>
    { o with «if» := none, «then» := none, «else» := none, allOf := some (t :: o.allOf.getD []) }
  | some (.bool false), _, some e =>
    { o with «if» := none, «then» := none, «else» := none, allOf := some (e :: o.allOf.getD []) }
  | _, _, _ => o

def flattenAllOfList : List Schema → List Schema
  | [] => []
  | (.obj inner) :: rest =>
    match inner.allOf with
    | some innerSubs =>
      if isTrivialObj { inner with allOf := none } then
        innerSubs ++ flattenAllOfList rest
      else
        (.obj inner) :: flattenAllOfList rest
    | none => (.obj inner) :: flattenAllOfList rest
  | s :: rest => s :: flattenAllOfList rest

def flattenAnyOfList : List Schema → List Schema
  | [] => []
  | (.obj inner) :: rest =>
    match inner.anyOf with
    | some innerSubs =>
      if isTrivialObj { inner with anyOf := none } then
        innerSubs ++ flattenAnyOfList rest
      else
        (.obj inner) :: flattenAnyOfList rest
    | none => (.obj inner) :: flattenAnyOfList rest
  | s :: rest => s :: flattenAnyOfList rest

def flattenCombinatorsObj (o : SchemaObj) : SchemaObj :=
  { o with
    allOf := o.allOf.map flattenAllOfList
    anyOf := o.anyOf.map flattenAnyOfList }

/-- True iff `o` and `inner` have no overlapping active keywords (and no `items`/`prefixItems` or
`properties`/`patternProperties`/`additionalProperties` cross-keyword interactions), so
`o` with `allOf := [inner]` can be merged into a single flat `SchemaObj`! -/
def canMergeDisjointObj (o inner : SchemaObj) : Bool :=
  -- Neither has `ref`/`dynamicRef`/`unevaluated*`
  o.ref.isNone && inner.ref.isNone &&
  o.dynamicRef.isNone && inner.dynamicRef.isNone &&
  o.unevaluatedItems.isNone && inner.unevaluatedItems.isNone &&
  o.unevaluatedProperties.isNone && inner.unevaluatedProperties.isNone &&
  -- Disjoint validation keywords
  (o.«type».isNone || inner.«type».isNone) &&
  (o.«enum».isNone || inner.«enum».isNone) &&
  (o.«const».isNone || inner.«const».isNone) &&
  (o.multipleOf.isNone || inner.multipleOf.isNone) &&
  (o.maximum.isNone || inner.maximum.isNone) &&
  (o.exclusiveMaximum.isNone || inner.exclusiveMaximum.isNone) &&
  (o.minimum.isNone || inner.minimum.isNone) &&
  (o.exclusiveMinimum.isNone || inner.exclusiveMinimum.isNone) &&
  (o.maxLength.isNone || inner.maxLength.isNone) &&
  (o.minLength.isNone || inner.minLength.isNone) &&
  (o.pattern.isNone || inner.pattern.isNone) &&
  (o.maxItems.isNone || inner.maxItems.isNone) &&
  (o.minItems.isNone || inner.minItems.isNone) &&
  (o.uniqueItems.isNone || inner.uniqueItems.isNone) &&
  (o.maxProperties.isNone || inner.maxProperties.isNone) &&
  (o.minProperties.isNone || inner.minProperties.isNone) &&
  (o.required.isNone || inner.required.isNone) &&
  (o.dependentRequired.isNone || inner.dependentRequired.isNone) &&
  -- Disjoint logical applicators (`if`/`then`/`else` kept as a coupled group!)
  inner.allOf.isNone &&
  (o.anyOf.isNone || inner.anyOf.isNone) &&
  (o.oneOf.isNone || inner.oneOf.isNone) &&
  (o.«not».isNone || inner.«not».isNone) &&
  ((o.«if».isNone && o.«then».isNone && o.«else».isNone) ||
   (inner.«if».isNone && inner.«then».isNone && inner.«else».isNone)) &&
  -- Coupled array keywords (`prefixItems`/`items` and `contains`/`minContains`/`maxContains`): keep entire group on one side
  ((o.prefixItems.isNone && o.items.isNone) || (inner.prefixItems.isNone && inner.items.isNone)) &&
  ((o.contains.isNone && o.minContains.isNone && o.maxContains.isNone) ||
   (inner.contains.isNone && inner.minContains.isNone && inner.maxContains.isNone)) &&
  -- Coupled object keywords (`properties`/`patternProperties`/`additionalProperties`): keep group on one side
  ((o.properties.isNone && o.patternProperties.isNone && o.additionalProperties.isNone) ||
   (inner.properties.isNone && inner.patternProperties.isNone && inner.additionalProperties.isNone)) &&
  (o.dependentSchemas.isNone || inner.dependentSchemas.isNone) &&
  (o.propertyNames.isNone || inner.propertyNames.isNone)

def mergeSingletonAllOfObj (o : SchemaObj) : SchemaObj :=
  match o.allOf with
  | some [.obj inner] =>
    let oBase := { o with allOf := none }
    if canMergeDisjointObj oBase inner then
      { oBase with
        «type» := oBase.«type».or inner.«type»
        «enum» := oBase.«enum».or inner.«enum»
        «const» := oBase.«const».or inner.«const»
        multipleOf := oBase.multipleOf.or inner.multipleOf
        maximum := oBase.maximum.or inner.maximum
        exclusiveMaximum := oBase.exclusiveMaximum.or inner.exclusiveMaximum
        minimum := oBase.minimum.or inner.minimum
        exclusiveMinimum := oBase.exclusiveMinimum.or inner.exclusiveMinimum
        maxLength := oBase.maxLength.or inner.maxLength
        minLength := oBase.minLength.or inner.minLength
        pattern := oBase.pattern.or inner.pattern
        maxItems := oBase.maxItems.or inner.maxItems
        minItems := oBase.minItems.or inner.minItems
        uniqueItems := oBase.uniqueItems.or inner.uniqueItems
        maxProperties := oBase.maxProperties.or inner.maxProperties
        minProperties := oBase.minProperties.or inner.minProperties
        required := oBase.required.or inner.required
        dependentRequired := oBase.dependentRequired.or inner.dependentRequired
        anyOf := oBase.anyOf.or inner.anyOf
        oneOf := oBase.oneOf.or inner.oneOf
        «not» := oBase.«not».or inner.«not»
        «if» := oBase.«if».or inner.«if»
        «then» := oBase.«then».or inner.«then»
        «else» := oBase.«else».or inner.«else»
        dependentSchemas := oBase.dependentSchemas.or inner.dependentSchemas
        prefixItems := oBase.prefixItems.or inner.prefixItems
        items := oBase.items.or inner.items
        contains := oBase.contains.or inner.contains
        minContains := oBase.minContains.or inner.minContains
        maxContains := oBase.maxContains.or inner.maxContains
        properties := oBase.properties.or inner.properties
        patternProperties := oBase.patternProperties.or inner.patternProperties
        additionalProperties := oBase.additionalProperties.or inner.additionalProperties
        propertyNames := oBase.propertyNames.or inner.propertyNames }
    else o
  | _ => o

def simplifyForCompileLocal : Schema → Schema
  | .bool b => .bool b
  | .obj o =>
    let o1 := dropVacuousObj o
    let o2 := foldSiblingIteObj o1
    let o3 := flattenCombinatorsObj o2
    let o4 := mergeSingletonAllOfObj o3
    simplifyLocal (.obj o4)

/-- Extended verified compiler-focused simplifier (`bottomUp simplifyForCompileLocal ∘ simplify`). -/
def simplifyForCompile (s : Schema) : Schema :=
  bottomUp simplifyForCompileLocal (simplify s)

private theorem simpleType_beq_eq {a b : SimpleType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem checkTypeB_filter_integer {ts : List SimpleType}
    (hnum : ts.any (· == .number) = true) (v : Value) :
    checkTypeB (ts.filter (· != .integer)) v = checkTypeB ts v := by
  unfold checkTypeB
  cases h1 : (ts.filter (· != .integer)).any (·.matchesB v) with
  | true =>
    symm
    rcases List.any_eq_true.mp h1 with ⟨t, hm, hmatch⟩
    exact List.any_eq_true.mpr ⟨t, (List.mem_filter.mp hm).1, hmatch⟩
  | false =>
    symm
    cases h2 : ts.any (·.matchesB v) with
    | false => rfl
    | true =>
      exfalso
      rcases List.any_eq_true.mp h2 with ⟨t, hm, hmatch⟩
      by_cases hi : t = .integer
      · subst hi
        rcases List.any_eq_true.mp hnum with ⟨t', hm', ht'⟩
        have hteq : t' = .number := simpleType_beq_eq ht'
        subst hteq
        have hnumMatch : SimpleType.number.matchesB v = true := by
          cases v <;> simp [SimpleType.matchesB] at hmatch ⊢
        have hmFilt : SimpleType.number ∈ ts.filter (· != .integer) :=
          List.mem_filter.mpr ⟨hm', by decide⟩
        have hcontra := (List.any_eq_false.mp h1) SimpleType.number hmFilt
        exact hcontra hnumMatch
      · have hne : (t != .integer) = true := by cases t <;> first | contradiction | decide
        have hmFilt : t ∈ ts.filter (· != .integer) := List.mem_filter.mpr ⟨hm, hne⟩
        exact (List.any_eq_false.mp h1) t hmFilt hmatch

private theorem checkTypeB_all_six {ts : List SimpleType}
    (h1 : ts.any (· == .null) = true) (h2 : ts.any (· == .boolean) = true)
    (h3 : ts.any (· == .object) = true) (h4 : ts.any (· == .array) = true)
    (h5 : ts.any (· == .number) = true) (h6 : ts.any (· == .string) = true) (v : Value) :
    checkTypeB ts v = true := by
  unfold checkTypeB
  cases v with
  | null =>
    rcases List.any_eq_true.mp h1 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.null, hm, rfl⟩
  | bool _ =>
    rcases List.any_eq_true.mp h2 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.boolean, hm, rfl⟩
  | obj _ =>
    rcases List.any_eq_true.mp h3 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.object, hm, rfl⟩
  | arr _ =>
    rcases List.any_eq_true.mp h4 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.array, hm, rfl⟩
  | num _ =>
    rcases List.any_eq_true.mp h5 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.number, hm, rfl⟩
  | str _ =>
    rcases List.any_eq_true.mp h6 with ⟨t, hm, ht⟩
    have := simpleType_beq_eq ht; subst this; exact List.any_eq_true.mpr ⟨.string, hm, rfl⟩

private theorem checkEnumB_of_checkConstB {es : List Value} {c v : Value}
    (hce : checkEnumB es c = true) (hvc : checkConstB c v = true) :
    checkEnumB es v = true := by
  rw [checkEnumB_iff] at hce ⊢
  rw [checkConstB_iff] at hvc
  rcases hce with ⟨e, hm, hceqv⟩
  exact ⟨e, hm, Value.eqv_trans hvc hceqv⟩

private theorem decimal_bleFast_normalize_right (a b : Decimal) :
    a.bleFast b.normalize = a.bleFast b := by
  cases h1 : a.bleFast b.normalize <;> cases h2 : a.bleFast b <;> try rfl
  · exfalso
    have hle := (Decimal.eqv_le_right (Decimal.eqv_symm (Decimal.normalize_eqv b))).mp ((Decimal.bleFast_iff_le a b).mp h2)
    rw [(Decimal.bleFast_iff_le a b.normalize).mpr hle] at h1; cases h1
  · exfalso
    have hle := (Decimal.eqv_le_right (Decimal.normalize_eqv b)).mp ((Decimal.bleFast_iff_le a b.normalize).mp h1)
    rw [(Decimal.bleFast_iff_le a b).mpr hle] at h2; cases h2

private theorem decimal_bltFast_normalize_right (a b : Decimal) :
    a.bltFast b.normalize = a.bltFast b := by
  cases h1 : a.bltFast b.normalize <;> cases h2 : a.bltFast b <;> try rfl
  · exfalso
    have hlt := (Decimal.eqv_lt_right (Decimal.eqv_symm (Decimal.normalize_eqv b))).mp ((Decimal.bltFast_iff_lt a b).mp h2)
    rw [(Decimal.bltFast_iff_lt a b.normalize).mpr hlt] at h1; cases h1
  · exfalso
    have hlt := (Decimal.eqv_lt_right (Decimal.normalize_eqv b)).mp ((Decimal.bltFast_iff_lt a b.normalize).mp h1)
    rw [(Decimal.bltFast_iff_lt a b).mpr hlt] at h2; cases h2

private theorem decimal_bleFast_normalize_left (a b : Decimal) :
    a.normalize.bleFast b = a.bleFast b := by
  cases h1 : a.normalize.bleFast b <;> cases h2 : a.bleFast b <;> try rfl
  · exfalso
    have hle := (Decimal.eqv_le_left (Decimal.eqv_symm (Decimal.normalize_eqv a))).mp ((Decimal.bleFast_iff_le a b).mp h2)
    rw [(Decimal.bleFast_iff_le a.normalize b).mpr hle] at h1; cases h1
  · exfalso
    have hle := (Decimal.eqv_le_left (Decimal.normalize_eqv a)).mp ((Decimal.bleFast_iff_le a.normalize b).mp h1)
    rw [(Decimal.bleFast_iff_le a b).mpr hle] at h2; cases h2

private theorem decimal_bltFast_normalize_left (a b : Decimal) :
    a.normalize.bltFast b = a.bltFast b := by
  cases h1 : a.normalize.bltFast b <;> cases h2 : a.bltFast b <;> try rfl
  · exfalso
    have hlt := (Decimal.eqv_lt_left (Decimal.eqv_symm (Decimal.normalize_eqv a))).mp ((Decimal.bltFast_iff_lt a b).mp h2)
    rw [(Decimal.bltFast_iff_lt a.normalize b).mpr hlt] at h1; cases h1
  · exfalso
    have hlt := (Decimal.eqv_lt_left (Decimal.normalize_eqv a)).mp ((Decimal.bltFast_iff_lt a.normalize b).mp h1)
    rw [(Decimal.bltFast_iff_lt a b).mpr hlt] at h2; cases h2

private theorem dropVacuousType_optBool (t : Option (List SimpleType)) (v : Value) :
    optBool (dropVacuousType t) (checkTypeB · v) = optBool t (checkTypeB · v) := by
  cases t with
  | none => rfl
  | some ts =>
    unfold dropVacuousType
    have hts1 : checkTypeB (if ts.any (· == .number) then ts.filter (· != .integer) else ts) v = checkTypeB ts v := by
      split
      · rename_i hnum; exact checkTypeB_filter_integer hnum v
      · rfl
    dsimp only
    generalize (if ts.any (· == .number) then ts.filter (· != .integer) else ts) = ts1 at hts1 ⊢
    split
    · rename_i hall
      simp only [Bool.and_eq_true] at hall
      rcases hall with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      simp only [optBool]
      rw [← hts1]
      exact (checkTypeB_all_six h1 h2 h3 h4 h5 h6 v).symm
    · simp only [optBool]; exact hts1

private theorem dropVacuousEnumConst_optBool (e : Option (List Value)) (c : Option Value) (v : Value) :
    (optBool (dropVacuousEnumConst e c).1 (checkEnumB · v) &&
     optBool (dropVacuousEnumConst e c).2 (checkConstB · v)) =
    (optBool e (checkEnumB · v) && optBool c (checkConstB · v)) := by
  cases e with
  | none => cases c <;> rfl
  | some es =>
    cases c with
    | none =>
      cases es with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => simp [dropVacuousEnumConst, optBool, checkEnumB, checkConstB]
        | cons _ _ => rfl
    | some x =>
      unfold dropVacuousEnumConst
      by_cases hce : checkEnumB es x = true
      · simp only [hce, ↓reduceIte, optBool, Bool.true_and]
        cases hvc : checkConstB x v with
        | false => simp
        | true => simp [checkEnumB_of_checkConstB hce hvc]
      · simp [hce]

private theorem dropVacuousObj_evalFast_eq (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj (dropVacuousObj o)) v = evalFastNoAnnot vocabs (.obj o) v := by
  rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold, evalValidationFast_eq, evalValidationFast_eq]
  have hval : evalValidationB vocabs (dropVacuousObj o) v = evalValidationB vocabs o v := by
    unfold evalValidationB dropVacuousObj
    cases vocabs.validation with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmul : optBool (o.multipleOf.map Decimal.normalize) (checkMultipleOfB · v) = optBool o.multipleOf (checkMultipleOfB · v) := by
        cases o.multipleOf <;> cases v <;> simp [optBool, checkMultipleOfB, Decimal.isMultipleOfB_normalize_right]
      have hmax : optBool (o.maximum.map Decimal.normalize) (checkMaximumB · v) = optBool o.maximum (checkMaximumB · v) := by
        cases o.maximum <;> cases v <;> simp [optBool, checkMaximumB, decimal_bleFast_normalize_right]
      have hemax : optBool (o.exclusiveMaximum.map Decimal.normalize) (checkExclusiveMaximumB · v) = optBool o.exclusiveMaximum (checkExclusiveMaximumB · v) := by
        cases o.exclusiveMaximum <;> cases v <;> simp [optBool, checkExclusiveMaximumB, decimal_bltFast_normalize_right]
      have hmin : optBool (o.minimum.map Decimal.normalize) (checkMinimumB · v) = optBool o.minimum (checkMinimumB · v) := by
        cases o.minimum <;> cases v <;> simp [optBool, checkMinimumB, decimal_bleFast_normalize_left]
      have hemin : optBool (o.exclusiveMinimum.map Decimal.normalize) (checkExclusiveMinimumB · v) = optBool o.exclusiveMinimum (checkExclusiveMinimumB · v) := by
        cases o.exclusiveMinimum <;> cases v <;> simp [optBool, checkExclusiveMinimumB, decimal_bltFast_normalize_left]
      have hminL : optBool (dropZero o.minLength) (checkMinLengthB · v) = optBool o.minLength (checkMinLengthB · v) := by
        cases o.minLength with
        | none => rfl
        | some k => cases k <;> cases v <;> simp [dropZero, optBool, checkMinLengthB]
      have hminI : optBool (dropZero o.minItems) (checkMinItemsB · v) = optBool o.minItems (checkMinItemsB · v) := by
        cases o.minItems with
        | none => rfl
        | some k => cases k <;> cases v <;> simp [dropZero, optBool, checkMinItemsB]
      have huniq : optBool (dropFalse o.uniqueItems) (checkUniqueItemsB · v) = optBool o.uniqueItems (checkUniqueItemsB · v) := by
        cases o.uniqueItems with
        | none => rfl
        | some b => cases b <;> cases v <;> simp [dropFalse, optBool, checkUniqueItemsB]
      have hminP : optBool (dropZero o.minProperties) (checkMinPropertiesB · v) = optBool o.minProperties (checkMinPropertiesB · v) := by
        cases o.minProperties with
        | none => rfl
        | some k => cases k <;> cases v <;> simp [dropZero, optBool, checkMinPropertiesB]
      have hreq : optBool (dropEmptyList o.required) (checkRequiredB · v) = optBool o.required (checkRequiredB · v) := by
        cases o.required with
        | none => rfl
        | some rs => cases rs <;> cases v <;> simp [dropEmptyList, optBool, checkRequiredB]
      have hdreq : optBool (dropEmptyList o.dependentRequired) (checkDependentRequiredB · v) = optBool o.dependentRequired (checkDependentRequiredB · v) := by
        cases o.dependentRequired with
        | none => rfl
        | some ds => cases ds <;> cases v <;> simp [dropEmptyList, optBool, checkDependentRequiredB]
      rw [dropVacuousType_optBool, hmul, hmax, hemax, hmin, hemin, hminL, hminI, huniq, hminP, hreq, hdreq]
      simp only [Bool.and_assoc]
      congr 1
      rw [← Bool.and_assoc (optBool _ _), ← Bool.and_assoc (optBool o.«enum» _), dropVacuousEnumConst_optBool]
  rw [hval]
  cases evalValidationB vocabs o v <;> cases vocabs.applicator <;> try rfl
  simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dropVacuousObj]
  congr 1
  cases v with
  | null | bool _ | num _ | str _ => rfl
  | arr xs =>
    dsimp only
    congr 1
    congr 1
    · cases o.prefixItems with
      | none => rfl
      | some ps => cases ps <;> simp [dropEmptyList, prefixItemsFast]
    · cases o.items with
      | none => rfl
      | some s =>
        cases s with
        | bool b => cases b <;> cases o.prefixItems with | none => simp [dropEmptyList, evalFastNoAnnot_bool] | some ps => cases ps <;> simp [dropEmptyList, evalFastNoAnnot_bool]
        | obj _ => cases o.prefixItems with | none => rfl | some ps => cases ps <;> rfl
  | obj fs =>
    dsimp only
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · cases o.dependentSchemas with | none => rfl | some ds => cases ds <;> rfl
          · cases o.properties with | none => rfl | some ps => cases ps <;> rfl
        · cases o.patternProperties with | none => rfl | some ps => cases ps <;> rfl
      · cases o.additionalProperties with
        | none => rfl
        | some s =>
          cases s with
          | bool b =>
            cases b with
            | true => simp [evalFastNoAnnot_bool]
            | false => simp only [dropEmptyList_getD]
          | obj _ => simp only [dropEmptyList_getD]
    · cases o.propertyNames with
      | none => rfl
      | some s => cases s with | obj _ => rfl | bool b => cases b <;> simp [evalFastNoAnnot_bool]

private theorem foldSiblingIteObj_evalFast_eq (vocabs : Vocabularies) (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj (foldSiblingIteObj o)) v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold foldSiblingIteObj
  cases hif : o.«if» with
  | none => rfl
  | some ifS =>
    cases ifS with
    | obj _ => rfl
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => rfl
        | some t =>
          rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold]
          have hvf : evalValidationFast vocabs { o with
              «if» := none
              «then» := none
              «else» := none
              allOf := some (t :: o.allOf.getD []) } v = evalValidationFast vocabs o v := rfl
          rw [hvf]
          cases evalValidationFast vocabs o v <;> cases vocabs.applicator <;> try rfl
          simp only [hif, ht, evalFastNoAnnot_bool, ↓reduceIte, Bool.true_and, Bool.not_true,
            Bool.false_eq_true, List.all_cons]
          cases o.allOf with
          | none => simp only [Option.getD_none, List.all_nil, Bool.and_true, Bool.true_and]; ac_rfl
          | some _ => simp only [Option.getD_some]; ac_rfl
      | false =>
        cases he : o.«else» with
        | none => rfl
        | some e =>
          rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold]
          have hvf : evalValidationFast vocabs { o with
              «if» := none
              «then» := none
              «else» := none
              allOf := some (e :: o.allOf.getD []) } v = evalValidationFast vocabs o v := rfl
          rw [hvf]
          cases evalValidationFast vocabs o v <;> cases vocabs.applicator <;> try rfl
          simp only [hif, he, evalFastNoAnnot_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            Bool.not_true, List.all_cons]
          cases o.allOf with
          | none => simp only [Option.getD_none, List.all_nil, Bool.and_true, Bool.true_and]; ac_rfl
          | some _ => simp only [Option.getD_some]; ac_rfl

private theorem flattenAllOfList_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (subs : List Schema) (v : Value) :
    (flattenAllOfList subs).all (evalFastNoAnnot vocabs · v) = subs.all (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | bool b => simp [flattenAllOfList, ih]
    | obj inner =>
      simp only [flattenAllOfList]
      cases hall : inner.allOf with
      | none => simp [ih]
      | some innerSubs =>
        dsimp only
        by_cases htr : isTrivialObj { inner with allOf := none } = true
        · simp only [htr, ↓reduceIte, List.all_append, List.all_cons, ih]
          congr 1
          unfold isTrivialObj at htr
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htr
          rcases htr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, _⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩,
            h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
          rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
          have hval : evalValidationB vocabs inner v = true := by
            unfold evalValidationB
            cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
          rw [hval]
          cases v <;> simp [ha, hall, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
        · simp [Bool.eq_false_iff.mpr htr, ih]

private theorem flattenAnyOfList_evalFast {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (subs : List Schema) (v : Value) :
    (flattenAnyOfList subs).any (evalFastNoAnnot vocabs · v) = subs.any (evalFastNoAnnot vocabs · v) := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | bool b => simp [flattenAnyOfList, ih]
    | obj inner =>
      simp only [flattenAnyOfList]
      cases hany : inner.anyOf with
      | none => simp [ih]
      | some innerSubs =>
        dsimp only
        by_cases htr : isTrivialObj { inner with anyOf := none } = true
        · simp only [htr, ↓reduceIte, List.any_append, List.any_cons, ih]
          congr 1
          unfold isTrivialObj at htr
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at htr
          rcases htr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
            h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, _⟩, h21⟩, h22⟩, h23⟩, h24⟩,
            h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
          rw [evalFastNoAnnot_obj_unfold, evalValidationFast_eq]
          have hval : evalValidationB vocabs inner v = true := by
            unfold evalValidationB
            cases vocabs.validation <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, optBool]
          rw [hval]
          cases v <;> simp [ha, hany, h19, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
        · simp [Bool.eq_false_iff.mpr htr, ih]

private theorem flattenCombinatorsObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj (flattenCombinatorsObj o)) v = evalFastNoAnnot vocabs (.obj o) v := by
  rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold]
  have hvf : evalValidationFast vocabs (flattenCombinatorsObj o) v = evalValidationFast vocabs o v := rfl
  rw [hvf]
  simp only [flattenCombinatorsObj, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases evalValidationFast vocabs o v
  · rfl
  · simp only [Bool.true_and]
    cases o.allOf <;> cases o.anyOf <;>
      simp only [Option.map_none, Option.map_some, flattenAllOfList_evalFast ha, flattenAnyOfList_evalFast ha] <;> rfl

private theorem optBool_or_of_disjoint {α : Type} {a b : Option α} (h : a = none ∨ b = none) (f : α → Bool) :
    optBool (a.or b) f = (optBool a f && optBool b f) := by
  rcases h with rfl | rfl
  · cases b <;> simp [Option.or, optBool]
  · cases a <;> simp [Option.or, optBool]

private theorem mergeSingletonAllOfObj_evalFast_eq {vocabs : Vocabularies} (ha : vocabs.applicator = true)
    (o : SchemaObj) (v : Value) :
    evalFastNoAnnot vocabs (.obj (mergeSingletonAllOfObj o)) v = evalFastNoAnnot vocabs (.obj o) v := by
  unfold mergeSingletonAllOfObj
  cases hall : o.allOf with
  | none => rfl
  | some subs =>
    cases subs with
    | nil => rfl
    | cons s rest =>
      cases rest with
      | cons _ _ => simp
      | nil =>
        cases s with
        | bool _ => simp
        | obj inner =>
          dsimp only
          by_cases hcan : canMergeDisjointObj { o with allOf := none } inner = true
          · simp only [hcan, ↓reduceIte]
            unfold canMergeDisjointObj at hcan
            simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at hcan
            rcases hcan with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
              hType⟩, hEnum⟩, hConst⟩, hMul⟩, hMax⟩, hEMax⟩, hMin⟩, hEMin⟩,
              hMaxL⟩, hMinL⟩, hPat⟩, hMaxI⟩, hMinI⟩, hUniq⟩, hMaxP⟩, hMinP⟩, hReq⟩, hDReq⟩,
              hInAll⟩, hAny⟩, hOne⟩, hNot⟩, hIte⟩, hArr⟩, hCont⟩, hObj⟩, hDep⟩, hPn⟩
            rw [evalFastNoAnnot_obj_unfold, evalFastNoAnnot_obj_unfold]
            simp only [hall, List.all_cons, List.all_nil, Bool.and_true]
            rw [evalFastNoAnnot_obj_unfold (o := inner),
                evalValidationFast_eq, evalValidationFast_eq, evalValidationFast_eq]
            have hval : evalValidationB vocabs { o with
                allOf := none
                «type» := o.«type».or inner.«type»
                «enum» := o.«enum».or inner.«enum»
                «const» := o.«const».or inner.«const»
                multipleOf := o.multipleOf.or inner.multipleOf
                maximum := o.maximum.or inner.maximum
                exclusiveMaximum := o.exclusiveMaximum.or inner.exclusiveMaximum
                minimum := o.minimum.or inner.minimum
                exclusiveMinimum := o.exclusiveMinimum.or inner.exclusiveMinimum
                maxLength := o.maxLength.or inner.maxLength
                minLength := o.minLength.or inner.minLength
                pattern := o.pattern.or inner.pattern
                maxItems := o.maxItems.or inner.maxItems
                minItems := o.minItems.or inner.minItems
                uniqueItems := o.uniqueItems.or inner.uniqueItems
                maxProperties := o.maxProperties.or inner.maxProperties
                minProperties := o.minProperties.or inner.minProperties
                required := o.required.or inner.required
                dependentRequired := o.dependentRequired.or inner.dependentRequired } v =
                (evalValidationB vocabs o v && evalValidationB vocabs inner v) := by
              unfold evalValidationB
              cases vocabs.validation with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [optBool_or_of_disjoint hType, optBool_or_of_disjoint hEnum, optBool_or_of_disjoint hConst,
                    optBool_or_of_disjoint hMul, optBool_or_of_disjoint hMax, optBool_or_of_disjoint hEMax,
                    optBool_or_of_disjoint hMin, optBool_or_of_disjoint hEMin, optBool_or_of_disjoint hMaxL,
                    optBool_or_of_disjoint hMinL, optBool_or_of_disjoint hPat, optBool_or_of_disjoint hMaxI,
                    optBool_or_of_disjoint hMinI, optBool_or_of_disjoint hUniq, optBool_or_of_disjoint hMaxP,
                    optBool_or_of_disjoint hMinP, optBool_or_of_disjoint hReq, optBool_or_of_disjoint hDReq]
                ac_rfl
            have hvalEq : evalValidationB vocabs { o with
                «type» := o.«type».or inner.«type»
                «enum» := o.«enum».or inner.«enum»
                «const» := o.«const».or inner.«const»
                multipleOf := o.multipleOf.or inner.multipleOf
                maximum := o.maximum.or inner.maximum
                exclusiveMaximum := o.exclusiveMaximum.or inner.exclusiveMaximum
                minimum := o.minimum.or inner.minimum
                exclusiveMinimum := o.exclusiveMinimum.or inner.exclusiveMinimum
                maxLength := o.maxLength.or inner.maxLength
                minLength := o.minLength.or inner.minLength
                pattern := o.pattern.or inner.pattern
                maxItems := o.maxItems.or inner.maxItems
                minItems := o.minItems.or inner.minItems
                uniqueItems := o.uniqueItems.or inner.uniqueItems
                maxProperties := o.maxProperties.or inner.maxProperties
                minProperties := o.minProperties.or inner.minProperties
                required := o.required.or inner.required
                dependentRequired := o.dependentRequired.or inner.dependentRequired
                allOf := none
                anyOf := o.anyOf.or inner.anyOf
                oneOf := o.oneOf.or inner.oneOf
                «not» := o.«not».or inner.«not»
                «if» := o.«if».or inner.«if»
                «then» := o.«then».or inner.«then»
                «else» := o.«else».or inner.«else»
                dependentSchemas := o.dependentSchemas.or inner.dependentSchemas
                prefixItems := o.prefixItems.or inner.prefixItems
                items := o.items.or inner.items
                contains := o.contains.or inner.contains
                minContains := o.minContains.or inner.minContains
                maxContains := o.maxContains.or inner.maxContains
                properties := o.properties.or inner.properties
                patternProperties := o.patternProperties.or inner.patternProperties
                additionalProperties := o.additionalProperties.or inner.additionalProperties
                propertyNames := o.propertyNames.or inner.propertyNames } v =
              (evalValidationB vocabs o v && evalValidationB vocabs inner v) := hval
            have hboolShuffle : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Bool),
                ((a1 && a2) && (((((b1 && b2) && (c1 && c2)) && (d1 && d2)) && (e1 && e2)) && (f1 && f2))) =
                (a1 && ((((((a2 && ((((b2 && c2) && d2) && e2) && f2)) && b1) && c1) && d1) && e1) && f1)) := by
              intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2; ac_rfl
            have hOrNone : ∀ {α : Type} (x : Option α), x.or none = x := fun x => by cases x <;> rfl
            have hNoneOr : ∀ {α : Type} (x : Option α), (none : Option α).or x = x := fun _ => rfl
            dsimp only
            simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hInAll, Bool.true_and, hvalEq]
            refine Eq.trans ?_ (hboolShuffle _ _ _ _ _ _ _ _ _ _ _ _)
            congr 1
            congr 1
            · congr 1
              · congr 1
                · congr 1
                  · rcases hAny with h | h
                    · simp [h, hNoneOr]
                    · simp [h, hOrNone]
                  · rcases hOne with h | h
                    · simp [h, hNoneOr]
                    · simp [h, hOrNone]
                · rcases hNot with h | h
                  · simp [h, hNoneOr]
                  · simp [h, hOrNone]
              · rcases hIte with ⟨⟨hi, ht⟩, he⟩ | ⟨⟨hi, ht⟩, he⟩
                · simp [hi, ht, he, hNoneOr]
                · simp [hi, ht, he, hOrNone]
            · cases v with
              | null | bool _ | num _ | str _ => rfl
              | arr xs =>
                dsimp only
                rcases hArr with ⟨hp1, hi1⟩ | ⟨hp2, hi2⟩ <;> rcases hCont with ⟨⟨hc1, hm1⟩, hx1⟩ | ⟨⟨hc2, hm2⟩, hx2⟩
                · simp only [hp1, hi1, hc1, hm1, hx1, hNoneOr, Bool.true_and]
                · simp only [hp1, hi1, hc2, hm2, hx2, hNoneOr, hOrNone, Bool.true_and, Bool.and_true]
                  ac_rfl
                · simp only [hp2, hi2, hc1, hm1, hx1, hNoneOr, hOrNone, Bool.true_and, Bool.and_true]
                · simp only [hp2, hi2, hc2, hm2, hx2, hOrNone, Bool.and_true]
              | obj fs =>
                dsimp only
                rcases hObj with ⟨⟨hp1, hpp1⟩, ha1⟩ | ⟨⟨hp2, hpp2⟩, ha2⟩
                · simp only [hp1, hpp1, ha1, hNoneOr, Bool.and_true]
                  have h4 : ∀ (a1 a2 b1 b2 b3 c1 c2 : Bool),
                      ((((((a1 && a2) && b1) && b2) && b3) && (c1 && c2))) =
                      ((a1 && c1) && (((((a2 && b1) && b2) && b3) && c2))) := by
                    intro a1 a2 b1 b2 b3 c1 c2; ac_rfl
                  refine Eq.trans ?_ (h4 _ _ _ _ _ _ _)
                  congr 1
                  · congr 1
                    · congr 1
                      · congr 1
                        · rcases hDep with h | h
                          · simp [h, hNoneOr]
                          · simp [h, hOrNone]
                  · rcases hPn with h | h
                    · simp [h, hNoneOr]
                    · simp [h, hOrNone]
                · simp only [hp2, hpp2, ha2, hOrNone, Bool.and_true]
                  have h4 : ∀ (a1 a2 b1 b2 b3 c1 c2 : Bool),
                      ((((((a1 && a2) && b1) && b2) && b3) && (c1 && c2))) =
                      ((((((a1 && b1) && b2) && b3) && c1)) && (a2 && c2)) := by
                    intro a1 a2 b1 b2 b3 c1 c2; ac_rfl
                  refine Eq.trans ?_ (h4 _ _ _ _ _ _ _)
                  congr 1
                  · congr 1
                    · congr 1
                      · congr 1
                        · rcases hDep with h | h
                          · simp [h, hNoneOr]
                          · simp [h, hOrNone]
                  · rcases hPn with h | h
                    · simp [h, hNoneOr]
                    · simp [h, hOrNone]
          · simp [hcan]

theorem simplifyForCompileLocal_evalFast_eq {vocabs : Vocabularies}
    (hv : vocabs.validation = true) (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplifyForCompileLocal s) v = evalFastNoAnnot vocabs s v := by
  cases s with
  | bool b => rfl
  | obj o =>
    unfold simplifyForCompileLocal
    rw [simplifyLocal_evalFast_eq hv ha, mergeSingletonAllOfObj_evalFast_eq ha,
        flattenCombinatorsObj_evalFast_eq ha, foldSiblingIteObj_evalFast_eq,
        dropVacuousObj_evalFast_eq]

/-- **Extended Compiler Simplifier Equivalence**: `simplifyForCompile` preserves `evalFastNoAnnot`. -/
theorem simplifyForCompile_evalFast_eq {vocabs : Vocabularies}
    (hv : vocabs.validation = true) (ha : vocabs.applicator = true)
    (s : Schema) (v : Value) :
    evalFastNoAnnot vocabs (simplifyForCompile s) v = evalFastNoAnnot vocabs s v := by
  unfold simplifyForCompile
  rw [bottomUp_evalFast_eq (simplifyForCompileLocal_evalFast_eq hv ha), simplify_evalFast_eq hv ha]

/-! Preservation of `mayNeedAnnotations = false` and `noSubVocabSwitch = true` for `simplifyForCompile` -/

private theorem dropVacuousObj_preserves_mayNeed (o : SchemaObj)
    (h : (Schema.obj o).mayNeedAnnotations = false) :
    (Schema.obj (dropVacuousObj o)).mayNeedAnnotations = false := by
  rw [obj_mayNeed_eq] at h ⊢
  simp only [Bool.or_eq_false_iff, dropVacuousObj] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, ?_⟩, ?_⟩, ?_⟩, h15⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hd : o.dependentSchemas with | none => rfl | some ds => rw [hd] at h12; cases ds <;> exact h12
  · cases hp : o.prefixItems with | none => rfl | some ps => rw [hp] at h13; cases ps <;> exact h13
  · cases hi : o.items with | none => rfl | some s => rw [hi] at h14; cases s with | obj _ => exact h14 | bool b => cases b <;> rfl
  · cases hp : o.properties with | none => rfl | some ps => rw [hp] at h16; cases ps <;> exact h16
  · cases hp : o.patternProperties with | none => rfl | some ps => rw [hp] at h17; cases ps <;> exact h17
  · cases ha : o.additionalProperties with | none => rfl | some s => rw [ha] at h18; cases s with | obj _ => exact h18 | bool b => cases b <;> rfl
  · cases hp : o.propertyNames with | none => rfl | some s => rw [hp] at h19; cases s with | obj _ => exact h19 | bool b => cases b <;> rfl

private theorem foldSiblingIteObj_preserves_mayNeed (o : SchemaObj)
    (h : (Schema.obj o).mayNeedAnnotations = false) :
    (Schema.obj (foldSiblingIteObj o)).mayNeedAnnotations = false := by
  unfold foldSiblingIteObj
  cases hif : o.«if» with
  | none => exact h
  | some ifS =>
    cases ifS with
    | obj _ => exact h
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => exact h
        | some t =>
          rw [obj_mayNeed_eq] at h ⊢
          simp only [Bool.or_eq_false_iff, ht, Schema.optMayNeed, Schema.optListMayNeed, Schema.listMayNeed] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, trivial⟩, trivial⟩, trivial⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          cases ha : o.allOf with
          | none => simp [Schema.listMayNeed, h10]
          | some ss => rw [ha] at h5; simp only [Schema.optListMayNeed] at h5; simp [h10, h5]
      | false =>
        cases he : o.«else» with
        | none => exact h
        | some e =>
          rw [obj_mayNeed_eq] at h ⊢
          simp only [Bool.or_eq_false_iff, he, Schema.optMayNeed, Schema.optListMayNeed, Schema.listMayNeed] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, trivial⟩, trivial⟩, trivial⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
          cases ha : o.allOf with
          | none => simp [Schema.listMayNeed, h11]
          | some ss => rw [ha] at h5; simp only [Schema.optListMayNeed] at h5; simp [h11, h5]

private theorem listMayNeed_append (a b : List Schema) :
    Schema.listMayNeed (a ++ b) = (Schema.listMayNeed a || Schema.listMayNeed b) := by
  induction a with
  | nil => simp [Schema.listMayNeed]
  | cons x rest ih => simp [Schema.listMayNeed, ih, Bool.or_assoc]

private theorem flattenAllOfList_preserves_mayNeed (subs : List Schema)
    (h : Schema.listMayNeed subs = false) :
    Schema.listMayNeed (flattenAllOfList subs) = false := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    simp only [Schema.listMayNeed, Bool.or_eq_false_iff] at h
    cases s with
    | bool b => simp [flattenAllOfList, Schema.listMayNeed, h.1, ih h.2]
    | obj inner =>
      simp only [flattenAllOfList]
      cases ha : inner.allOf with
      | none => simp [Schema.listMayNeed, h.1, ih h.2]
      | some innerSubs =>
        dsimp only
        split
        · rw [listMayNeed_append]
          have hin : Schema.listMayNeed innerSubs = false := by
            have h1 := h.1
            rw [obj_mayNeed_eq] at h1
            simp only [ha, Schema.optListMayNeed, Bool.or_eq_false_iff] at h1
            rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAll⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            exact hAll
          simp [hin, ih h.2]
        · simp [Schema.listMayNeed, h.1, ih h.2]

private theorem flattenAnyOfList_preserves_mayNeed (subs : List Schema)
    (h : Schema.listMayNeed subs = false) :
    Schema.listMayNeed (flattenAnyOfList subs) = false := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    simp only [Schema.listMayNeed, Bool.or_eq_false_iff] at h
    cases s with
    | bool b => simp [flattenAnyOfList, Schema.listMayNeed, h.1, ih h.2]
    | obj inner =>
      simp only [flattenAnyOfList]
      cases ha : inner.anyOf with
      | none => simp [Schema.listMayNeed, h.1, ih h.2]
      | some innerSubs =>
        dsimp only
        split
        · rw [listMayNeed_append]
          have hin : Schema.listMayNeed innerSubs = false := by
            have h1 := h.1
            rw [obj_mayNeed_eq] at h1
            simp only [ha, Schema.optListMayNeed, Bool.or_eq_false_iff] at h1
            rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hAny⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            exact hAny
          simp [hin, ih h.2]
        · simp [Schema.listMayNeed, h.1, ih h.2]

private theorem flattenCombinatorsObj_preserves_mayNeed (o : SchemaObj)
    (h : (Schema.obj o).mayNeedAnnotations = false) :
    (Schema.obj (flattenCombinatorsObj o)).mayNeedAnnotations = false := by
  rw [obj_mayNeed_eq] at h ⊢
  simp only [Bool.or_eq_false_iff, flattenCombinatorsObj] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, ?_⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  · cases ha : o.allOf with | none => rfl | some ss => rw [ha] at h5; exact flattenAllOfList_preserves_mayNeed ss h5
  · cases ha : o.anyOf with | none => rfl | some ss => rw [ha] at h6; exact flattenAnyOfList_preserves_mayNeed ss h6

private theorem optMayNeed_or {a b : Option Schema}
    (ha : Schema.optMayNeed a = false) (hb : Schema.optMayNeed b = false) :
    Schema.optMayNeed (a.or b) = false := by cases a <;> simp [Option.or, ha, hb]

private theorem optListMayNeed_or {a b : Option (List Schema)}
    (ha : Schema.optListMayNeed a = false) (hb : Schema.optListMayNeed b = false) :
    Schema.optListMayNeed (a.or b) = false := by cases a <;> simp [Option.or, ha, hb]

private theorem optAssocMayNeed_or {a b : Option (List (String × Schema))}
    (ha : Schema.optAssocMayNeed a = false) (hb : Schema.optAssocMayNeed b = false) :
    Schema.optAssocMayNeed (a.or b) = false := by cases a <;> simp [Option.or, ha, hb]

private theorem mergeSingletonAllOfObj_preserves_mayNeed (o : SchemaObj)
    (h : (Schema.obj o).mayNeedAnnotations = false) :
    (Schema.obj (mergeSingletonAllOfObj o)).mayNeedAnnotations = false := by
  unfold mergeSingletonAllOfObj
  cases hall : o.allOf with
  | none => exact h
  | some subs =>
    cases subs with
    | nil => exact h
    | cons s rest =>
      cases rest with
      | cons _ _ => simpa using h
      | nil =>
        cases s with
        | bool _ => simpa using h
        | obj inner =>
          dsimp only
          split
          · rw [obj_mayNeed_eq] at h ⊢
            simp only [Bool.or_eq_false_iff, hall, Schema.optListMayNeed, Schema.listMayNeed] at h ⊢
            rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨hin, _⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
            rw [obj_mayNeed_eq] at hin
            simp only [Bool.or_eq_false_iff] at hin
            rcases hin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, i6⟩, i7⟩, i8⟩, i9⟩, i10⟩, i11⟩, i12⟩, i13⟩, i14⟩, i15⟩, i16⟩, i17⟩, i18⟩, i19⟩
            exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, trivial⟩,
              optListMayNeed_or h6 i6⟩, optListMayNeed_or h7 i7⟩, optMayNeed_or h8 i8⟩,
              optMayNeed_or h9 i9⟩, optMayNeed_or h10 i10⟩, optMayNeed_or h11 i11⟩,
              optAssocMayNeed_or h12 i12⟩, optListMayNeed_or h13 i13⟩, optMayNeed_or h14 i14⟩,
              optMayNeed_or h15 i15⟩, optAssocMayNeed_or h16 i16⟩, optAssocMayNeed_or h17 i17⟩,
              optMayNeed_or h18 i18⟩, optMayNeed_or h19 i19⟩
          · exact h

private theorem simplifyForCompileLocal_preserves_mayNeed (s : Schema)
    (h : s.mayNeedAnnotations = false) :
    (simplifyForCompileLocal s).mayNeedAnnotations = false := by
  cases s with
  | bool _ => exact h
  | obj o =>
    unfold simplifyForCompileLocal
    exact simplifyBoolLocal_preserves_mayNeed _
      (tightenBoundsLocal_preserves_mayNeed _
        (pruneDeadKeywordsLocal_preserves_mayNeed _
          (mergeSingletonAllOfObj_preserves_mayNeed _
            (flattenCombinatorsObj_preserves_mayNeed _
              (foldSiblingIteObj_preserves_mayNeed _
                (dropVacuousObj_preserves_mayNeed o h))))))

theorem simplifyForCompile_preserves_mayNeed (s : Schema) (h : s.mayNeedAnnotations = false) :
    (simplifyForCompile s).mayNeedAnnotations = false :=
  bottomUp_preserves_mayNeed simplifyForCompileLocal_preserves_mayNeed _
    (simplify_preserves_mayNeed s h)

private theorem dropVacuousObj_preserves_noSub (o : SchemaObj)
    (h : noSubVocabSwitch (.obj o) = true) :
    noSubVocabSwitch (.obj (dropVacuousObj o)) = true := by
  unfold noSubVocabSwitch at h ⊢
  unfold dropVacuousObj
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩, ?_⟩, ?_⟩, h11⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hd : o.dependentSchemas with | none => rfl | some ds => rw [hd] at h8; cases ds <;> exact h8
  · cases hp : o.prefixItems with | none => rfl | some ps => rw [hp] at h9; cases ps <;> exact h9
  · cases hi : o.items with | none => rfl | some s => rw [hi] at h10; cases s with | obj _ => exact h10 | bool b => cases b <;> simp [optBool, noVocabSwitch]
  · cases hp : o.properties with | none => rfl | some ps => rw [hp] at h12; cases ps <;> exact h12
  · cases hp : o.patternProperties with | none => rfl | some ps => rw [hp] at h13; cases ps <;> exact h13
  · cases ha : o.additionalProperties with | none => rfl | some s => rw [ha] at h14; cases s with | obj _ => exact h14 | bool b => cases b <;> simp [optBool, noVocabSwitch]
  · cases hp : o.propertyNames with | none => rfl | some s => rw [hp] at h15; cases s with | obj _ => exact h15 | bool b => cases b <;> simp [optBool, noVocabSwitch]

private theorem foldSiblingIteObj_preserves_noSub (o : SchemaObj)
    (h : noSubVocabSwitch (.obj o) = true) :
    noSubVocabSwitch (.obj (foldSiblingIteObj o)) = true := by
  unfold foldSiblingIteObj
  cases hif : o.«if» with
  | none => exact h
  | some ifS =>
    cases ifS with
    | obj _ => exact h
    | bool b =>
      cases b with
      | true =>
        cases ht : o.«then» with
        | none => exact h
        | some t =>
          unfold noSubVocabSwitch at h ⊢
          simp only [ht, optBool, Bool.and_eq_true] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, trivial⟩, trivial⟩, trivial⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          cases ha : o.allOf with
          | none => simp [h6]
          | some ss => rw [ha] at h1; simp [h6, h1]
      | false =>
        cases he : o.«else» with
        | none => exact h
        | some e =>
          unfold noSubVocabSwitch at h ⊢
          simp only [he, optBool, Bool.and_eq_true] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, trivial⟩, trivial⟩, trivial⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          cases ha : o.allOf with
          | none => simp [h7]
          | some ss => rw [ha] at h1; simp [h7, h1]

private theorem flattenAllOfList_preserves_noVocab (subs : List Schema)
    (h : subs.all noVocabSwitch = true) :
    (flattenAllOfList subs).all noVocabSwitch = true := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases s with
    | bool b => simp [flattenAllOfList, h.1, ih h.2]
    | obj inner =>
      simp only [flattenAllOfList]
      cases ha : inner.allOf with
      | none => simp [h.1, ih h.2]
      | some innerSubs =>
        dsimp only
        split
        · rw [List.all_append, Bool.and_eq_true]
          have hin : innerSubs.all noVocabSwitch = true := by
            have hsub := noVocabSwitch_imp_noSub (.obj inner) h.1
            unfold noSubVocabSwitch at hsub
            simp only [ha, optBool, Bool.and_eq_true] at hsub
            rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAll, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            exact hAll
          exact ⟨hin, ih h.2⟩
        · simp [h.1, ih h.2]

private theorem flattenAnyOfList_preserves_noVocab (subs : List Schema)
    (h : subs.all noVocabSwitch = true) :
    (flattenAnyOfList subs).all noVocabSwitch = true := by
  induction subs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases s with
    | bool b => simp [flattenAnyOfList, h.1, ih h.2]
    | obj inner =>
      simp only [flattenAnyOfList]
      cases ha : inner.anyOf with
      | none => simp [h.1, ih h.2]
      | some innerSubs =>
        dsimp only
        split
        · rw [List.all_append, Bool.and_eq_true]
          have hin : innerSubs.all noVocabSwitch = true := by
            have hsub := noVocabSwitch_imp_noSub (.obj inner) h.1
            unfold noSubVocabSwitch at hsub
            simp only [ha, optBool, Bool.and_eq_true] at hsub
            rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hAny⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            exact hAny
          exact ⟨hin, ih h.2⟩
        · simp [h.1, ih h.2]

private theorem flattenCombinatorsObj_preserves_noSub (o : SchemaObj)
    (h : noSubVocabSwitch (.obj o) = true) :
    noSubVocabSwitch (.obj (flattenCombinatorsObj o)) = true := by
  unfold noSubVocabSwitch at h ⊢
  unfold flattenCombinatorsObj
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  · cases ha : o.allOf with | none => rfl | some ss => rw [ha] at h1; exact flattenAllOfList_preserves_noVocab ss h1
  · cases ha : o.anyOf with | none => rfl | some ss => rw [ha] at h2; exact flattenAnyOfList_preserves_noVocab ss h2

private theorem optBool_or_true {α : Type} {a b : Option α} {f : α → Bool}
    (ha : optBool a f = true) (hb : optBool b f = true) :
    optBool (a.or b) f = true := by
  cases a with
  | none => simpa [Option.or] using hb
  | some _ => simpa [Option.or] using ha

private theorem mergeSingletonAllOfObj_preserves_noSub (o : SchemaObj)
    (h : noSubVocabSwitch (.obj o) = true) :
    noSubVocabSwitch (.obj (mergeSingletonAllOfObj o)) = true := by
  unfold mergeSingletonAllOfObj
  cases hall : o.allOf with
  | none => exact h
  | some subs =>
    cases subs with
    | nil => exact h
    | cons s rest =>
      cases rest with
      | cons _ _ => simpa using h
      | nil =>
        cases s with
        | bool _ => simpa using h
        | obj inner =>
          dsimp only
          split
          · unfold noSubVocabSwitch at h ⊢
            simp only [hall, optBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
            rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hin, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
            have hsub := noVocabSwitch_imp_noSub (.obj inner) hin
            unfold noSubVocabSwitch at hsub
            simp only [Bool.and_eq_true] at hsub
            rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩, i10⟩, i11⟩, i12⟩, i13⟩, i14⟩, i15⟩
            exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, optBool_or_true h2 i2⟩, optBool_or_true h3 i3⟩,
              optBool_or_true h4 i4⟩, optBool_or_true h5 i5⟩, optBool_or_true h6 i6⟩,
              optBool_or_true h7 i7⟩, optBool_or_true h8 i8⟩, optBool_or_true h9 i9⟩,
              optBool_or_true h10 i10⟩, optBool_or_true h11 i11⟩, optBool_or_true h12 i12⟩,
              optBool_or_true h13 i13⟩, optBool_or_true h14 i14⟩, optBool_or_true h15 i15⟩
          · exact h

private theorem dropVacuousObj_id (o : SchemaObj) : (dropVacuousObj o).id = o.id := rfl
private theorem dropVacuousObj_schemaUri (o : SchemaObj) : (dropVacuousObj o).schemaUri = o.schemaUri := rfl
private theorem flattenCombinatorsObj_id (o : SchemaObj) : (flattenCombinatorsObj o).id = o.id := rfl
private theorem flattenCombinatorsObj_schemaUri (o : SchemaObj) : (flattenCombinatorsObj o).schemaUri = o.schemaUri := rfl

private theorem foldSiblingIteObj_id (o : SchemaObj) : (foldSiblingIteObj o).id = o.id := by
  unfold foldSiblingIteObj
  cases o.«if» with
  | none => rfl
  | some ifS => cases ifS with | obj _ => rfl | bool b => cases b <;> cases o.«then» <;> cases o.«else» <;> rfl

private theorem foldSiblingIteObj_schemaUri (o : SchemaObj) : (foldSiblingIteObj o).schemaUri = o.schemaUri := by
  unfold foldSiblingIteObj
  cases o.«if» with
  | none => rfl
  | some ifS => cases ifS with | obj _ => rfl | bool b => cases b <;> cases o.«then» <;> cases o.«else» <;> rfl

private theorem mergeSingletonAllOfObj_id (o : SchemaObj) : (mergeSingletonAllOfObj o).id = o.id := by
  unfold mergeSingletonAllOfObj
  cases o.allOf with
  | none => rfl
  | some ss =>
    cases ss with
    | nil => rfl
    | cons s r => cases r with | cons _ _ => simp | nil => cases s with | bool _ => simp | obj _ => dsimp only; split <;> rfl

private theorem mergeSingletonAllOfObj_schemaUri (o : SchemaObj) : (mergeSingletonAllOfObj o).schemaUri = o.schemaUri := by
  unfold mergeSingletonAllOfObj
  cases o.allOf with
  | none => rfl
  | some ss =>
    cases ss with
    | nil => rfl
    | cons s r => cases r with | cons _ _ => simp | nil => cases s with | bool _ => simp | obj _ => dsimp only; split <;> rfl

private theorem simplifyForCompileLocal_preserves_noSub (s : Schema)
    (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (simplifyForCompileLocal s) = true := by
  cases s with
  | bool _ => exact h
  | obj o =>
    unfold simplifyForCompileLocal
    exact simplifyBoolLocal_preserves_noSub _
      (tightenBoundsLocal_preserves_noSub _
        (pruneDeadKeywordsLocal_preserves_noSub _
          (mergeSingletonAllOfObj_preserves_noSub _
            (flattenCombinatorsObj_preserves_noSub _
              (foldSiblingIteObj_preserves_noSub _
                (dropVacuousObj_preserves_noSub o h))))))

private theorem simplifyForCompileLocal_preserves_noVocab (s : Schema)
    (h : noVocabSwitch s = true) :
    noVocabSwitch (simplifyForCompileLocal s) = true := by
  cases s with
  | bool _ => exact h
  | obj o =>
    rw [noVocabSwitch_obj_unfold, Bool.and_eq_true] at h
    unfold simplifyForCompileLocal
    have hns := mergeSingletonAllOfObj_preserves_noSub _
      (flattenCombinatorsObj_preserves_noSub _
        (foldSiblingIteObj_preserves_noSub _
          (dropVacuousObj_preserves_noSub o h.2)))
    have hroot : !((mergeSingletonAllOfObj (flattenCombinatorsObj (foldSiblingIteObj (dropVacuousObj o)))).id.isSome &&
        (mergeSingletonAllOfObj (flattenCombinatorsObj (foldSiblingIteObj (dropVacuousObj o)))).schemaUri.isSome) = true := by
      rw [mergeSingletonAllOfObj_id, flattenCombinatorsObj_id, foldSiblingIteObj_id, dropVacuousObj_id,
          mergeSingletonAllOfObj_schemaUri, flattenCombinatorsObj_schemaUri, foldSiblingIteObj_schemaUri, dropVacuousObj_schemaUri]
      exact h.1
    have hnv : noVocabSwitch (.obj (mergeSingletonAllOfObj (flattenCombinatorsObj (foldSiblingIteObj (dropVacuousObj o))))) = true := by
      rw [noVocabSwitch_obj_unfold, Bool.and_eq_true]
      exact ⟨hroot, hns⟩
    exact simplifyBoolLocal_preserves_noVocab _
      (tightenBoundsLocal_preserves_noVocab _
        (pruneDeadKeywordsLocal_preserves_noVocab _ hnv))

theorem simplifyForCompile_preserves_noSub (s : Schema) (h : noSubVocabSwitch s = true) :
    noSubVocabSwitch (simplifyForCompile s) = true :=
  bottomUp_preserves_noSubVocabSwitch
    simplifyForCompileLocal_preserves_noVocab simplifyForCompileLocal_preserves_noSub _
    (simplify_preserves_noSub s h)

theorem simplifyForCompile_validates_iff (reg : Registry) (ctx : EvalCtx) (s : Schema) (v : Value)
    (hv : ctx.spec.vocabularies.validation = true)
    (ha : ctx.spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    Validates reg ctx (simplifyForCompile s) v ↔ Validates reg ctx s v := by
  rw [← evalFastNoAnnot_iff_validates reg ctx (simplifyForCompile s) v
        (simplifyForCompile_preserves_mayNeed s hno) (simplifyForCompile_preserves_noSub s hns),
      ← evalFastNoAnnot_iff_validates reg ctx s v hno hns,
      simplifyForCompile_evalFast_eq hv ha s v]

theorem simplifyForCompile_validatesClosed_iff (spec : Specification) (s : Schema) (v : Value)
    (hv : spec.vocabularies.validation = true)
    (ha : spec.vocabularies.applicator = true)
    (hno : s.mayNeedAnnotations = false) (hns : noSubVocabSwitch s = true) :
    ValidatesClosed spec (simplifyForCompile s) v ↔ ValidatesClosed spec s v :=
  simplifyForCompile_validates_iff Registry.empty
    { instanceLocation := JsonPointer.empty
      baseUri := ""
      schemaPointer := JsonPointer.empty
      spec := spec
      dynamicScope := DynamicScope.singleton "" spec }
    s v hv ha hno hns

end Jsonschema.Optimize
