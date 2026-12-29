module

public import Jsonschema.Data.Decimal
public import Jsonschema.Data.Value
public import Jsonschema.Data.Pointer
public import Url.RFC3986
public import Jsonschema.Data.Regex
public import Jsonschema.Schema

@[expose] public section

universe u v

namespace Jsonschema

/-!
# Refined Keyword & Deserialization Types for Dialect-Specific JSON Schemas

Provides "parse, don't validate" types so invalid JSON Schema keywords are rejected at
deserialization time with structured `SchemaError` diagnostics rather than represented in
the AST:

- `SchemaError`: structured deserialization error with exact JSON Pointer path
- `PosDecimal`: strictly positive `Decimal` (`0 < val.mantissa`) for `multipleOf`
- `NonEmptyList α`: guaranteed non-empty list for `allOf`, `anyOf`, `oneOf`, `prefixItems`
- `TypeConstraint`: non-empty, deduplicated `SimpleType` constraint for `type`
- `UniqueStrings`: deduplicated string list for `required` & `dependentRequired`
- `RegexPattern`: validated & pre-compiled ECMA-262 regex for `pattern` & `patternProperties`
- `UriRef`, `Draft202012Id`, `Draft202012Anchor`, `V1Id`, `V1SchemaUri`, `V1Anchor`, `V1DynamicRef`
- `UnknownFields known`: extension keywords guaranteed disjoint from `known` (enabling
  unconditional round-trip `fromValue (toValue s) = .ok s`!)
-/

/-! ### 1. Structured Deserialization Error -/

structure SchemaError where
  pointer : JsonPointer := JsonPointer.empty
  message : String
  deriving Repr, DecidableEq, BEq, Inhabited

namespace SchemaError

def atPtr (ptr : JsonPointer) (msg : String) : SchemaError :=
  { pointer := ptr, message := msg }

def toString (e : SchemaError) : String :=
  if e.pointer.tokens.isEmpty then e.message
  else s!"at '{e.pointer.toUriFragment}': {e.message}"

instance : ToString SchemaError := ⟨toString⟩

instance : Lean.ToJson SchemaError where
  toJson e := Lean.Json.mkObj
    [ ("pointer", Lean.toJson e.pointer)
    , ("message", .str e.message) ]

instance : LawfulBEq SchemaError where
  eq_of_beq {a b} h := by
    cases a with | mk p1 m1 =>
    cases b with | mk p2 m2 =>
    have ⟨hp, hm⟩ : (p1 == p2) = true ∧ (m1 == m2) = true := Bool.and_eq_true _ _ |>.mp h
    rw [eq_of_beq hp, eq_of_beq hm]
  rfl {a} := by
    cases a with | mk p m =>
    exact Bool.and_eq_true _ _ |>.mpr ⟨beq_self_eq_true p, beq_self_eq_true m⟩

end SchemaError

/-! ### 2. Decidable Distinctness Helper -/

/-- Decidable check that all elements in a list are pairwise distinct (`BEq`). -/
def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: rest => !(rest.any (· == x)) && allDistinct rest

theorem allDistinct_nil {α : Type} [BEq α] : allDistinct ([] : List α) = true := rfl

theorem allDistinct_singleton {α : Type} [BEq α] (x : α) : allDistinct [x] = true := rfl

/-! ### 3. Strictly Positive Decimal (`multipleOf`) -/

/-- A strictly positive arbitrary-precision decimal (`0 < val.mantissa`), used for `multipleOf`. -/
structure PosDecimal where
  val : Decimal
  pos : 0 < val.mantissa
  deriving DecidableEq

namespace PosDecimal

instance : BEq PosDecimal := ⟨fun a b => a.val == b.val⟩

instance : Repr PosDecimal where
  reprPrec p n := Repr.addAppParen ("PosDecimal.mk " ++ reprArg p.val) n

instance : ToString PosDecimal := ⟨fun p => toString p.val⟩

instance : Inhabited PosDecimal := ⟨⟨Decimal.ofInt 1, by decide⟩⟩

def ofNat (n : Nat) (h : 0 < n := by omega) : PosDecimal :=
  ⟨Decimal.ofInt (Int.ofNat n), by simp [Decimal.ofInt]; omega⟩

def ofDecimal (d : Decimal) : Except String PosDecimal :=
  if h : 0 < d.mantissa then .ok ⟨d, h⟩
  else .error s!"expected strictly positive number (> 0), got {d}"

def ofValue (ptr : JsonPointer) : Value → Except SchemaError PosDecimal
  | .num d =>
    if h : 0 < d.mantissa then .ok ⟨d, h⟩
    else .error (SchemaError.atPtr ptr s!"'multipleOf' must be strictly greater than 0, got {d}")
  | _ => .error (SchemaError.atPtr ptr "'multipleOf' must be a number")

def toValue (p : PosDecimal) : Value := .num p.val

@[ext] theorem ext {a b : PosDecimal} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : LawfulBEq PosDecimal where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.val) (b := b.val) h)
  rfl {a} := beq_self_eq_true a.val

instance : Lean.ToJson PosDecimal := ⟨fun p => Lean.toJson p.val⟩

theorem ofValue_toValue (ptr : JsonPointer) (p : PosDecimal) :
    PosDecimal.ofValue ptr p.toValue = .ok p := by
  simp [ofValue, toValue, p.pos]

end PosDecimal

/-! ### 4. Structurally Non-Empty List (`allOf`, `anyOf`, `oneOf`, `prefixItems`) -/

/-- A non-empty list (`head :: tail`), making empty `allOf`/`anyOf`/`oneOf`/`prefixItems` unrepresentable. -/
@[ext] structure NonEmptyList (α : Type u) where
  head : α
  tail : List α
  deriving Repr, DecidableEq, Inhabited

namespace NonEmptyList

def singleton {α : Type u} (a : α) : NonEmptyList α := ⟨a, []⟩

def toList {α : Type u} (xs : NonEmptyList α) : List α := xs.head :: xs.tail

def fromList? {α : Type u} : List α → Option (NonEmptyList α)
  | [] => none
  | h :: t => some ⟨h, t⟩

def length {α : Type u} (xs : NonEmptyList α) : Nat := 1 + xs.tail.length

def map {α : Type u} {β : Type v} (f : α → β) (xs : NonEmptyList α) : NonEmptyList β :=
  ⟨f xs.head, xs.tail.map f⟩

theorem fromList?_toList {α : Type u} (xs : NonEmptyList α) :
    fromList? xs.toList = some xs := rfl

theorem toList_ne_nil {α : Type u} (xs : NonEmptyList α) : xs.toList ≠ [] := by
  simp [toList]

theorem toList_map {α : Type u} {β : Type v} (f : α → β) (xs : NonEmptyList α) :
    (xs.map f).toList = xs.toList.map f := rfl

theorem map_id {α : Type u} (xs : NonEmptyList α) : xs.map id = xs := by
  cases xs; simp [map]

theorem map_comp {α β γ : Type u} (g : β → γ) (f : α → β) (xs : NonEmptyList α) :
    (xs.map f).map g = xs.map (g ∘ f) := by
  cases xs; simp [map]

end NonEmptyList

/-! ### 5. Non-Empty Deduplicated `TypeConstraint` (`type`) -/

theorem SimpleType.ofString?_toString (t : SimpleType) :
    SimpleType.ofString? t.toString = some t := by
  cases t <;> rfl

/--
Typed representation of JSON Schema's `type` keyword:
either a single `SimpleType` (e.g. `"string"`) or a non-empty, duplicate-free array
of `SimpleType`s (e.g. `["string", "null"]`).
-/
inductive TypeConstraint where
  | single (t : SimpleType)
  | many (types : NonEmptyList SimpleType) (distinct : allDistinct types.toList = true := by decide)
  deriving DecidableEq

namespace TypeConstraint

instance : BEq TypeConstraint where
  beq
    | .single a, .single b => a == b
    | .many a _, .many b _ => a == b
    | _, _ => false

instance : LawfulBEq TypeConstraint where
  eq_of_beq {a b} h := by
    cases a with
    | single t1 =>
      cases b with
      | single t2 => exact congrArg TypeConstraint.single (eq_of_beq (a := t1) (b := t2) h)
      | many _ _ => cases h
    | many ts1 d1 =>
      cases b with
      | single _ => cases h
      | many ts2 d2 =>
        have ht : ts1 = ts2 := eq_of_beq (a := ts1) (b := ts2) h
        subst ht; rfl
  rfl {a} := by
    cases a with
    | single t => exact beq_self_eq_true t
    | many ts _ => exact beq_self_eq_true ts

instance : Repr TypeConstraint where
  reprPrec tc n :=
    match tc with
    | .single t => Repr.addAppParen ("TypeConstraint.single " ++ reprArg t) n
    | .many ts _ => Repr.addAppParen ("TypeConstraint.many " ++ reprArg ts) n

instance : Inhabited TypeConstraint := ⟨.single .null⟩

def toList : TypeConstraint → List SimpleType
  | .single t => [t]
  | .many ts _ => ts.toList

theorem toList_ne_nil (tc : TypeConstraint) : tc.toList ≠ [] := by
  cases tc <;> simp [toList, NonEmptyList.toList]

def matchesProp (tc : TypeConstraint) (v : Value) : Prop :=
  ∃ t ∈ tc.toList, t.matchesProp v

def matchesB (tc : TypeConstraint) (v : Value) : Bool :=
  tc.toList.any (·.matchesB v)

theorem matchesB_iff (tc : TypeConstraint) (v : Value) :
    tc.matchesB v = true ↔ tc.matchesProp v := by
  simp [matchesB, matchesProp, SimpleType.matchesB_iff]

def toValue : TypeConstraint → Value
  | .single t => .str t.toString
  | .many ts _ => .arr (ts.toList.map fun t => .str t.toString)

def parseTypeList (ptr : JsonPointer) : Nat → List Value → Except SchemaError (List SimpleType)
  | _, [] => .ok []
  | idx, v :: rest =>
    match v with
    | .str s =>
      match SimpleType.ofString? s with
      | some t => (parseTypeList ptr (idx + 1) rest).map (t :: ·)
      | none => .error (SchemaError.atPtr (ptr.pushIndex idx) s!"unknown JSON Schema type '{s}'")
    | _ => .error (SchemaError.atPtr (ptr.pushIndex idx) "elements of 'type' array must be strings")

private theorem parseTypeList_map_toString (ptr : JsonPointer) (idx : Nat) (ts : List SimpleType) :
    parseTypeList ptr idx (ts.map fun t => Value.str t.toString) = .ok ts := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, parseTypeList, SimpleType.ofString?_toString, ih (idx + 1), Except.map]

def ofValue (ptr : JsonPointer) : Value → Except SchemaError TypeConstraint
  | .str s =>
    match SimpleType.ofString? s with
    | some t => .ok (.single t)
    | none => .error (SchemaError.atPtr ptr s!"unknown JSON Schema type '{s}'")
  | .arr xs =>
    match parseTypeList ptr 0 xs with
    | .error e => .error e
    | .ok ts =>
      match NonEmptyList.fromList? ts with
      | none => .error (SchemaError.atPtr ptr "'type' array must be non-empty")
      | some nel =>
        if h : allDistinct nel.toList = true then
          .ok (.many nel h)
        else
          .error (SchemaError.atPtr ptr "'type' array must not contain duplicate types")
  | _ => .error (SchemaError.atPtr ptr "'type' must be a string or non-empty array of unique type names")

theorem ofValue_toValue (ptr : JsonPointer) (tc : TypeConstraint) :
    TypeConstraint.ofValue ptr tc.toValue = .ok tc := by
  cases tc with
  | single t =>
    simp [toValue, ofValue, SimpleType.ofString?_toString]
  | many ts hd =>
    simp only [toValue, ofValue, parseTypeList_map_toString, NonEmptyList.fromList?_toList, hd, ↓reduceDIte]

end TypeConstraint

/-! ### 6. Deduplicated String List (`required`, `dependentRequired`) -/

/-- A duplicate-free list of strings, matching `stringArray` (`uniqueItems: true`) in the metaschemas. -/
structure UniqueStrings where
  items : List String
  distinct : allDistinct items = true := by decide
  deriving DecidableEq

namespace UniqueStrings

@[ext] theorem ext {a b : UniqueStrings} (h : a.items = b.items) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq UniqueStrings := ⟨fun a b => a.items == b.items⟩

instance : LawfulBEq UniqueStrings where
  eq_of_beq {a b} h := by
    cases a with | mk xs1 d1 =>
    cases b with | mk xs2 d2 =>
    have hi : xs1 = xs2 := eq_of_beq (a := xs1) (b := xs2) h
    subst hi; rfl
  rfl {a} := beq_self_eq_true a.items

instance : Lean.ToJson UniqueStrings := ⟨fun u => .arr (u.items.map Lean.Json.str).toArray⟩

instance : Repr UniqueStrings where
  reprPrec u n := Repr.addAppParen ("UniqueStrings.mk " ++ reprArg u.items) n

instance : Inhabited UniqueStrings := ⟨⟨[], rfl⟩⟩

def empty : UniqueStrings := ⟨[], rfl⟩

def toValue (u : UniqueStrings) : Value := .arr (u.items.map .str)

def parseStringList (ptr : JsonPointer) : Nat → List Value → Except SchemaError (List String)
  | _, [] => .ok []
  | idx, v :: rest =>
    match v with
    | .str s => (parseStringList ptr (idx + 1) rest).map (s :: ·)
    | _ => .error (SchemaError.atPtr (ptr.pushIndex idx) "expected string")

private theorem parseStringList_map_str (ptr : JsonPointer) (idx : Nat) (ss : List String) :
    parseStringList ptr idx (ss.map Value.str) = .ok ss := by
  induction ss generalizing idx with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, parseStringList, ih (idx + 1), Except.map]

def ofValue (ptr : JsonPointer) : Value → Except SchemaError UniqueStrings
  | .arr xs =>
    match parseStringList ptr 0 xs with
    | .error e => .error e
    | .ok ss =>
      if h : allDistinct ss = true then .ok ⟨ss, h⟩
      else .error (SchemaError.atPtr ptr "string array must have unique items")
  | _ => .error (SchemaError.atPtr ptr "expected array of unique strings")

theorem ofValue_toValue (ptr : JsonPointer) (u : UniqueStrings) :
    UniqueStrings.ofValue ptr u.toValue = .ok u := by
  cases u with
  | mk items hd =>
    simp only [toValue, ofValue, parseStringList_map_str, hd, ↓reduceDIte]

end UniqueStrings

/-! ### 7. Validated, Pre-Compiled ECMA-262 Regular Expression (`pattern`, `patternProperties`) -/

/--
A validated ECMA-262 regular expression storing its source string, pre-compiled `Regex.Compiled`
AST, and formal proof that `Regex.compile source = .ok compiled`.
-/
structure RegexPattern where
  source : String
  compiled : Regex.Compiled
  valid : Regex.compile source = .ok compiled

namespace RegexPattern

@[ext] theorem ext {a b : RegexPattern} (h : a.source = b.source) : a = b := by
  cases a with
  | mk sa ca va =>
    cases b with
    | mk sb cb vb =>
      simp only at h
      subst h
      rw [va] at vb
      injection vb with hceq
      subst hceq
      rfl

instance : BEq RegexPattern := ⟨fun a b => a.source == b.source⟩

instance : LawfulBEq RegexPattern where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.source) (b := b.source) h)
  rfl {a} := beq_self_eq_true a.source

instance : Lean.ToJson RegexPattern := ⟨fun p => .str p.source⟩

instance : DecidableEq RegexPattern := fun a b =>
  if h : a.source = b.source then isTrue (ext h)
  else isFalse fun hab => h (congrArg RegexPattern.source hab)

instance : Repr RegexPattern where
  reprPrec p n := Repr.addAppParen ("RegexPattern.ofValid " ++ reprArg p.source) n

instance : ToString RegexPattern := ⟨fun p => p.source⟩

def parse (s : String) : Except String RegexPattern :=
  match h : Regex.compile s with
  | .ok c => .ok ⟨s, c, h⟩
  | .error e => .error e

/-- Construct a `RegexPattern` from a compile-time-validated string literal via kernel reduction. -/
def ofValid (s : String) (h : (parse s).isOk = true := by decide) : RegexPattern :=
  match hp : parse s with
  | .ok p => p
  | .error _ => False.elim (by rw [hp] at h; cases h)

theorem ofValid_source (s : String) (h : (parse s).isOk = true) :
    (ofValid s h).source = s := by
  unfold ofValid
  split
  · rename_i p hp
    unfold parse at hp
    split at hp
    · injection hp with hpeq; subst hpeq; rfl
    · cases hp
  · rename_i e he
    rw [he] at h; cases h

def ofValue (ptr : JsonPointer) : Value → Except SchemaError RegexPattern
  | .str s =>
    match parse s with
    | .ok p => .ok p
    | .error e => .error (SchemaError.atPtr ptr s!"invalid ECMA-262 regex '{s}': {e}")
  | _ => .error (SchemaError.atPtr ptr "expected regex pattern string")

def toValue (p : RegexPattern) : Value := .str p.source

@[inline] def isMatch (p : RegexPattern) (input : String) : Bool :=
  Regex.isMatch p.compiled input

theorem isMatch_eq_test (p : RegexPattern) (input : String) :
    p.isMatch input = Regex.test p.source input :=
  (Regex.test_eq_isMatch p.valid input).symm

theorem parse_source (p : RegexPattern) : RegexPattern.parse p.source = .ok p := by
  unfold parse
  split
  · rename_i c hc
    have h1 := p.valid
    rw [hc] at h1
    injection h1 with hceq
    cases p
    simp only at hceq
    subst hceq
    rfl
  · rename_i e he
    rw [p.valid] at he
    cases he

theorem ofValue_toValue (ptr : JsonPointer) (p : RegexPattern) :
    RegexPattern.ofValue ptr p.toValue = .ok p := by
  simp [ofValue, toValue, parse_source]

end RegexPattern

/-! ### 8. Typed URI References & Dialect-Specific `$id` / `$anchor` / `$dynamicRef` -/

/-- A URI / IRI reference string (RFC 3986 / RFC 3987), used for `$ref`, `$schema`, Draft 2020-12 `$dynamicRef`, `$vocabulary` keys. -/
@[ext] structure UriRef where
  raw : String
  deriving Repr, DecidableEq, Hashable, Inhabited

namespace UriRef

instance : ToString UriRef := ⟨fun u => u.raw⟩

def toReference (u : UriRef) : Url.RFC3986.Reference := Url.RFC3986.parse u.raw

def toValue (u : UriRef) : Value := .str u.raw

def ofValue (ptr : JsonPointer) : Value → Except SchemaError UriRef
  | .str s => .ok ⟨s⟩
  | _ => .error (SchemaError.atPtr ptr "expected URI reference string")

theorem ofValue_toValue (ptr : JsonPointer) (u : UriRef) :
    UriRef.ofValue ptr u.toValue = .ok u := rfl

end UriRef

/-- Helper checking that a character list has no non-empty fragment (`^[^#]*#?$`, Draft 2020-12 `$id`). -/
def noNonEmptyFragmentChars : List Char → Bool
  | [] => true
  | '#' :: [] => true
  | '#' :: _ :: _ => false
  | _ :: rest => noNonEmptyFragmentChars rest

/-- Draft 2020-12 `$id` validator: URI reference with no non-empty fragment (`^[^#]*#?$`). -/
def isValidDraft202012Id (s : String) : Bool :=
  noNonEmptyFragmentChars s.toList

/-- Typed Draft 2020-12 `$id` (forbids non-empty fragments per Draft 2020-12 Core §8.2.1). -/
structure Draft202012Id where
  raw : String
  valid : isValidDraft202012Id raw = true := by decide
  deriving DecidableEq

namespace Draft202012Id

@[ext] theorem ext {a b : Draft202012Id} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq Draft202012Id := ⟨fun a b => a.raw == b.raw⟩
instance : LawfulBEq Draft202012Id where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.raw) (b := b.raw) h)
  rfl {a} := beq_self_eq_true a.raw
instance : Repr Draft202012Id where
  reprPrec x n := Repr.addAppParen ("Draft202012Id.mk " ++ reprArg x.raw) n
instance : ToString Draft202012Id := ⟨fun x => x.raw⟩
instance : Inhabited Draft202012Id := ⟨⟨"", by simp [isValidDraft202012Id, noNonEmptyFragmentChars]⟩⟩

def parse (s : String) : Except String Draft202012Id :=
  if h : isValidDraft202012Id s = true then .ok ⟨s, h⟩
  else .error s!"Draft 2020-12 '$id' must not contain a non-empty fragment: '{s}'"

def toValue (x : Draft202012Id) : Value := .str x.raw

def ofValue (ptr : JsonPointer) : Value → Except SchemaError Draft202012Id
  | .str s =>
    match parse s with
    | .ok x => .ok x
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "'$id' must be a string")

theorem ofValue_toValue (ptr : JsonPointer) (x : Draft202012Id) :
    Draft202012Id.ofValue ptr x.toValue = .ok x := by
  cases x with
  | mk raw h => simp [toValue, ofValue, parse, h]

end Draft202012Id

/-- Draft 2020-12 plain-name anchor predicate: `^[A-Za-z_][-A-Za-z0-9._]*$`. -/
def isDraft202012AnchorFirst (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

def isDraft202012AnchorRest (c : Char) : Bool :=
  isDraft202012AnchorFirst c || ('0' ≤ c && c ≤ '9') || c == '-' || c == '.'

def isValidDraft202012Anchor (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isDraft202012AnchorFirst c && cs.all isDraft202012AnchorRest

/-- Validated Draft 2020-12 `$anchor` / `$dynamicAnchor` identifier. -/
structure Draft202012Anchor where
  name : String
  valid : isValidDraft202012Anchor name = true := by decide
  deriving DecidableEq

namespace Draft202012Anchor

@[ext] theorem ext {a b : Draft202012Anchor} (h : a.name = b.name) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq Draft202012Anchor := ⟨fun a b => a.name == b.name⟩
instance : LawfulBEq Draft202012Anchor where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.name) (b := b.name) h)
  rfl {a} := beq_self_eq_true a.name
instance : Repr Draft202012Anchor where
  reprPrec x n := Repr.addAppParen ("Draft202012Anchor.mk " ++ reprArg x.name) n
instance : ToString Draft202012Anchor := ⟨fun x => x.name⟩

def parse (s : String) : Except String Draft202012Anchor :=
  if h : isValidDraft202012Anchor s = true then .ok ⟨s, h⟩
  else .error s!"invalid Draft 2020-12 anchor '{s}' (must match ^[A-Za-z_][-A-Za-z0-9._]*$)"

def toValue (x : Draft202012Anchor) : Value := .str x.name

def ofValue (ptr : JsonPointer) : Value → Except SchemaError Draft202012Anchor
  | .str s =>
    match parse s with
    | .ok x => .ok x
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "anchor must be a string")

theorem ofValue_toValue (ptr : JsonPointer) (x : Draft202012Anchor) :
    Draft202012Anchor.ofValue ptr x.toValue = .ok x := by
  cases x with
  | mk name h => simp [toValue, ofValue, parse, h]

end Draft202012Anchor

/-- JSON Schema v1 fragment-free predicate (`^[^#]*$`, used for v1 `$id` and `$schema`). -/
def isValidNoFragment (s : String) : Bool :=
  !(s.toList.any (· == '#'))

/-- Typed JSON Schema v1 `$id` (forbids any `#` character per v1 Core). -/
structure V1Id where
  raw : String
  valid : isValidNoFragment raw = true := by decide
  deriving DecidableEq

namespace V1Id

@[ext] theorem ext {a b : V1Id} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq V1Id := ⟨fun a b => a.raw == b.raw⟩
instance : LawfulBEq V1Id where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.raw) (b := b.raw) h)
  rfl {a} := beq_self_eq_true a.raw
instance : Repr V1Id where
  reprPrec x n := Repr.addAppParen ("V1Id.mk " ++ reprArg x.raw) n
instance : ToString V1Id := ⟨fun x => x.raw⟩
instance : Inhabited V1Id := ⟨⟨"", by simp [isValidNoFragment]⟩⟩

def parse (s : String) : Except String V1Id :=
  if h : isValidNoFragment s = true then .ok ⟨s, h⟩
  else .error s!"v1 '$id' must not contain '#': '{s}'"

def toValue (x : V1Id) : Value := .str x.raw

def ofValue (ptr : JsonPointer) : Value → Except SchemaError V1Id
  | .str s =>
    match parse s with
    | .ok x => .ok x
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "'$id' must be a string")

theorem ofValue_toValue (ptr : JsonPointer) (x : V1Id) :
    V1Id.ofValue ptr x.toValue = .ok x := by
  cases x with
  | mk raw h => simp [toValue, ofValue, parse, h]

end V1Id

/-- Typed JSON Schema v1 `$schema` URI (forbids any `#` character per v1 meta-schema). -/
structure V1SchemaUri where
  raw : String
  valid : isValidNoFragment raw = true := by decide
  deriving DecidableEq

namespace V1SchemaUri

@[ext] theorem ext {a b : V1SchemaUri} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq V1SchemaUri := ⟨fun a b => a.raw == b.raw⟩
instance : LawfulBEq V1SchemaUri where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.raw) (b := b.raw) h)
  rfl {a} := beq_self_eq_true a.raw
instance : Repr V1SchemaUri where
  reprPrec x n := Repr.addAppParen ("V1SchemaUri.mk " ++ reprArg x.raw) n
instance : ToString V1SchemaUri := ⟨fun x => x.raw⟩
instance : Inhabited V1SchemaUri := ⟨⟨"", by simp [isValidNoFragment]⟩⟩

def parse (s : String) : Except String V1SchemaUri :=
  if h : isValidNoFragment s = true then .ok ⟨s, h⟩
  else .error s!"v1 '$schema' must not contain '#': '{s}'"

def toValue (x : V1SchemaUri) : Value := .str x.raw

def ofValue (ptr : JsonPointer) : Value → Except SchemaError V1SchemaUri
  | .str s =>
    match parse s with
    | .ok x => .ok x
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "'$schema' must be a string")

theorem ofValue_toValue (ptr : JsonPointer) (x : V1SchemaUri) :
    V1SchemaUri.ofValue ptr x.toValue = .ok x := by
  cases x with
  | mk raw h => simp [toValue, ofValue, parse, h]

end V1SchemaUri

/-- JSON Schema v1 Unicode XML-Name-style anchor predicates (per v1 meta-schema). -/
def isV1AnchorFirst (c : Char) : Bool :=
  let v := c.val
  c == '_' || ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
  (0x00C0 ≤ v && v ≤ 0x00D6) || (0x00D8 ≤ v && v ≤ 0x00F6) || (0x00F8 ≤ v && v ≤ 0x02FF) ||
  (0x0370 ≤ v && v ≤ 0x037D) || (0x037F ≤ v && v ≤ 0x1FFF) || (0x200C ≤ v && v ≤ 0x200D) ||
  (0x2070 ≤ v && v ≤ 0x218F) || (0x2C00 ≤ v && v ≤ 0x2FEF) || (0x3001 ≤ v && v ≤ 0xD7FF) ||
  (0xF900 ≤ v && v ≤ 0xFDCF) || (0xFDF0 ≤ v && v ≤ 0xFFFD) || (0x10000 ≤ v && v ≤ 0xEFFFF)

def isV1AnchorRest (c : Char) : Bool :=
  let v := c.val
  isV1AnchorFirst c || c == '-' || c == '.' || ('0' ≤ c && c ≤ '9') ||
  v == 0x00B7 || (0x0300 ≤ v && v ≤ 0x036F) || (0x203F ≤ v && v ≤ 0x2040)

def isValidV1Anchor (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isV1AnchorFirst c && cs.all isV1AnchorRest

/-- Validated JSON Schema v1 `$anchor` / `$dynamicAnchor` identifier. -/
structure V1Anchor where
  name : String
  valid : isValidV1Anchor name = true := by decide
  deriving DecidableEq

namespace V1Anchor

@[ext] theorem ext {a b : V1Anchor} (h : a.name = b.name) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : BEq V1Anchor := ⟨fun a b => a.name == b.name⟩
instance : LawfulBEq V1Anchor where
  eq_of_beq {a b} h := ext (eq_of_beq (a := a.name) (b := b.name) h)
  rfl {a} := beq_self_eq_true a.name
instance : Repr V1Anchor where
  reprPrec x n := Repr.addAppParen ("V1Anchor.mk " ++ reprArg x.name) n
instance : ToString V1Anchor := ⟨fun x => x.name⟩

def parse (s : String) : Except String V1Anchor :=
  if h : isValidV1Anchor s = true then .ok ⟨s, h⟩
  else .error s!"invalid v1 anchor '{s}'"

def toValue (x : V1Anchor) : Value := .str x.name

def ofValue (ptr : JsonPointer) : Value → Except SchemaError V1Anchor
  | .str s =>
    match parse s with
    | .ok x => .ok x
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "anchor must be a string")

theorem ofValue_toValue (ptr : JsonPointer) (x : V1Anchor) :
    V1Anchor.ofValue ptr x.toValue = .ok x := by
  cases x with
  | mk name h => simp [toValue, ofValue, parse, h]

end V1Anchor

/--
Typed JSON Schema v1 `$dynamicRef`: either a plain anchor name (`"meta"`, per v1 metaschema)
or a fragment anchor (`"#items"`, per v1 test suite). Unlike Draft 2020-12, arbitrary URI
bases and JSON Pointers are unrepresentable in v1 `$dynamicRef`!
-/
inductive V1DynamicRef where
  | anchor (a : V1Anchor)
  | fragmentAnchor (a : V1Anchor)
  deriving DecidableEq

namespace V1DynamicRef

instance : BEq V1DynamicRef where
  beq
    | .anchor a, .anchor b => a == b
    | .fragmentAnchor a, .fragmentAnchor b => a == b
    | _, _ => false

instance : LawfulBEq V1DynamicRef where
  eq_of_beq {a b} h := by
    cases a with
    | anchor x =>
      cases b with
      | anchor y => exact congrArg V1DynamicRef.anchor (eq_of_beq (a := x) (b := y) h)
      | fragmentAnchor _ => cases h
    | fragmentAnchor x =>
      cases b with
      | anchor _ => cases h
      | fragmentAnchor y => exact congrArg V1DynamicRef.fragmentAnchor (eq_of_beq (a := x) (b := y) h)
  rfl {a} := by
    cases a with
    | anchor x => exact beq_self_eq_true x
    | fragmentAnchor x => exact beq_self_eq_true x

instance : Repr V1DynamicRef where
  reprPrec d n :=
    match d with
    | .anchor a => Repr.addAppParen ("V1DynamicRef.anchor " ++ reprArg a) n
    | .fragmentAnchor a => Repr.addAppParen ("V1DynamicRef.fragmentAnchor " ++ reprArg a) n

def toString : V1DynamicRef → String
  | .anchor a => a.name
  | .fragmentAnchor a => "#" ++ a.name

instance : ToString V1DynamicRef := ⟨toString⟩

def anchorName : V1DynamicRef → V1Anchor
  | .anchor a => a
  | .fragmentAnchor a => a

def toValue (d : V1DynamicRef) : Value := .str d.toString

def parse (s : String) : Except String V1DynamicRef :=
  match s.toList with
  | '#' :: rest =>
    let name := String.ofList rest
    if h : isValidV1Anchor name = true then .ok (.fragmentAnchor ⟨name, h⟩)
    else .error s!"invalid v1 '$dynamicRef' anchor '{name}'"
  | _ =>
    if h : isValidV1Anchor s = true then .ok (.anchor ⟨s, h⟩)
    else .error s!"invalid v1 '$dynamicRef' '{s}'"

def ofValue (ptr : JsonPointer) : Value → Except SchemaError V1DynamicRef
  | .str s =>
    match parse s with
    | .ok d => .ok d
    | .error e => .error (SchemaError.atPtr ptr e)
  | _ => .error (SchemaError.atPtr ptr "'$dynamicRef' must be a string")

private theorem v1Anchor_ne_hash_cons (a : V1Anchor) :
    ∀ rest, a.name.toList ≠ '#' :: rest := by
  intro rest heq
  have hv := a.valid
  unfold isValidV1Anchor at hv
  rw [heq] at hv
  simp [isV1AnchorFirst] at hv

theorem parse_toString (d : V1DynamicRef) :
    V1DynamicRef.parse d.toString = .ok d := by
  cases d with
  | anchor a =>
    unfold toString parse
    cases hl : a.name.toList with
    | nil =>
      have hv := a.valid
      unfold isValidV1Anchor at hv
      rw [hl] at hv
      cases hv
    | cons c cs =>
      cases hc : c == '#' with
      | true =>
        have hch : c = '#' := eq_of_beq hc
        subst hch
        exact absurd hl (v1Anchor_ne_hash_cons a cs)
      | false =>
        have hne : c ≠ '#' := fun h => by subst h; simp at hc
        split
        · rename_i rest heq
          injection heq with hc'
          exact absurd hc' hne
        · simp [a.valid]
  | fragmentAnchor a =>
    unfold toString parse
    have hto : ("#" ++ a.name).toList = '#' :: a.name.toList := by
      rw [String.toList_append]
      rfl
    rw [hto]
    simp only [String.ofList_toList, a.valid, ↓reduceDIte]

theorem ofValue_toValue (ptr : JsonPointer) (d : V1DynamicRef) :
    V1DynamicRef.ofValue ptr d.toValue = .ok d := by
  simp [ofValue, toValue, parse_toString]

end V1DynamicRef

/-! ### 9. Disjoint Unknown / Extension Keywords (`UnknownFields`) -/

/--
Extension / unknown JSON Schema keywords preserved for Core §7.7 annotation collection,
carrying a proof that every key is disjoint from `known` (guaranteeing lossless serialization
round-trips).
-/
structure UnknownFields (known : List String) where
  entries : List (String × Value) := []
  disjoint : entries.all (fun p => !known.contains p.1) = true := by decide

namespace UnknownFields

def empty {known : List String} : UnknownFields known := ⟨[], rfl⟩

instance {known : List String} : Inhabited (UnknownFields known) := ⟨empty⟩

instance {known : List String} : Repr (UnknownFields known) where
  reprPrec u n := Repr.addAppParen ("UnknownFields.mk " ++ reprArg u.entries) n

instance {known : List String} : BEq (UnknownFields known) :=
  ⟨fun a b => a.entries.length == b.entries.length &&
    (a.entries.zip b.entries).all fun ((k1, v1), (k2, v2)) => k1 == k2 && v1.eqvB v2⟩

@[ext] theorem ext {known : List String} {a b : UnknownFields known}
    (h : a.entries = b.entries) : a = b := by
  cases a; cases b; cases h; rfl

/-- Filter raw object fields into `UnknownFields known`, automatically proving disjointness. -/
def filterFrom (known : List String) (fs : List (String × Value)) : UnknownFields known :=
  ⟨fs.filter (fun p => !known.contains p.1), by
    induction fs with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filter_cons]
      cases hc : !known.contains p.1 with
      | true => simp only [↓reduceIte, List.all_cons, hc, ih, Bool.and_self]
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih⟩

/-- Filtering a list of known-key pairs appended with `u.entries` recovers `u` identically! -/
theorem filterFrom_append_known {known : List String}
    (knownPairs : List (String × Value))
    (hk : knownPairs.all (fun p => known.contains p.1) = true)
    (u : UnknownFields known) :
    filterFrom known (knownPairs ++ u.entries) = u := by
  apply ext
  simp only [filterFrom]
  have hleft : knownPairs.filter (fun p => !known.contains p.1) = [] := by
    induction knownPairs with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      simp only [List.filter_cons, hk.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih hk.2
  have hright : u.entries.filter (fun p => !known.contains p.1) = u.entries := by
    have haux : ∀ (es : List (String × Value)), es.all (fun p => !known.contains p.1) = true →
        es.filter (fun p => !known.contains p.1) = es := by
      intro es hd
      induction es with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hd
        simp only [List.filter_cons, hd.1, ↓reduceIte]
        rw [ih hd.2]
    exact haux u.entries u.disjoint
  rw [List.filter_append, hleft, List.nil_append, hright]

theorem mem_ne_of_contains {known : List String} (u : UnknownFields known)
    {k : String} (hk : known.contains k = true) :
    ∀ p ∈ u.entries, p.1 ≠ k := by
  intro p hp heq
  have hd := List.all_eq_true.mp u.disjoint p hp
  rw [heq, hk] at hd
  cases hd

theorem lookupField_entries_none {known : List String} (u : UnknownFields known)
    {k : String} (hk : known.contains k = true) :
    Value.lookupField u.entries k = none := by
  have hne := mem_ne_of_contains u hk
  have haux : ∀ (es : List (String × Value)), (∀ p ∈ es, p.1 ≠ k) → Value.lookupField es k = none := by
    intro es h
    induction es with
    | nil => rfl
    | cons p rest ih =>
      simp only [Value.lookupField]
      have hp : p.1 ≠ k := h p List.mem_cons_self
      have hbeq : (p.1 == k) = false := beq_false_of_ne hp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  exact haux u.entries hne

end UnknownFields

/-! ### 10. Generic Field Serialization & Round-Trip Combinators -/

/-- Emit a single optional JSON object field `(k, v)` when `some v`, or `[]` when `none`. -/
def optField (k : String) : Option Value → List (String × Value)
  | none => []
  | some v => [(k, v)]

theorem lookupField_append_of_ne {xs ys : List (String × Value)} {k : String}
    (hne : ∀ p ∈ xs, p.1 ≠ k) :
    Value.lookupField (xs ++ ys) k = Value.lookupField ys k := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, Value.lookupField]
    have hp : (p.1 == k) = false := beq_false_of_ne (hne p List.mem_cons_self)
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact ih fun q hq => hne q (List.mem_cons_of_mem _ hq)

theorem lookupField_optField_ne {k k' : String} (hne : k ≠ k') (ov : Option Value)
    (ys : List (String × Value)) :
    Value.lookupField (optField k ov ++ ys) k' = Value.lookupField ys k' := by
  cases ov with
  | none => rfl
  | some v =>
    simp only [optField, List.singleton_append, Value.lookupField, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte]

theorem lookupField_optField_same {k : String} (ov : Option Value) {ys : List (String × Value)}
    (hnone : Value.lookupField ys k = none) :
    Value.lookupField (optField k ov ++ ys) k = ov := by
  cases ov with
  | none => exact hnone
  | some v =>
    simp only [optField, List.singleton_append, Value.lookupField, beq_self_eq_true, ↓reduceIte]

theorem optField_all_known {known : List String} {k : String} (hk : known.contains k = true)
    (ov : Option Value) :
    (optField k ov).all (fun p => known.contains p.1) = true := by
  cases ov with
  | none => rfl
  | some v => simp only [optField, List.all_cons, List.all_nil, hk, Bool.and_self]

/-- Strictly parse an optional field `k` from object fields `fs` via `f`. -/
def parseOptField {α : Type} (fs : List (String × Value)) (ptr : JsonPointer) (k : String)
    (f : JsonPointer → Value → Except SchemaError α) : Except SchemaError (Option α) :=
  match Value.lookupField fs k with
  | none => .ok none
  | some v => (f (ptr.push k) v).map some

theorem parseOptField_eq_ok {α : Type} {fs : List (String × Value)} {ptr : JsonPointer} {k : String}
    {f : JsonPointer → Value → Except SchemaError α} {g : α → Value} {oa : Option α}
    (hlk : Value.lookupField fs k = oa.map g)
    (hinv : ∀ a, f (ptr.push k) (g a) = .ok a) :
    parseOptField fs ptr k f = .ok oa := by
  unfold parseOptField
  rw [hlk]
  cases oa with
  | none => rfl
  | some a => simp [Option.map, hinv a, Except.map]

/-- Strictly parse a JSON string field. -/
def parseStrValue (ptr : JsonPointer) : Value → Except SchemaError String
  | .str s => .ok s
  | _ => .error (SchemaError.atPtr ptr "expected string")

theorem parseStrValue_str (ptr : JsonPointer) (s : String) :
    parseStrValue ptr (.str s) = .ok s := rfl

/-- Strictly parse a JSON boolean field. -/
def parseBoolValue (ptr : JsonPointer) : Value → Except SchemaError Bool
  | .bool b => .ok b
  | _ => .error (SchemaError.atPtr ptr "expected boolean")

theorem parseBoolValue_bool (ptr : JsonPointer) (b : Bool) :
    parseBoolValue ptr (.bool b) = .ok b := rfl

/-- Strictly parse a JSON number field into `Decimal`. -/
def parseDecValue (ptr : JsonPointer) : Value → Except SchemaError Decimal
  | .num d => .ok d
  | _ => .error (SchemaError.atPtr ptr "expected number")

theorem parseDecValue_num (ptr : JsonPointer) (d : Decimal) :
    parseDecValue ptr (.num d) = .ok d := rfl

/-- Strictly parse a JSON non-negative integer field into `Nat`. -/
def parseNatValue (ptr : JsonPointer) : Value → Except SchemaError Nat
  | v =>
    match Schema.parseNonNegNat? v with
    | some n => .ok n
    | none => .error (SchemaError.atPtr ptr "expected non-negative integer")

theorem parseNatValue_ofNat (ptr : JsonPointer) (n : Nat) :
    parseNatValue ptr (.num (Decimal.ofInt (Int.ofNat n))) = .ok n := by
  have h : ¬((n : Int) < 0) := by omega
  simp [parseNatValue, Schema.parseNonNegNat?, Decimal.ofInt, h]

/-- Strictly parse a JSON array field into `List Value`. -/
def parseArrValue (ptr : JsonPointer) : Value → Except SchemaError (List Value)
  | .arr xs => .ok xs
  | _ => .error (SchemaError.atPtr ptr "expected array")

theorem parseArrValue_arr (ptr : JsonPointer) (xs : List Value) :
    parseArrValue ptr (.arr xs) = .ok xs := rfl

/-- Strictly parse a Draft 2020-12 `$vocabulary` object (`{ uri: bool, ... }`). -/
def parseVocabEntries (ptr : JsonPointer) : List (String × Value) → Except SchemaError (List (UriRef × Bool))
  | [] => .ok []
  | (k, .bool b) :: rest => (parseVocabEntries ptr rest).map ((⟨k⟩, b) :: ·)
  | (k, _) :: _ => .error (SchemaError.atPtr (ptr.push k) "'$vocabulary' values must be booleans")

def parseVocabValue (ptr : JsonPointer) : Value → Except SchemaError (List (UriRef × Bool))
  | .obj fs => parseVocabEntries ptr fs
  | _ => .error (SchemaError.atPtr ptr "'$vocabulary' must be an object mapping URIs to booleans")

theorem parseVocabValue_toValue (ptr : JsonPointer) (vs : List (UriRef × Bool)) :
    parseVocabValue ptr (.obj (vs.map fun (u, b) => (u.raw, .bool b))) = .ok vs := by
  simp only [parseVocabValue]
  induction vs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨⟨u⟩, b⟩
    simp only [List.map_cons, parseVocabEntries, ih, Except.map]

/-- Strictly parse a `dependentRequired` object (`{ key: UniqueStrings, ... }`). -/
def parseDepReqEntries (ptr : JsonPointer) :
    List (String × Value) → Except SchemaError (List (String × UniqueStrings))
  | [] => .ok []
  | (k, v) :: rest => do
    let ss ← UniqueStrings.ofValue (ptr.push k) v
    let tail ← parseDepReqEntries ptr rest
    return (k, ss) :: tail

def parseDepReqValue (ptr : JsonPointer) : Value → Except SchemaError (List (String × UniqueStrings))
  | .obj fs => parseDepReqEntries ptr fs
  | _ => .error (SchemaError.atPtr ptr "'dependentRequired' must be an object")

theorem parseDepReqValue_toValue (ptr : JsonPointer) (ds : List (String × UniqueStrings)) :
    parseDepReqValue ptr (.obj (ds.map fun (k, u) => (k, u.toValue))) = .ok ds := by
  simp only [parseDepReqValue]
  induction ds with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    simp only [List.map_cons, parseDepReqEntries, UniqueStrings.ofValue_toValue, ih]
    rfl

/-- Emit present optional fields in order from a `(key, Option Value)` table. -/
def emitOptFields : List (String × Option Value) → List (String × Value)
  | [] => []
  | (_, none) :: rest => emitOptFields rest
  | (k, some v) :: rest => (k, v) :: emitOptFields rest

theorem emitOptFields_all_known {known : List String}
    (fields : List (String × Option Value))
    (hk : fields.all (fun p => known.contains p.1) = true) :
    (emitOptFields fields).all (fun p => known.contains p.1) = true := by
  induction fields with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, ov⟩
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases ov with
    | none => exact ih hk.2
    | some v =>
      simp only [emitOptFields, List.all_cons, hk.1, ih hk.2, Bool.and_self]

theorem lookupField_emitOptFields_none {k : String}
    (fields : List (String × Option Value))
    (hnot : (fields.map Prod.fst).any (· == k) = false)
    {tail : List (String × Value)} (htail : Value.lookupField tail k = none) :
    Value.lookupField (emitOptFields fields ++ tail) k = none := by
  induction fields with
  | nil => exact htail
  | cons p rest ih =>
    rcases p with ⟨k', ov⟩
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff] at hnot
    cases ov with
    | none => exact ih hnot.2
    | some v =>
      simp only [emitOptFields, List.cons_append, Value.lookupField, hnot.1,
        Bool.false_eq_true, ↓reduceIte]
      exact ih hnot.2

theorem lookupField_emitOptFields_mem {k : String} {ov : Option Value}
    (fields : List (String × Option Value))
    (hdist : allDistinct (fields.map Prod.fst) = true)
    (hmem : (k, ov) ∈ fields)
    {tail : List (String × Value)} (htail : Value.lookupField tail k = none) :
    Value.lookupField (emitOptFields fields ++ tail) k = ov := by
  induction fields with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', ov'⟩
    simp only [List.map_cons, allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    cases hmem with
    | head =>
      cases ov with
      | none => exact lookupField_emitOptFields_none rest hdist.1 htail
      | some v =>
        simp only [emitOptFields, List.cons_append, Value.lookupField, beq_self_eq_true, ↓reduceIte]
    | tail _ hrest =>
      have hne : (k' == k) = false := by
        cases hc : k' == k with
        | false => rfl
        | true =>
          have hkeq : k' = k := eq_of_beq hc
          subst hkeq
          have hmemk : k' ∈ rest.map Prod.fst :=
            List.mem_map.mpr ⟨(k', ov), hrest, rfl⟩
          have hany : (rest.map Prod.fst).any (· == k') = true :=
            List.any_eq_true.mpr ⟨k', hmemk, beq_self_eq_true k'⟩
          rw [hdist.1] at hany
          cases hany
      cases ov' with
      | none => exact ih hdist.2 hrest
      | some v' =>
        simp only [emitOptFields, List.cons_append, Value.lookupField, hne,
          Bool.false_eq_true, ↓reduceIte]
        exact ih hdist.2 hrest

/-- Proof-carrying parser for a list of subvalues (e.g. `allOf`, `anyOf`, `oneOf`, `prefixItems`). -/
def parseListH {α : Type} (ptr : JsonPointer) (idx : Nat) :
    (xs : List Value) → (∀ x ∈ xs, JsonPointer → Except SchemaError α) →
    Except SchemaError (List α)
  | [], _ => .ok []
  | x :: rest, f =>
    match f x List.mem_cons_self (ptr.pushIndex idx) with
    | .error e => .error e
    | .ok a =>
      match parseListH ptr (idx + 1) rest (fun y hy => f y (List.mem_cons_of_mem _ hy)) with
      | .error e => .error e
      | .ok as => .ok (a :: as)

theorem parseListH_map {α : Type} (ptr : JsonPointer) (idx : Nat)
    (xs : List α) (g : α → Value)
    (f : ∀ x ∈ xs.map g, JsonPointer → Except SchemaError α)
    (hinv : ∀ a (ha : a ∈ xs) p, f (g a) (List.mem_map_of_mem ha) p = .ok a) :
    parseListH ptr idx (xs.map g) f = .ok xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a rest ih =>
    have hstep : parseListH ptr idx ((a :: rest).map g) f =
        match f (g a) List.mem_cons_self (ptr.pushIndex idx) with
        | Except.error e => Except.error e
        | Except.ok b =>
          match parseListH ptr (idx + 1) (rest.map g) (fun y hy => f y (List.mem_cons_of_mem _ hy)) with
          | Except.error e => Except.error e
          | Except.ok bs => Except.ok (b :: bs) := rfl
    rw [hstep, hinv a List.mem_cons_self]
    rw [ih (idx + 1) (fun y hy => f y (List.mem_cons_of_mem _ hy))
          (fun b hb p => hinv b (List.mem_cons_of_mem _ hb) p)]

/-- Proof-carrying parser for a string-keyed subvalue map (`$defs`, `properties`, `dependentSchemas`). -/
def parseMapH {α : Type} (ptr : JsonPointer) :
    (fs : List (String × Value)) → (∀ p ∈ fs, JsonPointer → Except SchemaError α) →
    Except SchemaError (List (String × α))
  | [], _ => .ok []
  | p :: rest, f =>
    match f p List.mem_cons_self (ptr.push p.1) with
    | .error e => .error e
    | .ok a =>
      match parseMapH ptr rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
      | .error e => .error e
      | .ok as => .ok ((p.1, a) :: as)

theorem parseMapH_map {α : Type} (ptr : JsonPointer)
    (xs : List (String × α)) (g : α → Value)
    (f : ∀ q ∈ xs.map (fun p => (p.1, g p.2)), JsonPointer → Except SchemaError α)
    (hinv : ∀ p (hp : p ∈ xs) ptr', f (p.1, g p.2) (List.mem_map_of_mem hp) ptr' = .ok p.2) :
    parseMapH ptr (xs.map fun p => (p.1, g p.2)) f = .ok xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    have hstep : parseMapH ptr (((k, a) :: rest).map fun q => (q.1, g q.2)) f =
        match f (k, g a) List.mem_cons_self (ptr.push k) with
        | Except.error e => Except.error e
        | Except.ok b =>
          match parseMapH ptr (rest.map fun q => (q.1, g q.2)) (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
          | Except.error e => Except.error e
          | Except.ok bs => Except.ok ((k, b) :: bs) := rfl
    rw [hstep, hinv (k, a) List.mem_cons_self]
    rw [ih (fun q hq => f q (List.mem_cons_of_mem _ hq))
          (fun q hq ptr' => hinv q (List.mem_cons_of_mem _ hq) ptr')]

/-- Proof-carrying parser for a regex-keyed subvalue map (`patternProperties`). -/
def parsePatMapH {α : Type} (ptr : JsonPointer) :
    (fs : List (String × Value)) → (∀ p ∈ fs, JsonPointer → Except SchemaError α) →
    Except SchemaError (List (RegexPattern × α))
  | [], _ => .ok []
  | p :: rest, f =>
    match RegexPattern.parse p.1 with
    | .error e => .error (SchemaError.atPtr (ptr.push p.1) s!"invalid patternProperties regex '{p.1}': {e}")
    | .ok rp =>
      match f p List.mem_cons_self (ptr.push p.1) with
      | .error e => .error e
      | .ok a =>
        match parsePatMapH ptr rest (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
        | .error e => .error e
        | .ok as => .ok ((rp, a) :: as)

theorem parsePatMapH_map {α : Type} (ptr : JsonPointer)
    (xs : List (RegexPattern × α)) (g : α → Value)
    (f : ∀ q ∈ xs.map (fun p => (p.1.source, g p.2)), JsonPointer → Except SchemaError α)
    (hinv : ∀ p (hp : p ∈ xs) ptr', f (p.1.source, g p.2) (List.mem_map_of_mem hp) ptr' = .ok p.2) :
    parsePatMapH ptr (xs.map fun p => (p.1.source, g p.2)) f = .ok xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨rp, a⟩
    have hstep : parsePatMapH ptr (((rp, a) :: rest).map fun q => (q.1.source, g q.2)) f =
        match RegexPattern.parse rp.source with
        | Except.error e => Except.error (SchemaError.atPtr (ptr.push rp.source) s!"invalid patternProperties regex '{rp.source}': {e}")
        | Except.ok rp' =>
          match f (rp.source, g a) List.mem_cons_self (ptr.push rp.source) with
          | Except.error e => Except.error e
          | Except.ok b =>
            match parsePatMapH ptr (rest.map fun q => (q.1.source, g q.2)) (fun q hq => f q (List.mem_cons_of_mem _ hq)) with
            | Except.error e => Except.error e
            | Except.ok bs => Except.ok ((rp', b) :: bs) := rfl
    rw [hstep, RegexPattern.parse_source, hinv (rp, a) List.mem_cons_self]
    rw [ih (fun q hq => f q (List.mem_cons_of_mem _ hq))
          (fun q hq ptr' => hinv q (List.mem_cons_of_mem _ hq) ptr')]

/-! ### 11. Proof-Carrying Optional Subschema Field Combinators -/

/-- Parse an optional single-subschema field `k` carrying `lookupField fs k = some v` for termination. -/
def parseSubFieldH {α : Type} (fs : List (String × Value)) (ptr : JsonPointer) (k : String)
    (f : ∀ v, Value.lookupField fs k = some v → JsonPointer → Except SchemaError α) :
    Except SchemaError (Option α) :=
  match h : Value.lookupField fs k with
  | none => .ok none
  | some v =>
    match f v h (ptr.push k) with
    | .ok a => .ok (some a)
    | .error e => .error e

theorem parseSubFieldH_eq_ok {α : Type} {fs : List (String × Value)} {ptr : JsonPointer} {k : String}
    {g : α → Value} {oa : Option α}
    (hlk : Value.lookupField fs k = oa.map g)
    (f : ∀ v, Value.lookupField fs k = some v → JsonPointer → Except SchemaError α)
    (hinv : ∀ a, oa = some a → ∀ (hv : Value.lookupField fs k = some (g a)), f (g a) hv (ptr.push k) = .ok a) :
    parseSubFieldH fs ptr k f = .ok oa := by
  unfold parseSubFieldH
  cases oa with
  | none =>
    split
    · rfl
    · rename_i v hv; rw [hlk] at hv; cases hv
  | some a =>
    split
    · rename_i hv; rw [hlk] at hv; cases hv
    · rename_i v hv
      have hveq : v = g a := by rw [hlk] at hv; exact (Option.some.inj hv).symm
      subst hveq
      rw [hinv a rfl hv]

/-- Parse an optional non-empty subschema array field `k` (`allOf`, `anyOf`, `oneOf`, `prefixItems`). -/
def parseNelFieldH {α : Type} (fs : List (String × Value)) (ptr : JsonPointer) (k : String)
    (f : ∀ xs, Value.lookupField fs k = some (.arr xs) → ∀ x ∈ xs, JsonPointer → Except SchemaError α) :
    Except SchemaError (Option (NonEmptyList α)) :=
  match h : Value.lookupField fs k with
  | none => .ok none
  | some (.arr xs) =>
    match parseListH (ptr.push k) 0 xs (f xs h) with
    | .error e => .error e
    | .ok ys =>
      match NonEmptyList.fromList? ys with
      | some nel => .ok (some nel)
      | none => .error (SchemaError.atPtr (ptr.push k) s!"'{k}' must be a non-empty array of schemas")
  | some _ => .error (SchemaError.atPtr (ptr.push k) s!"'{k}' must be a non-empty array of schemas")

theorem parseNelFieldH_eq_ok {α : Type} {fs : List (String × Value)} {ptr : JsonPointer} {k : String}
    {g : α → Value} {oa : Option (NonEmptyList α)}
    (hlk : Value.lookupField fs k = oa.map fun nel => .arr (nel.toList.map g))
    (f : ∀ xs, Value.lookupField fs k = some (.arr xs) → ∀ x ∈ xs, JsonPointer → Except SchemaError α)
    (hinv : ∀ nel, oa = some nel → ∀ (hv : Value.lookupField fs k = some (.arr (nel.toList.map g))),
      ∀ a (ha : a ∈ nel.toList) p, f (nel.toList.map g) hv (g a) (List.mem_map_of_mem ha) p = .ok a) :
    parseNelFieldH fs ptr k f = .ok oa := by
  unfold parseNelFieldH
  cases oa with
  | none =>
    split
    · rfl
    · rename_i xs hv; rw [hlk] at hv; cases hv
    · rename_i v hv; rw [hlk] at hv; cases hv
  | some nel =>
    split
    · rename_i hv; rw [hlk] at hv; cases hv
    · rename_i xs hv
      have hxeq : xs = nel.toList.map g := by
        rw [hlk] at hv
        have h1 := Option.some.inj hv
        injection h1 with h2
        exact h2.symm
      subst hxeq
      rw [parseListH_map (ptr.push k) 0 nel.toList g (f _ hv) (hinv nel rfl hv)]
      simp [NonEmptyList.fromList?_toList]
    · rename_i v hnot hv; rw [hlk] at hv; exact absurd (Option.some.inj hv).symm (hnot (nel.toList.map g))

/-- Parse an optional string-keyed subschema object field `k` (`$defs`, `properties`, `dependentSchemas`). -/
def parseMapFieldH {α : Type} (fs : List (String × Value)) (ptr : JsonPointer) (k : String)
    (f : ∀ mfs, Value.lookupField fs k = some (.obj mfs) → ∀ p ∈ mfs, JsonPointer → Except SchemaError α) :
    Except SchemaError (Option (List (String × α))) :=
  match h : Value.lookupField fs k with
  | none => .ok none
  | some (.obj mfs) =>
    match parseMapH (ptr.push k) mfs (f mfs h) with
    | .error e => .error e
    | .ok ps => .ok (some ps)
  | some _ => .error (SchemaError.atPtr (ptr.push k) s!"'{k}' must be an object mapping strings to schemas")

theorem parseMapFieldH_eq_ok {α : Type} {fs : List (String × Value)} {ptr : JsonPointer} {k : String}
    {g : α → Value} {oa : Option (List (String × α))}
    (hlk : Value.lookupField fs k = oa.map fun ps => .obj (ps.map fun p => (p.1, g p.2)))
    (f : ∀ mfs, Value.lookupField fs k = some (.obj mfs) → ∀ p ∈ mfs, JsonPointer → Except SchemaError α)
    (hinv : ∀ ps, oa = some ps →
      ∀ (hv : Value.lookupField fs k = some (.obj (ps.map fun p => (p.1, g p.2)))),
      ∀ p (hp : p ∈ ps) ptr', f _ hv (p.1, g p.2) (List.mem_map_of_mem hp) ptr' = .ok p.2) :
    parseMapFieldH fs ptr k f = .ok oa := by
  unfold parseMapFieldH
  cases oa with
  | none =>
    split
    · rfl
    · rename_i mfs hv; rw [hlk] at hv; cases hv
    · rename_i v hv; rw [hlk] at hv; cases hv
  | some ps =>
    split
    · rename_i hv; rw [hlk] at hv; cases hv
    · rename_i mfs hv
      have hmeq : mfs = ps.map fun p => (p.1, g p.2) := by
        rw [hlk] at hv
        have h1 := Option.some.inj hv
        injection h1 with h2
        exact h2.symm
      subst hmeq
      rw [parseMapH_map (ptr.push k) ps g (f _ hv) (hinv ps rfl hv)]
    · rename_i v hnot hv; rw [hlk] at hv; exact absurd (Option.some.inj hv).symm (hnot (ps.map fun p => (p.1, g p.2)))

/-- Parse an optional regex-keyed subschema object field `k` (`patternProperties`). -/
def parsePatMapFieldH {α : Type} (fs : List (String × Value)) (ptr : JsonPointer) (k : String)
    (f : ∀ mfs, Value.lookupField fs k = some (.obj mfs) → ∀ p ∈ mfs, JsonPointer → Except SchemaError α) :
    Except SchemaError (Option (List (RegexPattern × α))) :=
  match h : Value.lookupField fs k with
  | none => .ok none
  | some (.obj mfs) =>
    match parsePatMapH (ptr.push k) mfs (f mfs h) with
    | .error e => .error e
    | .ok ps => .ok (some ps)
  | some _ => .error (SchemaError.atPtr (ptr.push k) s!"'{k}' must be an object mapping regexes to schemas")

theorem parsePatMapFieldH_eq_ok {α : Type} {fs : List (String × Value)} {ptr : JsonPointer} {k : String}
    {g : α → Value} {oa : Option (List (RegexPattern × α))}
    (hlk : Value.lookupField fs k = oa.map fun ps => .obj (ps.map fun p => (p.1.source, g p.2)))
    (f : ∀ mfs, Value.lookupField fs k = some (.obj mfs) → ∀ p ∈ mfs, JsonPointer → Except SchemaError α)
    (hinv : ∀ ps, oa = some ps →
      ∀ (hv : Value.lookupField fs k = some (.obj (ps.map fun p => (p.1.source, g p.2)))),
      ∀ p (hp : p ∈ ps) ptr', f _ hv (p.1.source, g p.2) (List.mem_map_of_mem hp) ptr' = .ok p.2) :
    parsePatMapFieldH fs ptr k f = .ok oa := by
  unfold parsePatMapFieldH
  cases oa with
  | none =>
    split
    · rfl
    · rename_i mfs hv; rw [hlk] at hv; cases hv
    · rename_i v hv; rw [hlk] at hv; cases hv
  | some ps =>
    split
    · rename_i hv; rw [hlk] at hv; cases hv
    · rename_i mfs hv
      have hmeq : mfs = ps.map fun p => (p.1.source, g p.2) := by
        rw [hlk] at hv
        have h1 := Option.some.inj hv
        injection h1 with h2
        exact h2.symm
      subst hmeq
      rw [parsePatMapH_map (ptr.push k) ps g (f _ hv) (hinv ps rfl hv)]
    · rename_i v hnot hv; rw [hlk] at hv; exact absurd (Option.some.inj hv).symm (hnot (ps.map fun p => (p.1.source, g p.2)))

/-! ### Generic `sizeOf` Helpers for Polymorphic Schema ASTs -/

theorem opt_some_sizeOf_lt {α : Type} [SizeOf α] {a : α} :
    sizeOf a < sizeOf (some a) := by
  simp [Option.some.sizeOf_spec]

theorem list_mem_sizeOf_lt {α : Type} [SizeOf α] {a : α} {xs : List α} (h : a ∈ xs) :
    sizeOf a < sizeOf xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.cons.sizeOf_spec]
    cases h with
    | head => omega
    | tail _ hm => have := ih hm; omega

theorem nel_mem_sizeOf_lt {α : Type} [SizeOf α] {a : α} {nel : NonEmptyList α}
    (h : a ∈ nel.toList) : sizeOf a < sizeOf nel := by
  cases nel with
  | mk hd tl =>
    simp only [NonEmptyList.mk.sizeOf_spec]
    simp only [NonEmptyList.toList, List.mem_cons] at h
    rcases h with rfl | htl
    · omega
    · have := list_mem_sizeOf_lt htl; omega

theorem assoc_snd_sizeOf_lt {κ α : Type} [SizeOf κ] [SizeOf α]
    {p : κ × α} {ps : List (κ × α)} (h : p ∈ ps) :
    sizeOf p.2 < sizeOf ps := by
  have h1 := list_mem_sizeOf_lt h
  cases p
  simp only [Prod.mk.sizeOf_spec] at h1
  dsimp only
  omega

/-- Proof-carrying `Option.map` for well-founded recursion on `sizeOf`. -/
def optMapSize {α β : Type} : (x : Option α) → (∀ a, x = some a → β) → Option β
  | none, _ => none
  | some a, f => some (f a rfl)

theorem optMapSize_eq {α β : Type} (x : Option α) (f : α → β) :
    optMapSize x (fun a _ => f a) = x.map f := by
  cases x <;> rfl

/-- Proof-carrying `List.map` for well-founded recursion on `sizeOf`. -/
def listMapSize {α β : Type} : (xs : List α) → (∀ x ∈ xs, β) → List β
  | [], _ => []
  | x :: rest, f => f x List.mem_cons_self :: listMapSize rest (fun y hy => f y (List.mem_cons_of_mem _ hy))

theorem listMapSize_eq {α β : Type} (xs : List α) (f : α → β) :
    listMapSize xs (fun x _ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listMapSize, ih]

/-- Proof-carrying `NonEmptyList.map` for well-founded recursion on `sizeOf`. -/
def nelMapSize {α β : Type} (nel : NonEmptyList α) (f : ∀ x ∈ nel.toList, β) : NonEmptyList β :=
  ⟨f nel.head List.mem_cons_self,
   listMapSize nel.tail (fun y hy => f y (List.mem_cons_of_mem _ hy))⟩

theorem nelMapSize_eq {α β : Type} (nel : NonEmptyList α) (f : α → β) :
    nelMapSize nel (fun x _ => f x) = nel.map f := by
  cases nel; simp [nelMapSize, NonEmptyList.map, listMapSize_eq]

end Jsonschema
