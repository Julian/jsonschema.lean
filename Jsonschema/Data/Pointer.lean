module

public import Jsonschema.Data.Value
public import Jsonschema.Data.Uri

@[expose] public section

namespace Jsonschema

/-!
# RFC 6901 JSON Pointer

Representation, RFC 6901 escaping/parsing, URI fragment conversion, and resolution over `Value`
(with `LawfulBEq`, `Lean.ToJson`/`Lean.FromJson`, and congruence under `Value.eqv`).
-/

/--
RFC 6901 JSON Pointer represented as a list of unescaped reference tokens.
-/
@[ext] structure JsonPointer where
  tokens : List String := []
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace JsonPointer

/-- Empty JSON Pointer pointing to the root document (`""`). -/
def empty : JsonPointer := ⟨[]⟩

/-- Append a single unescaped reference token. -/
def push (p : JsonPointer) (tok : String) : JsonPointer :=
  ⟨p.tokens ++ [tok]⟩

/-- Append an array index token. -/
def pushIndex (p : JsonPointer) (idx : Nat) : JsonPointer :=
  p.push (toString idx)

/-- Escape a single reference token per RFC 6901 §3 (`~` → `~0`, `/` → `~1`). -/
def escapeChars : List Char → List Char
  | [] => []
  | '~' :: rest => '~' :: '0' :: escapeChars rest
  | '/' :: rest => '~' :: '1' :: escapeChars rest
  | c :: rest => c :: escapeChars rest

def escapeToken (s : String) : String :=
  String.ofList (escapeChars s.toList)

/-- Unescape a single reference token per RFC 6901 §4 (`~1` → `/`, `~0` → `~`). -/
def unescapeChars : List Char → Except String (List Char)
  | [] => .ok []
  | '~' :: '0' :: rest => (unescapeChars rest).map ('~' :: ·)
  | '~' :: '1' :: rest => (unescapeChars rest).map ('/' :: ·)
  | '~' :: _ => .error "invalid JSON Pointer escape sequence"
  | c :: rest => (unescapeChars rest).map (c :: ·)

def unescapeToken (s : String) : Except String String :=
  (unescapeChars s.toList).map String.ofList

/-- Proof that `unescapeChars` is a left-inverse of `escapeChars`. -/
theorem unescapeChars_escapeChars (cs : List Char) :
    unescapeChars (escapeChars cs) = .ok cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h1 : c = '~'
    · subst h1; simp [escapeChars, unescapeChars, ih, Except.map]
    · by_cases h2 : c = '/'
      · subst h2; simp [escapeChars, unescapeChars, ih, Except.map]
      · simp [escapeChars, unescapeChars, h1, ih, Except.map]

/-- Proof that `unescapeToken` is a left-inverse of `escapeToken`. -/
theorem unescapeToken_escapeToken (s : String) :
    unescapeToken (escapeToken s) = .ok s := by
  unfold unescapeToken escapeToken
  rw [String.toList_ofList, unescapeChars_escapeChars]
  simp [Except.map]

/-- Format a non-empty list of reference tokens as RFC 6901 escaped characters separated by `'/'`. -/
def formatTokensChars : List String → List Char
  | [] => []
  | [tok] => escapeChars tok.toList
  | tok :: rest => escapeChars tok.toList ++ '/' :: formatTokensChars rest

/-- Format a JSON Pointer to RFC 6901 string form (`""` or `"/a/b"`). -/
def toString (p : JsonPointer) : String :=
  match p.tokens with
  | [] => ""
  | toks => String.ofList ('/' :: formatTokensChars toks)

instance : ToString JsonPointer := ⟨toString⟩

/-- Format a JSON Pointer as an RFC 6901 §6 URI fragment identifier (`"#"` or `"#/a/%5Eb"`). -/
def toUriFragment (p : JsonPointer) : String :=
  "#" ++ Uri.percentEncodeFragment p.toString

/-- Split a character list on `'/'`, always producing at least one token list. -/
def splitSlashChars : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c == '/' then [] :: splitSlashChars rest
    else
      match splitSlashChars rest with
      | [] => [[c]]
      | hd :: tl => (c :: hd) :: tl

/-- Decode a list of escaped RFC 6901 character-list tokens. -/
def decodeTokensChars : List (List Char) → Except String (List String)
  | [] => .ok []
  | tok :: rest =>
    match unescapeChars tok with
    | .error e => .error e
    | .ok dec => (decodeTokensChars rest).map (String.ofList dec :: ·)

/-- Parse an RFC 6901 JSON Pointer string (`""` or `"/..."`). -/
def parse (s : String) : Except String JsonPointer :=
  match s.toList with
  | [] => .ok empty
  | '/' :: rest => (decodeTokensChars (splitSlashChars rest)).map JsonPointer.mk
  | _ => .error s!"JSON Pointer must be empty or start with '/': {s}"

theorem escapeChars_no_slash (cs : List Char) : '/' ∉ escapeChars cs := by
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
    by_cases h1 : c = '~'
    · subst h1; simp [escapeChars, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp [escapeChars, ih]
      · have heq : escapeChars (c :: rest) = c :: escapeChars rest := by
          conv => lhs; unfold escapeChars
          split <;> simp_all
        rw [heq]
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm h2, ih⟩

theorem splitSlashChars_nonempty (cs : List Char) : splitSlashChars cs ≠ [] := by
  induction cs with
  | nil => simp [splitSlashChars]
  | cons c rest _ =>
    unfold splitSlashChars
    by_cases h : c = '/'
    · subst h; simp
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      cases splitSlashChars rest <;> simp

theorem splitSlashChars_no_slash (xs : List Char) (hno : '/' ∉ xs) :
    splitSlashChars xs = [xs] := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ '/' := fun h => hno (h ▸ List.mem_cons_self)
    have hrest : '/' ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [splitSlashChars, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, ih hrest]

theorem splitSlashChars_append_slash (xs ys : List Char) (hno : '/' ∉ xs) :
    splitSlashChars (xs ++ '/' :: ys) = xs :: splitSlashChars ys := by
  induction xs with
  | nil => simp [splitSlashChars]
  | cons c rest ih =>
    have hc : c ≠ '/' := fun h => hno (h ▸ List.mem_cons_self)
    have hrest : '/' ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitSlashChars, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte,
      ih hrest]

theorem splitSlashChars_formatTokensChars :
    ∀ (toks : List String), toks ≠ [] →
      splitSlashChars (formatTokensChars toks) = toks.map (fun t => escapeChars t.toList)
  | [], hne => absurd rfl hne
  | [tok], _ => by
    simp only [formatTokensChars, List.map_cons, List.map_nil]
    exact splitSlashChars_no_slash (escapeChars tok.toList) (escapeChars_no_slash tok.toList)
  | tok :: tok2 :: rest, _ => by
    simp only [formatTokensChars, List.map_cons]
    rw [splitSlashChars_append_slash (escapeChars tok.toList) _ (escapeChars_no_slash tok.toList)]
    congr 1
    exact splitSlashChars_formatTokensChars (tok2 :: rest) (List.cons_ne_nil _ _)

theorem decodeTokensChars_map_escape (toks : List String) :
    decodeTokensChars (toks.map (fun t => escapeChars t.toList)) = .ok toks := by
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
    simp only [List.map_cons, decodeTokensChars, unescapeChars_escapeChars, ih, Except.map,
      String.ofList_toList]

/-- **RFC 6901 JSON Pointer Round-Trip Theorem**: parsing a formatted `JsonPointer` always
recovers the exact original `JsonPointer`. -/
theorem parse_toString (p : JsonPointer) : JsonPointer.parse p.toString = .ok p := by
  cases p with
  | mk toks =>
    cases toks with
    | nil => rfl
    | cons tok rest =>
      simp only [toString, parse, String.toList_ofList]
      rw [splitSlashChars_formatTokensChars (tok :: rest) (List.cons_ne_nil _ _)]
      rw [decodeTokensChars_map_escape]
      rfl

theorem toString_injective {p1 p2 : JsonPointer} (h : p1.toString = p2.toString) : p1 = p2 := by
  have h1 := parse_toString p1
  have h2 := parse_toString p2
  rw [h, h2] at h1
  exact Except.ok.inj h1 |>.symm

/-- Parse a URI fragment (WITHOUT leading `'#'`) as an RFC 6901 §6 JSON Pointer. -/
def fromUriFragment (frag : String) : Except String JsonPointer :=
  parse (Uri.percentDecode frag)

/-- Parse a non-negative array index per RFC 6901 §4 (no leading zeros except `"0"`). -/
def parseArrayIndex (tok : String) : Option Nat :=
  match tok.toList with
  | [] => none
  | ['0'] => some 0
  | c :: cs =>
    if '1' ≤ c && c ≤ '9' && cs.all (fun ch => '0' ≤ ch && ch ≤ '9') then
      tok.toNat?
    else
      none

/-- Resolve a JSON Pointer against a `Value`. -/
def resolve (p : JsonPointer) (v : Value) : Option Value :=
  let rec go : List String → Value → Option Value
    | [], cur => some cur
    | tok :: rest, .obj fs =>
      match Value.lookupField fs tok with
      | some next => go rest next
      | none => none
    | tok :: rest, .arr xs =>
      match parseArrayIndex tok with
      | some idx =>
        match xs[idx]? with
        | some next => go rest next
        | none => none
      | none => none
    | _ :: _, _ => none
  go p.tokens v

theorem resolve_empty (v : Value) : empty.resolve v = some v := rfl

private theorem list_getElem?_eqv {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (helem : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i].eqv ys[i])
    (hwf1 : ∀ x ∈ xs, x.WellFormed) (hwf2 : ∀ y ∈ ys, y.WellFormed)
    (idx : Nat) :
    match xs[idx]?, ys[idx]? with
    | none, none => True
    | some a, some b => a.WellFormed ∧ b.WellFormed ∧ a.eqv b
    | _, _ => False := by
  by_cases hlt : idx < xs.length
  · have hlt2 : idx < ys.length := by omega
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
    exact ⟨hwf1 _ (List.getElem_mem hlt), hwf2 _ (List.getElem_mem hlt2), helem idx hlt hlt2⟩
  · have hlt2 : ¬ idx < ys.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none (Nat.le_of_not_lt hlt2)]
    trivial

/-- **Unconditional JSON Pointer Resolution Invariance under `Value.eqv`**:
resolving any pointer against two semantically equivalent JSON values (without requiring
`WellFormed`) either fails on both or returns two semantically equivalent subvalues. -/
theorem resolve_eqv_of_eqv (p : JsonPointer) {v1 v2 : Value} (heqv : v1.eqv v2) :
    match p.resolve v1, p.resolve v2 with
    | none, none => True
    | some w1, some w2 => w1.eqv w2
    | _, _ => False := by
  unfold resolve
  suffices ∀ (toks : List String) (u1 u2 : Value),
      u1.eqv u2 →
      match resolve.go toks u1, resolve.go toks u2 with
      | none, none => True
      | some w1, some w2 => w1.eqv w2
      | _, _ => False by
    exact this p.tokens v1 v2 heqv
  intro toks
  induction toks with
  | nil => intro u1 u2 he; exact he
  | cons tok rest ih =>
    intro u1 u2 he
    cases u1 <;> cases u2 <;> try (rw [Value.eqv.eq_def] at he; exact False.elim he)
    · simp [resolve.go]
    · simp [resolve.go]
    · simp [resolve.go]
    · simp [resolve.go]
    · rename_i xs1 xs2
      rw [Value.eqv.eq_def] at he
      rcases he with ⟨hlen, helem⟩
      simp only [resolve.go]
      cases parseArrayIndex tok with
      | none => trivial
      | some idx =>
        dsimp only
        by_cases hlt : idx < xs1.length
        · have hlt2 : idx < xs2.length := by omega
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
          exact ih _ _ (helem idx hlt hlt2)
        · have hlt2 : ¬ idx < xs2.length := by omega
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none (Nat.le_of_not_lt hlt2)]
          trivial
    · rename_i fs1 fs2
      have hk := (Value.eqv_obj_iff fs1 fs2).mp he tok
      simp only [resolve.go]
      cases h1 : Value.lookupField fs1 tok <;> cases h2 : Value.lookupField fs2 tok <;> simp [h1, h2] at hk ⊢
      exact ih _ _ hk

/-- **JSON Pointer Resolution Invariance under Semantic JSON Equivalence (`Value.eqv`)**:
resolving any pointer against two semantically equivalent well-formed JSON values either fails
on both or returns two semantically equivalent well-formed subvalues. -/
theorem resolve_of_eqv (p : JsonPointer) {v1 v2 : Value}
    (hwf1 : v1.WellFormed) (hwf2 : v2.WellFormed) (heqv : v1.eqv v2) :
    match p.resolve v1, p.resolve v2 with
    | none, none => True
    | some w1, some w2 => w1.WellFormed ∧ w2.WellFormed ∧ w1.eqv w2
    | _, _ => False := by
  unfold resolve
  suffices ∀ (toks : List String) (u1 u2 : Value),
      u1.WellFormed → u2.WellFormed → u1.eqv u2 →
      match resolve.go toks u1, resolve.go toks u2 with
      | none, none => True
      | some w1, some w2 => w1.WellFormed ∧ w2.WellFormed ∧ w1.eqv w2
      | _, _ => False by
    exact this p.tokens v1 v2 hwf1 hwf2 heqv
  intro toks
  induction toks with
  | nil =>
    intro u1 u2 hw1 hw2 he
    exact ⟨hw1, hw2, he⟩
  | cons tok rest ih =>
    intro u1 u2 hw1 hw2 he
    cases u1 <;> cases u2 <;> try (rw [Value.eqv.eq_def] at he; exact False.elim he)
    · simp [resolve.go]
    · simp [resolve.go]
    · simp [resolve.go]
    · simp [resolve.go]
    · rename_i xs1 xs2
      rw [Value.wellFormed_arr_iff] at hw1 hw2
      rw [Value.eqv.eq_def] at he
      rcases he with ⟨hlen, helem⟩
      simp only [resolve.go]
      cases parseArrayIndex tok with
      | none => trivial
      | some idx =>
        have hidx := list_getElem?_eqv hlen helem hw1 hw2 idx
        cases h1 : xs1[idx]? <;> cases h2 : xs2[idx]? <;> simp [h1, h2] at hidx ⊢
        exact ih _ _ hidx.1 hidx.2.1 hidx.2.2
    · rename_i fs1 fs2
      rw [Value.wellFormed_obj_iff] at hw1 hw2
      have hk := (Value.eqv_obj_iff fs1 fs2).mp he tok
      simp only [resolve.go]
      cases h1 : Value.lookupField fs1 tok <;> cases h2 : Value.lookupField fs2 tok <;> simp [h1, h2] at hk ⊢
      exact ih _ _ (hw1.2 _ (Value.mem_of_lookupField h1)) (hw2.2 _ (Value.mem_of_lookupField h2)) hk

instance : LawfulBEq JsonPointer where
  eq_of_beq {a b} h := by
    cases a with | mk t1 =>
    cases b with | mk t2 =>
    have h' : (t1 == t2) = true := h
    exact congrArg JsonPointer.mk (beq_iff_eq.mp h')
  rfl {a} := by
    cases a with | mk t =>
    exact beq_self_eq_true t

instance : Lean.ToJson JsonPointer := ⟨fun p => .str p.toString⟩

instance : Lean.FromJson JsonPointer where
  fromJson?
    | .str s => parse s
    | j => .error s!"expected JSON Pointer string, got {j.compress}"

theorem fromJson?_toJson (p : JsonPointer) : Lean.fromJson? (Lean.toJson p) = .ok p :=
  parse_toString p

end JsonPointer

end Jsonschema
