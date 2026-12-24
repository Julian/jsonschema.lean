module

public import Uri.Resolve

@[expose] public section

namespace Uri

/-!
# Formal Properties of `Uri`
-/

private theorem splitOnceGo_fst_no_sep {sep : Char} {before cs : List Char} {a b : String}
    (hb : sep ∉ before) (h : splitOnceGo sep before cs = some (a, b)) :
    sep ∉ a.toList := by
  induction cs generalizing before with
  | nil => simp [splitOnceGo] at h
  | cons c rest ih =>
    unfold splitOnceGo at h
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rw [String.toList_ofList]
      intro hm
      exact hb (List.mem_reverse.mp hm)
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (by intro hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm; exact hc rfl; exact hb hm) h

private theorem splitOnceGo_none_of_not_mem {sep : Char} {before cs : List Char}
    (hno : sep ∉ cs) : splitOnceGo sep before cs = none := by
  induction cs generalizing before with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ sep := fun h => hno (h ▸ List.mem_cons_self)
    have hrest : sep ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [splitOnceGo, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

theorem stripFragment_no_hash (s : String) : '#' ∉ (stripFragment s).toList := by
  unfold stripFragment splitFragment
  cases h : splitOnce s '#' with
  | none =>
    intro hmem
    unfold splitOnce at h
    have hcontra : ∀ (before cs : List Char), '#' ∈ cs → splitOnceGo '#' before cs ≠ none := by
      intro before cs hm
      induction cs generalizing before with
      | nil => cases hm
      | cons c rest ih =>
        unfold splitOnceGo
        by_cases hc : c = '#'
        · subst hc; simp
        · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
          cases hm with
          | head => exact absurd rfl hc
          | tail _ hmr => exact ih (c :: before) hmr
    exact hcontra [] s.toList hmem h
  | some p =>
    rcases p with ⟨a, b⟩
    exact splitOnceGo_fst_no_sep (by simp) h

theorem stripFragment_of_no_hash {s : String} (hno : '#' ∉ s.toList) :
    stripFragment s = s := by
  unfold stripFragment splitFragment splitOnce
  rw [splitOnceGo_none_of_not_mem hno]

/-- `Uri.stripFragment` is idempotent on all strings. -/
theorem stripFragment_idempotent (s : String) :
    stripFragment (stripFragment s) = stripFragment s :=
  stripFragment_of_no_hash (stripFragment_no_hash s)

theorem splitFragment_fst_eq_stripFragment (s : String) :
    (splitFragment s).1 = stripFragment s := rfl

theorem toAsciiLowerChar_idempotent (c : Char) :
    toAsciiLowerChar (toAsciiLowerChar c) = toAsciiLowerChar c := by
  unfold toAsciiLowerChar
  by_cases h : ('A' ≤ c && c ≤ 'Z') = true
  · simp only [h, ↓reduceIte]
    have h1 : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    have hv : (Char.ofNat (c.toNat + 32)).val.toNat = c.val.toNat + 32 := by
      have hvalid : Nat.IsValidChar (c.val.toNat + 32) := Or.inl (by omega)
      simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
      rfl
    have hnot : ('A' ≤ Char.ofNat (c.toNat + 32) && Char.ofNat (c.toNat + 32) ≤ 'Z') = false := by
      rw [Bool.and_eq_false_iff]
      right
      simp only [decide_eq_false_iff_not, Char.le_def, UInt32.le_iff_toNat_le, hv]
      change ¬ (c.val.toNat + 32 ≤ 90)
      omega
    simp [hnot]
  · simp [h]

theorem toAsciiLower_idempotent (s : String) :
    toAsciiLower (toAsciiLower s) = toAsciiLower s := by
  unfold toAsciiLower
  rw [String.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact toAsciiLowerChar_idempotent c

theorem removeDotSegments_empty : removeDotSegments "" = "" := rfl

theorem parse_empty : parse "" = {} := rfl

theorem format_empty : format {} = "" := rfl

theorem normalizeUri_empty : normalizeUri {} = {} := rfl

theorem normalize_empty : normalize "" = "" := rfl

theorem normalizeBase_empty : normalizeBase "" = "" := rfl

theorem resolveUri_empty_empty : resolveUri {} {} = {} := rfl

theorem resolve_empty_empty : resolve "" "" = "" := rfl

theorem withoutFragment_fragment (u : Uri) : u.withoutFragment.fragment = none := rfl

theorem withoutQuery_query (u : Uri) : u.withoutQuery.query = none := rfl

end Uri
