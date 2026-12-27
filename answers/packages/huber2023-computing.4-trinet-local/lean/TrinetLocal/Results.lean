module
public import TrinetLocal.Defs
public noncomputable section

namespace TrinetLocal

theorem unanimous_local {X : Taxa} {C : List Net} {A N T : Net}
    (ha : A ∈ C) (ht : shared C X T) (hn : builds X C X N)
    (unique : ∀ U V, restriction A X U → restriction A X V → iso U V) :
    iso N T := by
  cases hn with
  | common _ h => exact unique _ _ (h A ha) (ht A ha)
  | connected _ h _ _ => exact (h ⟨T, ht⟩).elim
  | joined h _ _ _ _ _ _ => exact (h ⟨T, ht⟩).elim

theorem input_admissible {X : Taxa} {C : List Net} (h : profile X C)
    {A : Net} (ha : A ∈ C) (least : ∀ B ∈ C, rank A ≤ rank B) (fixStars : Bool) :
    admissible X C fixStars A :=
  ⟨h.2 A ha, fun _ _ hl => hl.2.1 A ha, least, fun _ _ _ _ hs => hs A ha⟩

private theorem least_rank_input {X : Taxa} {C : List Net} (h : profile X C) :
    ∃ A ∈ C, ∀ B ∈ C, rank A ≤ rank B := by
  classical
  have p : ∃ n, ∃ A ∈ C, rank A = n := by
    cases hC : C with
    | nil => exact (h.1 hC).elim
    | cons a rest => exact ⟨rank a, a, by simp, rfl⟩
  obtain ⟨A, ha, hra⟩ := Nat.find_spec p
  exact ⟨A, ha, fun B hb => by rw [hra]; exact Nat.find_min' p ⟨B, hb, rfl⟩⟩

theorem optimal_exists {X : Taxa} {C : List Net} (h : profile X C) (fixStars : Bool) :
    ∃ N, optimal X C fixStars N := by
  classical
  obtain ⟨A, ha, least⟩ := least_rank_input h
  have p : ∃ n, ∃ N, admissible X C fixStars N ∧ strictExtras X C N = n :=
    ⟨strictExtras X C A, A, input_admissible h ha least fixStars, rfl⟩
  obtain ⟨N, hn, hscore⟩ := Nat.find_spec p
  exact ⟨N, hn, fun B hb => by rw [hscore]; exact Nat.find_min' p ⟨B, hb, rfl⟩⟩

theorem optimal_extras_le_disputed {X : Taxa} {C : List Net} (h : profile X C)
    (starStatus : ∀ A ∈ C, ∀ Y ∈ triples X, ∀ U V,
      restriction A Y U → restriction A Y V → (star U ↔ star V))
    {fixStars : Bool} {N : Net} (hn : optimal X C fixStars N) :
    strictExtras X C N ≤ (free X C true).card := by
  classical
  obtain ⟨A, ha, least⟩ := least_rank_input h
  refine (hn.2 A (input_admissible h ha least fixStars)).trans ?_
  unfold strictExtras
  apply Finset.card_le_card
  intro Y hy
  obtain ⟨hy, ⟨U, hu, hinfo⟩, hnl⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨hy, ?_⟩
  rintro ⟨V, hs, _⟩
  have hv : ¬star V := fun hv => hinfo ((starStatus A ha Y hy U V hu (hs A ha)).mpr hv)
  exact hnl ⟨V, hy, hs, hv⟩

theorem resolvedCount_eq_extras_add_locks {X : Taxa} {C : List Net} {N : Net}
    (preserves : containsLocks X C N) :
    resolvedCount X N = strictExtras X C N + lockedCount X C := by
  classical
  unfold lockedCount
  let resolved := (triples X).filter (fun Y => ∃ t, restriction N Y t ∧ ¬star t)
  let locked := fun Y => ∃ t, lock X C Y t
  have hlock : resolved.filter locked = (triples X).filter locked := by
    ext Y
    simp only [Finset.mem_filter, resolved]
    constructor
    · exact fun ⟨⟨hy, _⟩, hl⟩ => ⟨hy, hl⟩
    · rintro ⟨hy, t, hl⟩
      exact ⟨⟨hy, t, preserves Y t hl, hl.2.2⟩, t, hl⟩
  have hextra : (resolved.filter (fun Y => ¬locked Y)).card = strictExtras X C N := by
    simp [resolved, locked, strictExtras, Finset.filter_filter]
  have h := Finset.card_filter_add_card_filter_not (s := resolved) locked
  rw [hlock, hextra, Nat.add_comm] at h
  exact h.symm

theorem minimum_tree_of_feasible_equivalence {X : Taxa} {C : List Net} {N : Net}
    (feasible : ∀ A, admissible X C false A ↔ localTree X C A) :
    optimal X C false N ↔ minILC X C N := by
  classical
  constructor
  · rintro ⟨hn, hmin⟩
    refine ⟨(feasible N).mp hn, fun A ha => ?_⟩
    have hadm := (feasible A).mpr ha
    rw [resolvedCount_eq_extras_add_locks hn.2.1, resolvedCount_eq_extras_add_locks hadm.2.1]
    exact Nat.add_le_add_right (hmin A hadm) _
  · rintro ⟨hn, hmin⟩
    have hadm := (feasible N).mpr hn
    refine ⟨hadm, fun A ha => ?_⟩
    have h := hmin A ((feasible A).mp ha)
    rw [resolvedCount_eq_extras_add_locks hadm.2.1, resolvedCount_eq_extras_add_locks ha.2.1] at h
    exact Nat.le_of_add_le_add_right h

theorem finite_tables_of_encoding {X : Taxa} {C : List Net} {fixStars : Bool}
    (encode : Net → Taxa → Fin 84)
    (agrees : ∀ A B Y t, restriction A Y t → restriction B Y t → encode A Y = encode B Y)
    (determines : ∀ A B, valid X A → valid X B →
      (∀ Y ∈ triples X, encode A Y = encode B Y) → iso A B) :
    ∃ f : Net → Fin (free X C fixStars).card → Fin 84,
      ∀ A B, admissible X C fixStars A → admissible X C fixStars B → f A = f B → iso A B := by
  classical
  let e := (free X C fixStars).equivFin
  refine ⟨fun A i => encode A (e.symm i : ↑(free X C fixStars)), ?_⟩
  intro A B ha hb heq
  refine determines A B ha.1 hb.1 ?_
  intro Y hy
  by_cases hf : Y ∈ free X C fixStars
  · have hh := congrFun heq (e ⟨Y, hf⟩)
    simpa using hh
  · have hfixed : ∃ t, shared C Y t ∧ (fixStars = true ∨ ¬star t) := by
      by_contra h
      exact hf (Finset.mem_filter.mpr ⟨hy, h⟩)
    obtain ⟨t, hs, hfix | hinfo⟩ := hfixed
    · exact agrees A B Y t (ha.2.2.2 hfix Y hy t hs) (hb.2.2.2 hfix Y hy t hs)
    · exact agrees A B Y t (ha.2.1 Y t ⟨hy, hs, hinfo⟩) (hb.2.1 Y t ⟨hy, hs, hinfo⟩)

end TrinetLocal
