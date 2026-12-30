import TkfComposition.Fibres

open scoped BigOperators

namespace TkfComposition

theorem silent_coordinates_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ} {p a : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (∀ i, silent M (a i) (p i)) ↔ pointMass M p a := by
  classical
  constructor
  · intro hs
    have hex : ∃ j, p j ≠ 0 := by
      by_contra! hz
      have hzero : (∑ i, p i) = 0 := by simp [hz]
      linarith
    obtain ⟨j, hj⟩ := hex
    obtain ⟨hpj, haj⟩ : p j = 1 ∧ a j = M :=
      (hs j).resolve_left (fun hh => hj hh.1)
    have hout : ∀ i, i ≠ j → p i = 0 := by
      intro i hij
      have herase : (∑ k ∈ Finset.univ.erase j, p k) = 0 := by
        have he := Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)
        rw [hsum, hpj] at he
        linarith
      have hle : p i ≤ ∑ k ∈ Finset.univ.erase j, p k := by
        apply Finset.single_le_sum (fun k _ => hp k)
        simp [hij]
      rw [herase] at hle
      exact le_antisymm hle (hp i)
    refine ⟨j, ?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst i
        simp [hpj]
      · simp [hij, hout i hij]
    · intro i
      by_cases hij : i = j
      · subst i
        simp [haj]
      · have hpiz := hout i hij
        have hai : a i = 0 := by
          rcases hs i with hh | hh
          · exact hh.2
          · exfalso
            linarith [hh.1]
        simp [hij, hai]
  · rintro ⟨j, hpj, haj⟩ i
    by_cases hij : i = j
    · exact Or.inr ⟨by simpa [hij] using hpj i, by simpa [hij] using haj i⟩
    · exact Or.inl ⟨by simpa [hij] using hpj i, by simpa [hij] using haj i⟩

theorem alphabet_point_fibres {α : Type*} [Fintype α] [DecidableEq α]
    {M β c d e : ℝ} {p q a b : α → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : ∀ i, admissible M (a i) (p i) d)
    (hb : ∀ i, admissible M (b i) (q i) e)
    (hsum : ∑ i, p i = 1) :
    (∀ i, observable M (a i) β c (p i) d = observable M (b i) β c (q i) e) ↔
      p = q ∧ a = b ∧ (d = e ∨ pointMass M p a) := by
  rw [alphabet_fibres hM hβ hc ha hb,
    silent_coordinates_iff (fun i => (ha i).2.2.1) hsum]

theorem count_symbol_le_length {α : Type*} [DecidableEq α] (i : α) (root : List α) :
    countSymbol i root ≤ root.length := by
  induction root with
  | nil => simp [countSymbol]
  | cons s ss ih =>
      simp only [countSymbol, List.length_cons]
      split_ifs <;> omega

theorem root_observable_formula {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    rootObservable i β c p d root =
      observable root.length (countSymbol i root) β c p d := by
  obtain ⟨_, hx, _, hnx, hxx⟩ := root_jet_moments i β c p d root
  unfold rootObservable observable
  rw [hx, hnx, hxx]

theorem root_composition_inverse {α : Type*} [DecidableEq α]
    (i : α) (root : List α) {β c : ℝ}
    (hroot : 0 < root.length) (hβ : 0 < β) (hc : 0 < c) (p d : ℝ) :
    recoverComposition root.length β c
      (rootJet i β c p d root).x (rootJet i β c p d root).knx = p := by
  obtain ⟨_, hx, _, hnx, _⟩ := root_jet_moments i β c p d root
  rw [hx, hnx]
  exact composition_inverse (by exact_mod_cast hroot) hβ hc _ _ _

theorem root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β c d e : ℝ} {p q : α → ℝ}
    (hlen : root.length = root'.length) (hroot : 0 < root.length)
    (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    (∀ i, rootObservable i β c (p i) d root = rootObservable i β c (q i) e root') ↔
      p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  have ha : ∀ i, admissible (root.length : ℝ) (countSymbol i root) (p i) d := by
    intro i
    refine ⟨by positivity, ?_, (hp i).1, (hp i).2, hd⟩
    exact_mod_cast count_symbol_le_length i root
  have hb : ∀ i, admissible (root.length : ℝ) (countSymbol i root') (q i) e := by
    intro i
    refine ⟨by positivity, ?_, (hq i).1, (hq i).2, he⟩
    rw [hlen]
    exact_mod_cast count_symbol_le_length i root'
  simp_rw [root_observable_formula, ← hlen]
  exact alphabet_point_fibres (by exact_mod_cast hroot) hβ hc ha hb hsum

end TkfComposition
