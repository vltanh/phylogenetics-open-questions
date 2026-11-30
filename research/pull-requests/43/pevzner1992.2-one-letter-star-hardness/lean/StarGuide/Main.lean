import StarGuide.Reduction

namespace StarGuide

open Finset
open scoped BigOperators

/- The complete value-preserving statement, for every additive threshold z.
   It does not merely assume a favorable center or invoke graph hardness. -/
theorem exact_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (z : ℤ) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r + z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ z := by
  constructor
  · rintro ⟨p, a, hscore⟩
    obtain ⟨s, hs⟩ := normalize_guide G ht hr hD p a
    refine ⟨s, ?_⟩
    rw [one_column_attains, hub_score_identity] at hs
    linarith
  · rintro ⟨s, hs⟩
    refine ⟨hubGuide s, oneColumn t r, ?_⟩
    rw [one_column_attains, hub_score_identity]
    linarith

theorem factor_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r) ↔
      HasCliqueFactor G := by
  have h := exact_threshold G ht hr hD 0
  simp only [add_zero] at h
  rw [h]
  constructor
  · rintro ⟨s, hs⟩
    have hlo := (bad_count_bounds G (hubGuide s)).1
    have hz : badCount G (hubGuide s) = 0 := by omega
    exact ⟨s, (zero_bad_iff_clique_partition G s).mp hz⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, ((zero_bad_iff_clique_partition G s).mpr hs).le⟩

theorem optimal_center {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r)
    (hopt : Optimal D G p a) : p none = none := by
  by_contra hp
  have hlt := every_hub_beats_nonhub G ht hr hD (Equiv.refl _) p hp a
  have hle := hopt (hubGuide (Equiv.refl _)) (oneColumn t r)
  linarith

theorem optimal_hub_iff {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (s : Equiv.Perm (Vertex t r)) :
    Optimal D G (hubGuide s) (oneColumn t r) ↔
      ∀ u : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ badCount G (hubGuide u) := by
  constructor
  · intro hopt u
    have h := hopt (hubGuide u) (oneColumn t r)
    rw [one_column_attains, one_column_attains, hub_score_identity, hub_score_identity] at h
    linarith
  · intro hmin p a
    obtain ⟨u, hu⟩ := normalize_guide G ht hr hD p a
    have hm := hmin u
    rw [one_column_attains, hub_score_identity] at hu ⊢
    linarith

theorem optimizer_exists {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    ∃ s : Equiv.Perm (Vertex t r), Optimal D G (hubGuide s) (oneColumn t r) := by
  classical
  obtain ⟨s, hs, hmin⟩ := (univ : Finset (Equiv.Perm (Vertex t r))).exists_min_image
    (fun u => badCount G (hubGuide u)) univ_nonempty
  exact ⟨s, (optimal_hub_iff G ht hr hD s).mpr (fun u => hmin u (mem_univ u))⟩

end StarGuide
