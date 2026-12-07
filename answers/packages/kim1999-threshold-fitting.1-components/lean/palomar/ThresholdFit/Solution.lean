module

public import ThresholdFit.Defs

public section

namespace ThresholdFitChallenge
open ThresholdFit

theorem long_pair_bound (q r d fitted : ℝ) (_hr : 0 ≤ r) (hd : q ≤ d) :
    entryFits q r d fitted ↔ min q (d - r) ≤ fitted := by
  constructor
  · intro h
    by_cases hg : fitted < q
    · have herror := h ((min_le_right d fitted).trans_lt hg)
      have hdiff := (le_abs_self (d - fitted)).trans herror
      exact (min_le_right q (d - r)).trans (by linarith)
    · exact (min_le_left q (d - r)).trans (le_of_not_gt hg)
  · intro h hshort
    have hg : fitted < q := by
      rcases min_lt_iff.mp hshort with hc | hc
      · exact (not_lt_of_ge hd hc).elim
      · exact hc
    have hfit : d - r ≤ fitted := by
      rcases min_le_iff.mp h with hc | hc
      · exact (not_lt_of_ge hc hg).elim
      · exact hc
    rw [abs_of_nonneg (by linarith : 0 ≤ d - fitted)]
    linarith

theorem fixed_cutoff_matches_full_loss {V : Type*} (q r : ℝ)
    (d fitted : V → V → ℝ) (short : ∀ i j, i ≠ j → d i j < q) :
    fits q r d fitted ↔ ∀ i j, i ≠ j → |d i j - fitted i j| ≤ r := by
  constructor
  · intro h i j hij
    exact h i j hij ((min_le_left _ _).trans_lt (short i j hij))
  · intro h i j hij _
    exact h i j hij

theorem component_budget {V C : Type*} (q r : ℝ) (block : V → C)
    (d fitted : V → V → ℝ)
    (far : ∀ i j, block i ≠ block j → q ≤ d i j ∧ q ≤ fitted i j) :
    fits q r d fitted ↔ componentFits q r block d fitted := by
  constructor
  · intro h i j hij _
    exact h i j hij
  · intro h i j hij
    by_cases hblock : block i = block j
    · exact h i j hij hblock
    · intro hshort
      have hfar := far i j hblock
      exact (not_lt_of_ge (le_min hfar.1 hfar.2) hshort).elim

theorem forest_path_budget (q r d s : ℝ) (pathLength : ℕ)
    (hr : 0 ≤ r) (hLength : 0 < pathLength) :
    min q (d - r) ≤ capacity s r pathLength ↔ pathBudget q d s pathLength ≤ r := by
  have hl : (0 : ℝ) < pathLength := by exact_mod_cast hLength
  unfold capacity pathBudget
  rw [min_le_iff, max_le_iff, min_le_iff]
  rw [div_le_iff₀ hl, div_le_iff₀ (by linarith : 0 < (pathLength : ℝ) + 1)]
  constructor
  · rintro (h | h) <;> refine ⟨hr, ?_⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨_, h | h⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem strict_forest_path_slack (q r d s : ℝ) (pathLength : ℕ)
    (hLength : 2 ≤ pathLength) :
    min q (d - r) < capacity s r pathLength ↔
      ∃ η > 0, min q (d - r) ≤ positiveForestDistance s r η pathLength := by
  have hL : (2 : ℝ) ≤ pathLength := by exact_mod_cast hLength
  constructor
  · intro h
    let gap := capacity s r pathLength - min q (d - r)
    have hgap : 0 < gap := sub_pos.mpr h
    have hden : 0 < 4 * ((pathLength : ℝ) - 1) := by linarith
    refine ⟨gap / (4 * ((pathLength : ℝ) - 1)), div_pos hgap hden, ?_⟩
    have hfactor :
        (2 * (gap / (4 * ((pathLength : ℝ) - 1)))) * ((pathLength : ℝ) - 1) = gap / 2 := by
      field_simp [ne_of_gt (show (0 : ℝ) < (pathLength : ℝ) - 1 by linarith)]
      ring
    unfold positiveForestDistance
    rw [hfactor]
    dsimp [gap, capacity] at *
    linarith
  · rintro ⟨eta, hpos, h⟩
    unfold positiveForestDistance at h
    unfold capacity
    have hfactor : 0 < 2 * eta * ((pathLength : ℝ) - 1) := by
      exact mul_pos (by positivity) (by linarith)
    linarith

end ThresholdFitChallenge
