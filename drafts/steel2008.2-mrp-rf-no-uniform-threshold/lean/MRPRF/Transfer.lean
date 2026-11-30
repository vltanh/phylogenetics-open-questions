import MRPRF.Main

namespace MRPRF

noncomputable section
open scoped BigOperators

/-- Score comparison on actual characters, obtained from the local Fitch table. -/
theorem score_delta_lower (h : ℕ) (χ : ℕ → Bool) : -1 ≤ scoreDelta h χ := by
  have heq := actual_fitch_difference h χ
  have hb := (local_difference_bounds (fitch χ (caterpillar 0 h)).1
    (fitch χ (caterpillar (h + 1) h)).1 (χ (2 * h + 2)) (χ (2 * h + 3))).1
  rw [← heq] at hb
  unfold scoreDelta
  exact_mod_cast hb

theorem source_gap_lower (r : ℕ) (χ : Fin (4 * r + 3) → ℕ → Bool) :
    -(4 * (r : ℝ) + 3) ≤ sourceGap r χ := by
  calc
    -(4 * (r : ℝ) + 3) = ∑ _j : Fin (4 * r + 3), (-1 : ℝ) := by simp
    _ ≤ sourceGap r χ := Finset.sum_le_sum (fun j _ => score_delta_lower _ _)

/-- Elementary finite-sample transfer from the two exact tree-count moments.
The two identities are the standard split-count/refinement-count presentation,
not a hypothesis that the truth already has larger expected loss. -/
theorem positive_tilted_tree_loss
    (r N : ℕ) (hN : 0 < N) (q : ℝ) (hq : 1 ≤ q)
    (characters : Fin N → Fin (4 * r + 3) → ℕ → Bool)
    (common : Fin N → ℕ)
    (hsplit : (∑ u, sourceGap r (characters u)) / (N : ℝ) = uniformGap r)
    (hrefine : (∑ u, q ^ common u) / (N : ℝ) = rfMoment (4 * r + 4) q)
    (hpositive : 0 < certificateMargin r q) :
    0 < (∑ u, q ^ common u * sourceGap r (characters u)) /
      (∑ u, q ^ common u) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∀ u : Fin N, 1 ≤ q ^ common u := fun u => one_le_pow₀ hq
  have hterm : ∀ u : Fin N,
      sourceGap r (characters u) - (4 * (r : ℝ) + 3) * (q ^ common u - 1) ≤
      q ^ common u * sourceGap r (characters u) := by
    intro u
    have hmul := mul_nonneg (sub_nonneg.mpr (hw u))
      (by linarith [source_gap_lower r (characters u)] :
        0 ≤ sourceGap r (characters u) + (4 * (r : ℝ) + 3))
    nlinarith
  have hsum := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin N))) => hterm u)
  have havg := div_le_div_of_nonneg_right hsum hNr.le
  have hleft :
      (∑ u : Fin N, (sourceGap r (characters u) -
        (4 * (r : ℝ) + 3) * (q ^ common u - 1))) / (N : ℝ) = certificateMargin r q := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sub_div, mul_div_assoc, sub_div, div_self (ne_of_gt hNr), hsplit, hrefine]
    rfl
  rw [hleft] at havg
  have hnum : 0 < ∑ u, q ^ common u * sourceGap r (characters u) :=
    (div_pos_iff_of_pos_right hNr).mp (lt_of_lt_of_le hpositive havg)
  have hden : 0 < ∑ u : Fin N, q ^ common u := by
    have hsumone : (N : ℝ) ≤ ∑ u : Fin N, q ^ common u := by
      simpa using Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin N))) => hw u)
    exact lt_of_lt_of_le hNr hsumone
  exact div_pos hnum hden

/-- Direct finite-size theorem on actual Fitch scores: the favorable certificate
is derived here, not supplied as a hypothesis. -/
theorem finite_size_tilted_tree_loss
    (r N : ℕ) (hN : 0 < N) (q : ℝ) (hq : 1 ≤ q)
    (characters : Fin N → Fin (4 * r + 3) → ℕ → Bool)
    (common : Fin N → ℕ)
    (hsplit : (∑ u, sourceGap r (characters u)) / (N : ℝ) = uniformGap r)
    (hrefine : (∑ u, q ^ common u) / (N : ℝ) = rfMoment (4 * r + 4) q)
    (hsize : (96 * (q - 1) * Real.exp (3 * (q - 1))) ^ 2 < 12 * (r : ℝ) + 13) :
    0 < (∑ u, q ^ common u * sourceGap r (characters u)) /
      (∑ u, q ^ common u) := by
  exact positive_tilted_tree_loss r N hN q hq characters common hsplit hrefine
    (finite_size_positive r q hq hsize)

end

end MRPRF
