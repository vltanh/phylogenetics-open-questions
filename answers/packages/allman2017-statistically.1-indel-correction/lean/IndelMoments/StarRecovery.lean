module
public import IndelMoments.TwoLeaf
public import IndelMoments.LengthVariance

@[expose] public section

namespace IndelMoments

noncomputable section

/-- Three independently evolved leaves below the same hidden uniform ancestor
identify every branch survival, insertion probability, and mutation correlation.
Only actual leaf one/two-mer cross moments and leaf length means/variances occur
in the hypotheses. The ancestral length is prescribed, but its sequence is not.
The no-insertion probabilities and mutation correlations must be positive. Formal part of `thm:star`. -/
theorem three_leaf_star_identifiable (n : ℕ)
    (p rho u q sigma v : Fin 3 → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hrho : ∀ i, 0 < rho i ∧ rho i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (hsigma : ∀ i, 0 < sigma i ∧ sigma i ≤ 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1)
    (hmean : ∀ i, fullLengthMoment (n + 2) (p i) (u i) =
      fullLengthMoment (n + 2) (q i) (v i))
    (hvariance : ∀ i, fullLengthVariance (n + 2) (p i) (u i) =
      fullLengthVariance (n + 2) (q i) (v i))
    (hone : ∀ i j, i < j →
      leafOneMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafOneMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j))
    (htwo : ∀ i j, i < j →
      leafTwoMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafTwoMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j)) :
    (∀ i, p i = q i) ∧ (∀ i, rho i = sigma i) ∧ (∀ i, u i = v i) := by
  have hm : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs (i : Fin 3) : lengthRatio (p i) (u i) = lengthRatio (q i) (v i) := by
    apply mul_left_cancel₀ hm
    simpa only [exact_length_moment] using hmean i
  have hvar (i : Fin 3) :
      lengthVarianceRatio (p i) (u i) = lengthVarianceRatio (q i) (v i) := by
    apply mul_left_cancel₀ hm
    simpa only [exact_length_variance] using hvariance i
  have hc (i : Fin 3) : (1 - p i) * (1 - u i) = (1 - q i) * (1 - v i) := by
    have hsum := hs i
    have hsq := congrArg (fun t : ℝ => t ^ 2) hsum
    have hvr := hvar i
    unfold lengthRatio at hsum hsq
    unfold lengthVarianceRatio at hvr
    nlinarith
  have hd (i j : Fin 3) : leafSharedGap (p i) (u i) (p j) (u j) =
      leafSharedGap (q i) (v i) (q j) (v j) := by
    unfold leafSharedGap leafNoInsertion
    calc
      (1 - p i) * (1 - p j) * ((1 - u i) * (1 - u j)) =
        ((1 - p i) * (1 - u i)) * ((1 - p j) * (1 - u j)) := by ring
      _ = ((1 - q i) * (1 - v i)) * ((1 - q j) * (1 - v j)) := by rw [hc i, hc j]
      _ = (1 - q i) * (1 - q j) * ((1 - v i) * (1 - v j)) := by ring
  have ha (i j : Fin 3) (hij : i < j) :
      leafAmplitude (p i) (rho i) (p j) (rho j) =
        leafAmplitude (q i) (sigma i) (q j) (sigma j) := by
    apply mul_left_cancel₀ hm
    simpa only [two_leaf_exact_one] using hone i j hij
  have hh (i j : Fin 3) (hij : i < j) :
      (1 - u i) * (1 - u j) = (1 - v i) * (1 - v j) := by
    have hapos : 0 < leafAmplitude (p i) (rho i) (p j) (rho j) :=
      mul_pos (mul_pos (hp i).1 (hp j).1) (mul_pos (hrho i).1 (hrho j).1)
    have hdnonneg : 0 ≤ leafSharedGap (p i) (u i) (p j) (u j) :=
      mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr (hp j).2))
        (mul_nonneg (sub_nonneg.mpr (le_of_lt (hu i).2))
          (sub_nonneg.mpr (le_of_lt (hu j).2)))
    have hpoly := ne_of_gt (gap_polynomial_positive n _ hdnonneg)
    have ht := htwo i j hij
    rw [two_leaf_exact_two, two_leaf_exact_two, ← ha i j hij, ← hd i j] at ht
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hapos))
    apply mul_right_cancel₀ hpoly
    exact ht
  have huall : ∀ i : Fin 3, u i = v i := by
    have hu₀ := sub_pos.mpr (hu (0 : Fin 3)).2
    have hu₁ := sub_pos.mpr (hu (1 : Fin 3)).2
    have hu₂ := sub_pos.mpr (hu (2 : Fin 3)).2
    have hv₀ := sub_pos.mpr (hv (0 : Fin 3)).2
    have hv₁ := sub_pos.mpr (hv (1 : Fin 3)).2
    have hv₂ := sub_pos.mpr (hv (2 : Fin 3)).2
    have ht := positive_triple_products_injective
      (1 - u 0) (1 - u 1) (1 - u 2) (1 - v 0) (1 - v 1) (1 - v 2)
      hu₀ hu₁ hu₂ hv₀ hv₁ hv₂
      (hh 0 1 (by decide)) (hh 0 2 (by decide)) (hh 1 2 (by decide))
    intro i
    fin_cases i
    · change u 0=v 0
      have he := ht.1
      linarith
    · change u 1=v 1
      have he := ht.2.1
      linarith
    · change u 2=v 2
      have he := ht.2.2
      linarith
  have hpall : ∀ i : Fin 3, p i = q i := by
    intro i
    have hi := hs i
    unfold lengthRatio at hi
    rw [huall i] at hi
    linarith
  have hr (i j : Fin 3) (hij : i < j) : rho i * rho j = sigma i * sigma j := by
    have he := ha i j hij
    unfold leafAmplitude at he
    rw [← hpall i, ← hpall j] at he
    exact mul_left_cancel₀ (ne_of_gt (mul_pos (hp i).1 (hp j).1)) he
  have hrall : ∀ i : Fin 3, rho i = sigma i := by
    have ht := positive_triple_products_injective
      (rho 0) (rho 1) (rho 2) (sigma 0) (sigma 1) (sigma 2)
      (hrho 0).1 (hrho 1).1 (hrho 2).1 (hsigma 0).1 (hsigma 1).1 (hsigma 2).1
      (hr 0 1 (by decide)) (hr 0 2 (by decide)) (hr 1 2 (by decide))
    intro i
    fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  exact ⟨hpall, hrall, huall⟩

end

end IndelMoments
