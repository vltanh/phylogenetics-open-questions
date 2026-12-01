module
public import IndelMoments.LengthVariance
public import IndelMoments.TwoLeaf

@[expose] public section

namespace IndelMoments

noncomputable section

/-- The two branch-length moments identify precisely the unordered survival /
insertion pair. No generic-position assumption is needed. -/
theorem length_moments_unordered_iff {p u q v : ℝ} :
    (lengthRatio p u = lengthRatio q v ∧
      lengthVarianceRatio p u = lengthVarianceRatio q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  unfold lengthRatio lengthVarianceRatio
  constructor
  · rintro ⟨hs, hv⟩
    have hs2 := congrArg (fun x : ℝ => x ^ 2) hs
    have hprod : p * u = q * v := by nlinarith
    have hq := congrArg (fun x : ℝ => q * x) hs
    have hroot : (q - p) * (q - u) = 0 := by nlinarith [hq]
    rcases mul_eq_zero.mp hroot with h | h
    · left
      exact ⟨sub_eq_zero.mp h, by linarith⟩
    · right
      exact ⟨sub_eq_zero.mp h, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · constructor <;> ring

theorem length_observations_unordered_iff (m : ℕ) (hm : 0 < m)
    (p u q v : ℝ) :
    (fullLengthMoment m p u = fullLengthMoment m q v ∧
      fullLengthVariance m p u = fullLengthVariance m q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [exact_length_moment, exact_length_moment,
    exact_length_variance, exact_length_variance]
  constructor
  · rintro ⟨hs, hv⟩
    exact length_moments_unordered_iff.mp
      ⟨mul_left_cancel₀ hm0 hs, mul_left_cancel₀ hm0 hv⟩
  · intro h
    rcases length_moments_unordered_iff.mpr h with ⟨hs, hv⟩
    exact ⟨congrArg (fun x : ℝ => (m : ℝ) * x) hs,
      congrArg (fun x : ℝ => (m : ℝ) * x) hv⟩

theorem branch_gap_from_lengths (p u : ℝ) :
    (1 - p) * (1 - u) = 1 - lengthRatio p u +
      ((lengthRatio p u) ^ 2 - lengthRatio p u + lengthVarianceRatio p u) / 2 := by
  unfold lengthRatio lengthVarianceRatio
  ring

theorem shared_gap_determined {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂) :
    leafSharedGap p₁ u₁ p₂ u₂ = leafSharedGap q₁ v₁ q₂ v₂ := by
  have h₁ : (1 - p₁) * (1 - u₁) = (1 - q₁) * (1 - v₁) := by
    rw [branch_gap_from_lengths, branch_gap_from_lengths, hs₁, hv₁]
  have h₂ : (1 - p₂) * (1 - u₂) = (1 - q₂) * (1 - v₂) := by
    rw [branch_gap_from_lengths, branch_gap_from_lengths, hs₂, hv₂]
  calc
    leafSharedGap p₁ u₁ p₂ u₂ =
        ((1 - p₁) * (1 - u₁)) * ((1 - p₂) * (1 - u₂)) := by
      unfold leafSharedGap leafNoInsertion
      ring
    _ = ((1 - q₁) * (1 - v₁)) * ((1 - q₂) * (1 - v₂)) := by rw [h₁, h₂]
    _ = leafSharedGap q₁ v₁ q₂ v₂ := by
      unfold leafSharedGap leafNoInsertion
      ring

/-- Equality of actual paired count moments identifies the insertion-product
and correlation-weighted survival-product once branch length moments are known. -/
theorem leaf_observation_invariants (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂)
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂)
    (hc₁ : leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂)
    (hc₂ : leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) :
    leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂ := by
  have hm0 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [two_leaf_exact_one, two_leaf_exact_one] at hc₁
  have hA := mul_left_cancel₀ hm0 hc₁
  have hD := shared_gap_determined hs₁ hv₁ hs₂ hv₂
  have hG : gapPolynomial (n + 2) (leafSharedGap p₁ u₁ p₂ u₂) ≠ 0 :=
    (gap_polynomial_positive n _ hd).ne'
  rw [two_leaf_exact_two, two_leaf_exact_two, ← hA, ← hD] at hc₂
  have hAG := mul_right_cancel₀ hG hc₂
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 ha) hAG, hA⟩

/-- Complete four-label characterization for the six selected population
statistics. Individual branch substitution correlations remain constrained only
through their product; this is not a finite fiber for all six parameters. Formal part of `thm:fiber`. -/
theorem leaf_observation_equivalence (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂) :
    (lengthRatio p₁ u₁ = lengthRatio q₁ v₁ ∧
      lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁ ∧
      lengthRatio p₂ u₂ = lengthRatio q₂ v₂ ∧
      lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂ ∧
      leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂ ∧
      leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) ↔
    (((q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁)) ∧
      ((q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂)) ∧
      leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂) := by
  constructor
  · rintro ⟨hs₁, hv₁, hs₂, hv₂, hc₁, hc₂⟩
    exact ⟨length_moments_unordered_iff.mp ⟨hs₁, hv₁⟩,
      length_moments_unordered_iff.mp ⟨hs₂, hv₂⟩,
      leaf_observation_invariants n ha hd hs₁ hv₁ hs₂ hv₂ hc₁ hc₂⟩
  · rintro ⟨h₁, h₂, hH, hA⟩
    rcases length_moments_unordered_iff.mpr h₁ with ⟨hs₁, hv₁⟩
    rcases length_moments_unordered_iff.mpr h₂ with ⟨hs₂, hv₂⟩
    have hD := shared_gap_determined hs₁ hv₁ hs₂ hv₂
    refine ⟨hs₁, hv₁, hs₂, hv₂, ?_, ?_⟩
    · rw [two_leaf_exact_one, two_leaf_exact_one, hA]
    · rw [two_leaf_exact_two, two_leaf_exact_two, hA, hH, hD]

/-- Away from certain insertion, a distinct label alternative must swap both
branches, and it exists algebraically precisely on the equality H=K.
The four-label theorem above also covers the excluded boundary cases. Formal part of `thm:fiber`. -/
theorem nonboundary_label_classification {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ≠ 1)
    (h₁ : (q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁))
    (h₂ : (q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂))
    (hH : leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂) :
    (q₁ = p₁ ∧ v₁ = u₁ ∧ q₂ = p₂ ∧ v₂ = u₂) ∨
      (q₁ = u₁ ∧ v₁ = p₁ ∧ q₂ = u₂ ∧ v₂ = p₂ ∧
        leafNoInsertion u₁ u₂ = (1 - p₁) * (1 - p₂)) := by
  have hc₁ : 1 - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu₁)
  have hc₂ : 1 - u₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu₂)
  unfold leafNoInsertion at hH
  rcases h₁ with ⟨hq1,hv1⟩ | ⟨hq1,hv1⟩ <;>
    rcases h₂ with ⟨hq2,hv2⟩ | ⟨hq2,hv2⟩
  all_goals subst q₁; subst v₁; subst q₂; subst v₂
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · have he : u₂ = p₂ := by
      have he := mul_left_cancel₀ hc₁ hH
      linarith
    exact Or.inl ⟨rfl, rfl, he, he.symm⟩
  · have he : u₁ = p₁ := by
      have he := mul_right_cancel₀ hc₂ hH
      linarith
    exact Or.inl ⟨he, he.symm, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl, rfl, hH⟩

theorem correlation_product_recovered (p₁ rho₁ p₂ rho₂ : ℝ)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    leafAmplitude p₁ rho₁ p₂ rho₂ / (p₁ * p₂) = rho₁ * rho₂ := by
  unfold leafAmplitude
  field_simp [hp₁, hp₂] <;> ring

theorem positive_correlation_factorization (r : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b = r) ↔
      0 < r ∧ r ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, ha₁, hb, hb₁, rfl⟩
    refine ⟨mul_pos ha hb, ?_⟩
    calc
      a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha₁ (le_of_lt hb)
      _ ≤ 1 := by simpa using hb₁
  · rintro ⟨hr, hr₁⟩
    exact ⟨1, r, by norm_num, le_rfl, hr, hr₁, one_mul r⟩

/-- A concrete, fully positive pair of indel labelings has identical selected
observations at every ancestral length but different substitution products. Formal part of `prop:collision`. -/
theorem two_leaf_observational_collision (m : ℕ) :
    fullLengthMoment m (4 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (4 / 5) ∧
    fullLengthVariance m (4 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (4 / 5) ∧
    fullLengthMoment m (1 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (1 / 5) ∧
    fullLengthVariance m (1 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (1 / 5) ∧
    leafOneMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafOneMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    leafTwoMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafTwoMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    (1 : ℝ) * 1 ≠ 1 * (4 / 9) := by
  norm_num [exact_length_moment, exact_length_variance, two_leaf_exact_one,
    two_leaf_exact_two, lengthRatio, lengthVarianceRatio, leafAmplitude,
    leafNoInsertion, leafSharedGap]

end

end IndelMoments
