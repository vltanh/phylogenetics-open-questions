module

public import WeightedMaxZ.Spectral

@[expose] public section

namespace WeightedMaxZ

open scoped BigOperators
noncomputable section

variable {I K A : Type*} [Fintype I] [Fintype K] [Fintype A]
  [DecidableEq A] [DecidableEq K]

theorem factor_antitone (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) : Antitone (factor w d) := by
  intro r s hrs
  unfold factor
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (hd i j)]

/-- Paper Lemma 3: any positive mass at a positive pair distance makes the
entire attenuation function strictly decreasing, for every pair of rates. -/
theorem factor_strictAnti (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j)
    (hsep : separatedSupport w d) : StrictAnti (factor w d) := by
  classical
  obtain ⟨i₀, j₀, hi, hj, hij⟩ := hsep
  intro r s hrs
  have hle : ∀ i j, w i * w j * Real.exp (-(s * d i j)) ≤
      w i * w j * Real.exp (-(r * d i j)) := by
    intro i j
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hrs)) (hd i j)]
  unfold factor
  apply Finset.sum_lt_sum
  · intro i _
    exact Finset.sum_le_sum (fun j _ => hle i j)
  · refine ⟨i₀, Finset.mem_univ _, ?_⟩
    apply Finset.sum_lt_sum
    · intro j _
      exact hle i₀ j
    · refine ⟨j₀, Finset.mem_univ _, ?_⟩
      apply mul_lt_mul_of_pos_left _ (mul_pos hi hj)
      apply Real.exp_lt_exp.mpr
      nlinarith [mul_pos (sub_pos.mpr hrs) hij]

theorem separated_of_not_clone (w : I → ℝ) (d : I → I → ℝ)
    (hd : ∀ i j, 0 ≤ d i j) (h : ¬cloneSupport w d) : separatedSupport w d := by
  classical
  unfold cloneSupport at h
  push_neg at h
  obtain ⟨i, j, hi, hj, hij⟩ := h
  exact ⟨i, j, hi, hj, lt_of_le_of_ne (hd i j) (Ne.symm hij)⟩

/-- If every positively weighted pair is an exact clone, the weighted profile
has the variance of one observation when its weights sum to one. -/
theorem factor_clones (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : cloneSupport w d) (r : ℝ) :
    factor w d r = (∑ i, w i) ^ 2 := by
  classical
  unfold factor
  calc
    _ = ∑ i, ∑ j, w i * w j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : w i = 0
      · simp [hi]
      by_cases hj : w j = 0
      · simp [hj]
      have hdist := hc i j (lt_of_le_of_ne (hw i) (Ne.symm hi))
        (lt_of_le_of_ne (hw j) (Ne.symm hj))
      simp [hdist]
    _ = _ := by simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]

/-- Paper Theorem 4: exact all-direction characterization, including clone
degeneracy. Nonnegative weights are essential; no clock or equal-weight
assumption is made. -/
theorem scalar_calibration_iff [Nonempty K] (B : SpectralBasis A K)
    (rate : K → ℝ) (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) :
    (∃ γ : ℝ, ∀ f : A → ℝ,
      rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
    ((∀ k l, rate k = rate l) ∨ cloneSupport w d) := by
  classical
  constructor
  · rintro ⟨γ, hγ⟩
    by_cases hc : cloneSupport w d
    · exact Or.inr hc
    · left
      have hs := factor_strictAnti w d hw hd (separated_of_not_clone w d hd hc)
      have hf := (scalar_at_iff B rate w d γ).mp hγ
      intro k l
      exact hs.injective ((hf k).trans (hf l).symm)
  · rintro (hr | hc)
    · let k₀ : K := Classical.choice (inferInstance : Nonempty K)
      refine ⟨factor w d (rate k₀), (scalar_at_iff B rate w d _).mpr ?_⟩
      intro k
      rw [hr k k₀]
    · refine ⟨(∑ i, w i) ^ 2, (scalar_at_iff B rate w d _).mpr ?_⟩
      intro k
      exact factor_clones w d hw hc (rate k)

theorem modal_envelope (F c : K → ℝ) (lower upper : ℝ)
    (hl : ∀ k, lower ≤ F k) (hu : ∀ k, F k ≤ upper) :
    lower * baseVariance c ≤ modalVariance F c ∧
    modalVariance F c ≤ upper * baseVariance c := by
  unfold baseVariance modalVariance
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    nlinarith [mul_nonneg (sq_nonneg (c k)) (sub_nonneg.mpr (hl k))]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    nlinarith [mul_nonneg (sq_nonneg (c k)) (sub_nonneg.mpr (hu k))]

/-- Paper Theorem 5: sharp spectral bounds for every residue scoring row. -/
theorem raw_spectral_envelope (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i j, 0 ≤ d i j) (kmin kmax : K)
    (hmin : ∀ k, rate kmin ≤ rate k) (hmax : ∀ k, rate k ≤ rate kmax)
    (f : A → ℝ) :
    factor w d (rate kmax) * iidCovariance B f f ≤ rawCovariance B rate w d f f ∧
    rawCovariance B rate w d f f ≤ factor w d (rate kmin) * iidCovariance B f f := by
  rw [raw_variance_spectral, iid_variance_spectral]
  apply modal_envelope
  · intro k
    exact factor_antitone w d hw hd (hmax k)
  · intro k
    exact factor_antitone w d hw hd (hmin k)

/-- Positivity of the multiplier under any nonzero nonnegative weighting.
No pairwise-distance assumption is required for this finite-sum fact. -/
theorem factor_pos (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∃ i, 0 < w i) (r : ℝ) : 0 < factor w d r := by
  classical
  obtain ⟨i, hi⟩ := hi
  unfold factor
  apply Finset.sum_pos'
  · intro a _
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (mul_nonneg (hw a) (hw b)) (le_of_lt (Real.exp_pos _))
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro b _
      exact mul_nonneg (mul_nonneg (hw i) (hw b)) (le_of_lt (Real.exp_pos _))
    · exact ⟨i, Finset.mem_univ _, mul_pos (mul_pos hi hi) (Real.exp_pos _)⟩

end
end WeightedMaxZ
