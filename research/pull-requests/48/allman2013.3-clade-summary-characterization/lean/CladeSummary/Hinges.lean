import CladeSummary.Characterization

namespace CladeSummary

noncomputable section

theorem hinge_zero (r k : ℕ) (h : k ≤ r + 1) : hinge r k = 0 := by
  simp [hinge, Nat.sub_eq_zero_of_le h]

theorem hinge_linear (r k : ℕ) (h : r + 1 ≤ k) :
    hinge r k = (k : ℝ) - r - 1 := by
  simp only [hinge, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  ring

/-- The hinge basis is dual to the actual-tree second-difference witnesses. -/
theorem hinge_curvature (r d : ℕ) :
    curvature (hinge r) d = if d = r then 1 else 0 := by
  classical
  by_cases h : d = r
  · subst d
    rw [curvature, hinge_zero r r (by omega), hinge_zero r (r + 1) (by omega),
      hinge_linear r (r + 2) (by omega)]
    simp <;> ring
  · by_cases hlt : d < r
    · rw [curvature, hinge_zero r d (by omega), hinge_zero r (d + 1) (by omega),
        hinge_zero r (d + 2) (by omega)]
      simp [h]
    · rw [curvature, hinge_linear r d (by omega), hinge_linear r (d + 1) (by omega),
        hinge_linear r (d + 2) (by omega)]
      simp [h] <;> ring

theorem curvature_add (f g : ℕ → ℝ) (d : ℕ) :
    curvature (fun k => f k + g k) d = curvature f d + curvature g d := by
  unfold curvature
  ring

theorem curvature_mul (c : ℝ) (f : ℕ → ℝ) (d : ℕ) :
    curvature (fun k => c * f k) d = c * curvature f d := by
  unfold curvature
  ring

theorem curvature_affine (A B : ℝ) (d : ℕ) :
    curvature (fun k => A + B * k) d = 0 := by
  unfold curvature
  push_cast
  ring

theorem curvature_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (d : ℕ) :
    curvature (fun k => ∑ r ∈ s, f r k) d = ∑ r ∈ s, curvature (f r) d := by
  unfold curvature
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem reconstructed_curvature (n : ℕ) (a : ℕ → ℝ) (d : ℕ)
    (hd : d < n - 3) : curvature (reconstructed n a) d = curvature a d := by
  classical
  change curvature (fun k => (a 0 + (a 1 - a 0) * k) +
    ∑ r ∈ Finset.range (n - 3), curvature a r * hinge r k) d = curvature a d
  rw [curvature_add, curvature_affine, zero_add, curvature_sum]
  simp_rw [curvature_mul, hinge_curvature]
  simp [mul_ite, hd, eq_comm]

/-- Discrete linear-spline expansion at every possible MRCA depth. -/
theorem hinge_expansion (n : ℕ) (a : ℕ → ℝ) (k : ℕ) (hk : k + 2 ≤ n) :
    reconstructed n a k = a k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => simp [reconstructed, hinge]
      | succ k =>
          cases k with
          | zero => simp [reconstructed, hinge] <;> ring
          | succ d =>
              have h0 := ih d (by omega) (by omega)
              have h1 := ih (d + 1) (by omega) (by omega)
              have h2 := reconstructed_curvature n a d (by omega)
              unfold curvature at h2
              simp only [Nat.succ_eq_add_one] at *
              linarith

/-- Marginal clades and n-3 hinge moments recover every generalized STAR scheme. -/
theorem augmented_distance_formula (n : ℕ) (a : ℕ → ℝ)
    (μ : Law) (hμ : IsLaw μ) (hc : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    starDistance a μ i j = 2 * (a 0 + (a 1 - a 0) *
      (sharedSummary n μ i j - 1) +
        ∑ d ∈ Finset.range (n - 3), curvature a d * hingeMoment μ i j d) := by
  have h : depthMean μ i j a =
      a 0 + (a 1 - a 0) * depthMean μ i j (fun k => (k : ℝ)) +
        ∑ d ∈ Finset.range (n - 3), curvature a d * hingeMoment μ i j d := by
    calc
      depthMean μ i j a = mean μ (fun T => reconstructed n a (T.mrcaDepth i j)) := by
        unfold depthMean mean
        apply Finset.sum_congr rfl
        intro k _
        rw [hinge_expansion n a _ (complete_depth_bound n μ hc i j hi hj hij k)]
      _ = a 0 + (a 1 - a 0) * depthMean μ i j (fun k => (k : ℝ)) +
          ∑ d ∈ Finset.range (n - 3), curvature a d * hingeMoment μ i j d := by
        unfold reconstructed
        rw [mean_add, mean_add, mean_const μ hμ, mean_mul, mean_finset_sum]
        simp_rw [mean_mul]
        rfl
  rw [starDistance, h, expected_depth n μ hμ hc i j hi hj hij]

theorem witness_hinge_gap (d r j : ℕ) :
    hingeMoment (positiveLaw d r) 0 1 j - hingeMoment (negativeLaw d r) 0 1 j =
      (if d = j then 1 else 0 : ℝ) / 3 := by
  unfold hingeMoment
  rw [witness_depth_gap, hinge_curvature]

/-- Each proposed extra coordinate is indispensable even if all the other
hinge moments and every marginal clade probability are supplied. -/
theorem hinge_coordinate_indispensable (n d : ℕ) (hd : d + 4 ≤ n) :
    ∃ μ ν : Law, IsLaw μ ∧ IsLaw ν ∧ Complete n μ ∧ Complete n ν ∧
      (∀ C, cladeProbability μ C = cladeProbability ν C) ∧
      (∀ j : ℕ, j ≠ d → hingeMoment μ 0 1 j = hingeMoment ν 0 1 j) ∧
      hingeMoment μ 0 1 d - hingeMoment ν 0 1 d = 1 / 3 := by
  let r := n - (d + 4)
  have hn : d + r + 4 = n := by dsimp [r]; omega
  refine ⟨positiveLaw d r, negativeLaw d r, uniformThree_law _, uniformThree_law _,
    ?_, ?_, witness_same_clades d r, ?_, ?_⟩
  · rw [← hn]; exact positive_complete d r
  · rw [← hn]; exact negative_complete d r
  · intro j hj
    have h := witness_hinge_gap d r j
    have hdj : d ≠ j := Ne.symm hj
    simp only [if_neg hdj, zero_div] at h
    linarith
  · simpa using witness_hinge_gap d r d

end

end CladeSummary
