import PrincipalLikelihood.Defs

noncomputable section
namespace PrincipalLikelihood

/-- A point's signed projection really is the difference of the two ray coordinates. -/
theorem signed_coordinate_difference {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate j h i r =
      (if i = j then r else 0) - (if i = h then r else 0) := by
  by_cases hj : i = j
  · subst i
    simp [signedCoordinate, hjk]
  · by_cases hh : i = h
    · subst i
      simp [signedCoordinate, hjk.symm]
    · simp [signedCoordinate, hj, hh]

theorem signed_coordinate_square {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate j h i r ^ 2 =
      (if i = j then r ^ 2 else 0) + (if i = h then r ^ 2 else 0) := by
  by_cases hj : i = j
  · subst i
    simp [signedCoordinate, hjk]
  · by_cases hh : i = h
    · subst i
      simp [signedCoordinate, hjk.symm]
    · simp [signedCoordinate, hj, hh]

theorem residual_pythagorean {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    residualSq j h i r + signedCoordinate j h i r ^ 2 = r ^ 2 := by
  by_cases hj : i = j
  · subst i
    simp [residualSq, signedCoordinate]
  · by_cases hh : i = h
    · subst i
      simp [residualSq, signedCoordinate, hj]
    · simp [residualSq, signedCoordinate, hj, hh]

theorem energy_signed_expansion {k : ℕ} (j h i : Fin k)
    (hjk : j ≠ h) (r lam gam a : ℝ) :
    pointEnergy lam gam a j h i r =
      lam * r ^ 2 - (lam - gam) * signedCoordinate j h i r ^ 2 -
        2 * gam * a * signedCoordinate j h i r + gam * a ^ 2 := by
  unfold pointEnergy
  have hp := residual_pythagorean j h i hjk r
  linear_combination lam * hp

theorem sample_signed_sum {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (j h : Fin k) (hjk : j ≠ h) :
    (∑ t, signedCoordinate j h (I t) (R t)) = firstMoment I R j - firstMoment I R h := by
  unfold firstMoment
  simp_rw [signed_coordinate_difference j h _ hjk]
  rw [Finset.sum_sub_distrib]

theorem sample_signed_square {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (j h : Fin k) (hjk : j ≠ h) :
    (∑ t, signedCoordinate j h (I t) (R t) ^ 2) =
      secondMoment I R j + secondMoment I R h := by
  unfold secondMoment
  simp_rw [signed_coordinate_square j h _ hjk]
  rw [Finset.sum_add_distrib]

theorem sample_energy_expansion {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a : ℝ) (j h : Fin k) (hjk : j ≠ h) :
    sampleEnergy I R lam gam a j h =
      lam * totalSecond R - (lam - gam) * (secondMoment I R j + secondMoment I R h) -
        2 * gam * a * (firstMoment I R j - firstMoment I R h) + (n : ℝ) * gam * a ^ 2 := by
  unfold sampleEnergy totalSecond
  simp_rw [energy_signed_expansion j h _ hjk]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sample_signed_sum I R j h hjk, sample_signed_square I R j h hjk]
  simp
  ring

/-- This is the actual cancellation between the sample energy and the normalizer. -/
theorem exact_reduced_likelihood {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a partitionLog : ℝ) (j h : Fin k) (hjk : j ≠ h) :
    -sampleEnergy I R lam gam a j h -
      (n : ℝ) * (-gam * a ^ 2 + partitionLog) =
      reducedLogLikelihood I R lam gam a partitionLog j h := by
  rw [sample_energy_expansion I R lam gam a j h hjk]
  unfold reducedLogLikelihood
  ring

theorem origin_anchored_pair_score (Sj Sh total logM lam gam : ℝ) (n : ℕ) :
    -lam * total + (lam - gam) * (Sj + Sh) + 2 * gam * 0 * 0 - (n : ℝ) * logM =
      -lam * total - (n : ℝ) * logM + (lam - gam) * (Sj + Sh) := by
  ring

theorem origin_pair_order (Sj Sh Si St lam gam : ℝ)
    (hgam : gam < lam) (h : Si + St ≤ Sj + Sh) :
    (lam - gam) * (Si + St) ≤ (lam - gam) * (Sj + Sh) := by
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hgam.le)

theorem signed_orientation_swap {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate h j i r = -signedCoordinate j h i r := by
  by_cases hj : i = j
  · subst i
    simp [signedCoordinate, hjk, Ne.symm hjk]
  · by_cases hh : i = h
    · subst i
      simp [signedCoordinate, hj, hjk]
    · simp [signedCoordinate, hj, hh]

theorem energy_orientation_swap {k : ℕ} (j h i : Fin k)
    (hjk : j ≠ h) (r lam gam a : ℝ) :
    pointEnergy lam gam (-a) h j i r = pointEnergy lam gam a j h i r := by
  have hr : residualSq h j i r = residualSq j h i r := by
    simp [residualSq, or_comm]
  rw [pointEnergy, pointEnergy, hr, signed_orientation_swap j h i hjk]
  ring

end PrincipalLikelihood
end
