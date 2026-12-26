import KernelCalibration.Windows

namespace KernelCalibration
open scoped BigOperators

theorem base_xor_zero_iff (a b : Base) : baseXor a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> norm_num [baseXor]

theorem degree_xor_hamming {k : ℕ} (a b : Word k) :
    degree (wordXor a b) = hamming a b := by
  simp [degree, hamming, wordXor, base_xor_zero_iff]

theorem ball_feature_is_mismatch {k : ℕ} (r : ℕ) (w z : Word k) :
    convolutionFeature (ball r) w z = if hamming w z ≤ r then 1 else 0 := by
  simp only [convolutionFeature, ball, degree_xor_hamming]

theorem base_xor_character (a x y : Base) :
    baseSign a (baseXor x y) = baseSign a x * baseSign a y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> norm_num [baseSign, baseXor]

theorem word_xor_character {k : ℕ} (a x y : Word k) :
    character a (wordXor x y) = character a x * character a y := by
  simp [character, wordXor, base_xor_character, Finset.prod_mul_distrib]

theorem convolution_feature_expansion {k : ℕ} (g : Word k → ℝ) (w z : Word k) :
    convolutionFeature g w z =
      ∑ a : Word k, coefficient g a * character a w * character a z := by
  unfold convolutionFeature
  rw [← fourier_inversion g (wordXor w z)]
  simp only [word_xor_character, mul_assoc]

theorem convolution_profile_expansion {L k : ℕ} (h : k ≤ L)
    (g : Word k → ℝ) (x : Word L) (z : Word k) :
    convolutionProfile h g x z = ∑ a : Word k,
      (coefficient g a * ∑ i : Fin (L - k + 1), character a (window h i x)) *
        character a z := by
  unfold convolutionProfile
  simp_rw [convolution_feature_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum, Finset.sum_mul]

theorem spectral_square {k : ℕ} (c : Word k → ℝ) :
    (∑ z : Word k, (∑ a : Word k, c a * character a z)^2) =
      mass k * ∑ a : Word k, (c a)^2 := by
  let f : Word k → ℝ := fun z => ∑ a : Word k, c a * character a z
  have hc (b : Word k) : coefficient f b = c b := by
    unfold f
    simp only [coefficient_sum, coefficient_mul, coefficient_character]
    simp
  have hp := parseval f f
  simp only [hc, ← pow_two] at hp
  unfold average at hp
  have hh := (div_eq_iff (mass_ne_zero k)).mp hp
  simpa [f, mul_comm] using hh

theorem convolution_distance_expansion {L k : ℕ} (h : k ≤ L)
    (g : Word k → ℝ) (x y : Word L) :
    convolutionDistance h g x y = mass k * ∑ a : Word k, (coefficient g a)^2 *
      ((∑ i : Fin (L - k + 1), character a (window h i x)) -
       (∑ i : Fin (L - k + 1), character a (window h i y)))^2 := by
  unfold convolutionDistance
  simp_rw [convolution_profile_expansion, ← Finset.sum_sub_distrib]
  have term (z : Word k) :
      (∑ a : Word k,
        ((coefficient g a * ∑ i : Fin (L - k + 1), character a (window h i x)) *
            character a z -
        (coefficient g a * ∑ i : Fin (L - k + 1), character a (window h i y)) *
            character a z)) =
      ∑ a : Word k,
        (coefficient g a * ((∑ i : Fin (L - k + 1), character a (window h i x)) -
          (∑ i : Fin (L - k + 1), character a (window h i y)))) * character a z := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [term]
  rw [spectral_square]
  simp only [mul_pow, Finset.sum_sub_distrib]

theorem convolution_moment_formula {L k : ℕ} (h : k ≤ L)
    (g : Word k → ℝ) (ρ : ℝ) :
    convolutionMoment h g ρ = 2 * (L - k + 1 : ℕ) * mass k *
      ∑ a : Word k, (coefficient g a)^2 * (1 - ρ ^ degree a) := by
  unfold convolutionMoment
  simp_rw [convolution_distance_expansion, Finset.mul_sum]
  conv_lhs => arg 1; ext x; rw [Finset.sum_comm]
  rw [average_sum]
  have step (a : Word k) :
      average (fun x => ∑ y : Word L, wordTransition ρ x y *
        (mass k * ((coefficient g a)^2 *
          ((∑ i : Fin (L - k + 1), character a (window h i x)) -
           (∑ i : Fin (L - k + 1), character a (window h i y)))^2))) =
        mass k * (coefficient g a)^2 *
          (2 * (L - k + 1 : ℕ) * (1 - ρ ^ degree a)) := by
    rw [← shifted_character_moment h a ρ]
    unfold scalarMoment average
    simp only [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [step]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem mismatch_moment_formula {L k : ℕ} (h : k ≤ L) (r : ℕ) (ρ : ℝ) :
    convolutionMoment h (ball r) ρ = 2 * (L - k + 1 : ℕ) / mass k *
      ∑ a : Word k, (ballEigenvalue r a)^2 * (1 - ρ ^ degree a) := by
  rw [convolution_moment_formula]
  simp only [coefficient, average, ballEigenvalue]
  simp_rw [div_pow, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp <;> ring

theorem full_ball_constant {k : ℕ} (w : Word k) : ball k w = 1 := by
  simp [ball, degree_le]

theorem full_radius_no_signal {L k : ℕ} (h : k ≤ L) (ρ : ℝ) :
    convolutionMoment h (ball k) ρ = 0 := by
  simp [convolutionMoment, convolutionDistance, convolutionProfile,
    convolutionFeature, full_ball_constant, average]

end KernelCalibration
