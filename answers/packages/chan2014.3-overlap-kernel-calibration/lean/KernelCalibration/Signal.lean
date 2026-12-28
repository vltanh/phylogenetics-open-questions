import KernelCalibration.Calibration

namespace KernelCalibration
open scoped BigOperators

theorem constant_iff_fourier {n : ℕ} (f : Word n → ℝ) :
    (∃ c : ℝ, ∀ x, f x = c) ↔
      (∀ a : Word n, a ≠ zeroWord n → coefficient f a = 0) := by
  constructor
  · rintro ⟨c, hc⟩ a ha
    have hf : f = fun x => c * character (zeroWord n) x := by
      funext x
      simp [hc]
    rw [hf, coefficient_mul, coefficient_character]
    simp [Ne.symm ha]
  · intro h
    refine ⟨coefficient f (zeroWord n), ?_⟩
    intro x
    rw [← fourier_inversion f x]
    rw [Finset.sum_eq_single (zeroWord n)]
    · simp
    · intro a _ ha
      simp [h a ha]
    · simp

theorem vector_constant_iff_energy {n d : ℕ} (f : Word n → Fin d → ℝ) :
    (∃ c : Fin d → ℝ, ∀ x z, f x z = c z) ↔
      (∀ a : Word n, a ≠ zeroWord n → energy f a = 0) := by
  constructor
  · rintro ⟨c, hc⟩ a ha
    unfold energy
    apply Finset.sum_eq_zero
    intro z _
    have hz := (constant_iff_fourier (fun x => f x z)).mp ⟨c z, fun x => hc x z⟩ a ha
    simp [hz]
  · intro h
    have hc (z : Fin d) : ∀ a : Word n, a ≠ zeroWord n →
        coefficient (fun x => f x z) a = 0 := by
      intro a ha
      have hh := h a ha
      unfold energy at hh
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg
        (coefficient (fun x => f x z) a))).mp hh z (Finset.mem_univ z)
      exact sq_eq_zero_iff.mp hz
    choose c hc using fun z => (constant_iff_fourier (fun x => f x z)).mpr (hc z)
    exact ⟨c, fun x z => hc z x⟩

private theorem positive_power_strict (r : ℕ) (hr : 0 < r) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hrs : ρ < σ) : ρ^r < σ^r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [pow_succ, pow_succ]
  have hp := pow_le_pow_left₀ hρ (le_of_lt hrs) s
  calc
    ρ^s * ρ ≤ σ^s * ρ := mul_le_mul_of_nonneg_right hp hρ
    _ < σ^s * σ := mul_lt_mul_of_pos_left hrs (pow_pos (lt_of_le_of_lt hρ hrs) s)

theorem feature_moment_strict {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ¬ ∃ c : Fin d → ℝ, ∀ x z, f x z = c z)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    expectedDistance σ f < expectedDistance ρ f := by
  have hx : ∃ a : Word n, a ≠ zeroWord n ∧ energy f a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf ((vector_constant_iff_energy f).mpr h)
  obtain ⟨b, hb, he⟩ := hx
  have hbpos : 0 < energy f b := lt_of_le_of_ne (energy_nonnegative f b) (Ne.symm he)
  have hd : 0 < degree b := by
    have := (degree_zero_iff b).not.mpr hb
    omega
  rw [expected_distance_formula, expected_distance_formula]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Finset.sum_lt_sum
  · intro a _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_left₀ hρ (le_of_lt hrs) _) _) (energy_nonnegative f a)
  · refine ⟨b, Finset.mem_univ b, ?_⟩
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (positive_power_strict _ hd hρ hrs) _) hbpos

theorem constant_feature_zero {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ∃ c : Fin d → ℝ, ∀ x z, f x z = c z) (ρ : ℝ) :
    expectedDistance ρ f = 0 := by
  obtain ⟨c, hc⟩ := hf
  simp [expectedDistance, hc, average]

end KernelCalibration
