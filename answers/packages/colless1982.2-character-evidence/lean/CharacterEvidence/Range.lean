module

public import CharacterEvidence.Endpoints

public section

open scoped BigOperators

namespace CharacterEvidence

/-- Complete copying and independent characters attain the unrestricted ratio endpoints. -/
theorem copy_range (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (hb : 0 < b)
    (hba : b < a) (_ha : a < 1) :
    {t | ∃ w : Profile m → ℝ, ProfileLaw w ∧
      t = likelihood w a / likelihood w b} = Set.Icc (a / b) ((a / b)^m) := by
  have hr : 1 ≤ a/b := (le_div_iff₀ hb).mpr (by linarith)
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hd := likelihood_pos w hw b hb
    have hpow (x : Profile m) :
        a / b ≤ a ^ blockCount x / b ^ blockCount x ∧
          a ^ blockCount x / b ^ blockCount x ≤ (a / b) ^ m := by
      obtain ⟨h₁, h₂⟩ := block_count_bounds (by omega) x
      rw [← div_pow]
      exact ⟨by simpa only [pow_one] using pow_le_pow_right₀ hr h₁, pow_le_pow_right₀ hr h₂⟩
    refine ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩
    · unfold likelihood
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have h := (le_div_iff₀ (pow_pos hb (blockCount x))).mp (hpow x).1
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (hw.1 x)
    · unfold likelihood
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      have h := (div_le_iff₀ (pow_pos hb (blockCount x))).mp (hpow x).2
      rw [mul_left_comm (a := (a/b)^m)]
      exact mul_le_mul_of_nonneg_left h (hw.1 x)
  · intro ht
    obtain ⟨x, hx, _⟩ := (block_profile_bounds m 1 hm le_rfl (by omega)).2.2
    obtain ⟨y, hy, _⟩ := (block_profile_bounds m m hm (by omega) le_rfl).2.2
    let L (p s : ℝ) := (1 - s) * p + s * p^m
    let f (s : ℝ) := L a s / L b s
    have hcont : ContinuousOn f (Set.Icc 0 1) := by
      have hc (p : ℝ) : Continuous (L p) := by fun_prop
      exact (hc a).continuousOn.div (hc b).continuousOn fun s hs => by
        have hpos := likelihood_pos (mixProfiles x y s)
          (mix_profiles_law x y s hs.1 hs.2) b hb
        rw [mix_profiles_likelihood, hx, hy, pow_one] at hpos
        exact hpos.ne'
    have ht' : t ∈ Set.Icc (f 0) (f 1) := by
      simpa [f, L, div_pow] using ht
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hcont ht'
    refine ⟨mixProfiles x y s, mix_profiles_law x y s hs.1 hs.2, ?_⟩
    rw [← hfs, mix_profiles_likelihood, mix_profiles_likelihood, hx, hy, pow_one, pow_one]

end CharacterEvidence
