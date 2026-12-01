import PopulationPhase.Boundary

noncomputable section

namespace PopulationPhase

lemma witness_exponential_bounds :
    Real.exp (-(199 / 25 : ℝ)) < 7 / 20000 ∧
    Real.exp (-(402 / 25 : ℝ)) < 11 / 100000000 ∧
    8 / 25000 < Real.exp (-(201 / 25 : ℝ)) := by
  have hlo : (1957 / 720 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h8 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1957 / 720 by norm_num) hlo 8
  have h16 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1957 / 720 by norm_num) hlo 16
  have h8u := pow_le_pow_left₀ (Real.exp_pos 1).le hhi 8
  have hm : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
    convert Real.one_sub_le_exp_neg (1 / 25 : ℝ) using 1 <;> norm_num
  have hp : Real.exp (1 / 25 : ℝ) ≤ 25 / 24 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 25 by norm_num) (show (1 / 25 : ℝ) < 1 by norm_num) using 1 <;> norm_num
  have hpp : (27 / 25 : ℝ) ≤ Real.exp (2 / 25 : ℝ) := by
    convert Real.add_one_le_exp (2 / 25 : ℝ) using 1 <;> norm_num
  have e199 : Real.exp (199 / 25 : ℝ) =
      Real.exp 1 ^ 8 * Real.exp (-(1 / 25 : ℝ)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    norm_num
  have e402 : Real.exp (402 / 25 : ℝ) =
      Real.exp 1 ^ 16 * Real.exp (2 / 25 : ℝ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    norm_num
  have e201 : Real.exp (201 / 25 : ℝ) =
      Real.exp 1 ^ 8 * Real.exp (1 / 25 : ℝ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    norm_num
  have b199 : (20000 / 7 : ℝ) < Real.exp (199 / 25 : ℝ) := by
    rw [e199]
    have h := mul_le_mul h8 hm (by norm_num) (by positivity)
    have hrat : (20000 / 7 : ℝ) < (1957 / 720 : ℝ) ^ 8 * (24 / 25) := by norm_num
    linarith
  have b402 : (100000000 / 11 : ℝ) < Real.exp (402 / 25 : ℝ) := by
    rw [e402]
    have h := mul_le_mul h16 hpp (by norm_num) (by positivity)
    have hrat : (100000000 / 11 : ℝ) < (1957 / 720 : ℝ) ^ 16 * (27 / 25) := by norm_num
    linarith
  have b201 : Real.exp (201 / 25 : ℝ) < 3125 := by
    rw [e201]
    have h := mul_le_mul h8u hp (Real.exp_pos _).le (by positivity)
    have hrat : (68 / 25 : ℝ) ^ 8 * (25 / 24) < 3125 := by norm_num
    linarith
  have mul199 : Real.exp (199 / 25 : ℝ) * Real.exp (-(199 / 25 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have mul402 : Real.exp (402 / 25 : ℝ) * Real.exp (-(402 / 25 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have mul201 : Real.exp (201 / 25 : ℝ) * Real.exp (-(201 / 25 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have p199 := mul_lt_mul_of_pos_right b199 (Real.exp_pos (-(199 / 25 : ℝ)))
  have p402 := mul_lt_mul_of_pos_right b402 (Real.exp_pos (-(402 / 25 : ℝ)))
  have p201 := mul_lt_mul_of_pos_right b201 (Real.exp_pos (-(201 / 25 : ℝ)))
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- A finite interior winning point on the side where STEAC eventually loses. -/
theorem interior_winning_witness :
    pluralityExponent (201 / 100) 8 < steacExponent (201 / 100) 8 := by
  have he := witness_exponential_bounds
  have hz : Tilt (199 / 200 : ℝ) := by norm_num [Tilt]
  have hq : survival (201 / 100 : ℝ) 8 = Real.exp (-(402 / 25 : ℝ)) := by
    norm_num [survival]
  have hv : Real.exp (-(199 / 200 : ℝ) * 8) = Real.exp (-(199 / 25 : ℝ)) := by norm_num
  have hy : Real.exp (-(201 / 100 : ℝ) * 8 / 2) = Real.exp (-(201 / 25 : ℝ)) := by norm_num
  have ha0 : (0 : ℝ) ≤ (201 / 100) / ((1 + 199 / 200) * (201 / 100 - 199 / 200)) := by norm_num
  have ha1 : (201 / 100 : ℝ) / ((1 + 199 / 200) * (201 / 100 - 199 / 200)) ≤ 1 := by norm_num
  have hb : rootCoefficient (199 / 200 : ℝ) ≤ 68 := by norm_num [rootCoefficient]
  have hm : mgf (201 / 100) 8 (199 / 200) < 9 / 25000 := by
    rw [mgf_split (by norm_num), hq, hv]
    have haq := mul_nonneg ha0 (Real.exp_pos (-(402 / 25 : ℝ))).le
    have hav := mul_le_mul_of_nonneg_right ha1 (Real.exp_pos (-(199 / 25 : ℝ))).le
    have hbq := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(402 / 25 : ℝ))).le
    nlinarith [he.1, he.2.1]
  have hr : 9 / 25000 < plurality (survival (201 / 100) 8) := by
    have hs := half_survival_sq (201 / 100 : ℝ) 8
    rw [hy] at hs
    have hsmall : survival (201 / 100 : ℝ) 8 ≤ 1 / 16 := by rw [hq]; linarith [he.2.1]
    have h := plurality_boundary_lower (survival_pos (201 / 100) 8).le
      hsmall (Real.exp_pos (-(201 / 25 : ℝ))).le hs
    linarith [he.2.2]
  apply coefficient_order_exponent (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (coefficient_le (by norm_num) (by norm_num) hz) (lt_trans hm hr)

theorem fixed_population_ranking_reversal :
    pluralityExponent (201 / 100) 8 < steacExponent (201 / 100) 8 ∧
      ∃ H : ℝ, 8 < H ∧ ∀ x : ℝ, H ≤ x →
        steacExponent (201 / 100) x < pluralityExponent (201 / 100) x := by
  refine ⟨interior_winning_witness, max 9 (highHorizon (201 / 100)), ?_, ?_⟩
  · have h : 9 ≤ max 9 (highHorizon (201 / 100)) := le_max_left _ _
    linarith
  · intro x hx
    exact high_rate_phase (by norm_num)
      (le_trans (le_max_right _ _) hx)

end PopulationPhase
