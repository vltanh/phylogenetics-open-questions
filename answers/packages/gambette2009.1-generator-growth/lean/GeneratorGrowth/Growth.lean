module

public import GeneratorGrowth.Lower
public import GeneratorGrowth.Sharpen

public section
noncomputable section

namespace GeneratorGrowth
open Real Filter Topology

theorem log_bounds (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ)*log k - k + log k / 2 + log (2*π) / 2 - log 8 ≤ log (g k) ∧
    log (g k) ≤ (k : ℝ)*log k + k * log 24 := by
  have lo := generator_lower k hk
  have hi : g k ≤ (24*k)^k := (by omega : g k ≤ 2*g k).trans (generator_ceiling k (by omega))
  have pos : 0 < g k := by
    have ht := (Nat.factorial_pos k).trans_le lo
    omega
  have kp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have gp : 0 < (g k : ℝ) := by exact_mod_cast pos
  have low := (Stirling.le_log_factorial_stirling (n := k) (by omega)).trans
    (log_le_log (by positivity) (by exact_mod_cast lo : (k.factorial : ℝ) ≤ 8*g k))
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) gp.ne'] at low
  have high := log_le_log gp (show (g k : ℝ) ≤ (24 * (k : ℝ))^k by exact_mod_cast hi)
  rw [Real.log_pow,Real.log_mul (by norm_num : (24 : ℝ) ≠ 0) kp.ne'] at high
  exact ⟨by linarith,by linarith⟩

theorem log_growth :
    Tendsto (fun k : ℕ => log (g k) / ((k : ℝ) * log k)) atTop (𝓝 1) := by
  have div (a : ℝ) : Tendsto (fun k : ℕ => a / log k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have low : Tendsto (fun k : ℕ => 1 - (1 + log 8) / log k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (div (1 + log 8))
  have high : Tendsto (fun k : ℕ => 1 + log 24 / log k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (div (log 24))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have kp : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
    have lp := Real.log_pos kp
    have pp := Real.log_pos (x := 2*π) (by linarith [Real.pi_gt_three])
    have le := mul_nonneg (sub_nonneg.mpr kp.le) (Real.log_pos (x := 8) (by norm_num)).le
    have bound := (log_bounds k hk).1
    rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) * log k)]
    rw [sub_mul,one_mul,div_mul_eq_mul_div,← mul_assoc,
      mul_div_cancel_right₀ _ lp.ne']
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have kp : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
    have lp := Real.log_pos kp
    have bound := (log_bounds k hk).2
    rw [div_le_iff₀ (by positivity : 0 < (k : ℝ) * log k)]
    rw [add_mul,one_mul,div_mul_eq_mul_div, ← mul_assoc,mul_div_cancel_right₀ _ lp.ne']
    linarith

theorem log_error :
    Asymptotics.IsBigO atTop (fun k : ℕ => log (g k) - (k : ℝ) * log k)
      (fun k : ℕ => (k : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 + log 8 + log 24,?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  simp only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
  rw [abs_le]
  have kp : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
  have lp := Real.log_pos kp
  have pp := Real.log_pos (x := 2*π) (by linarith [Real.pi_gt_three])
  have sm := Real.log_pos (x := 8) (by norm_num)
  have big := Real.log_pos (x := 24) (by norm_num)
  obtain ⟨lo,hi⟩ := log_bounds k hk
  constructor <;> nlinarith

end GeneratorGrowth
