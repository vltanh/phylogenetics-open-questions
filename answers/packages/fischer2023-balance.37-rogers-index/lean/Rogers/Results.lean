module

public import Rogers.PDASeries
public import Rogers.YuleSeries

public noncomputable section
namespace Rogers
open Filter Topology

/-- The first two factorial moments of the count of equal-size forks are the
coefficients from the manuscript, with the model-specific normalization. -/
theorem balancedCoefficients (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    balancedFirst M n = g M n ∧ balancedSecond M n = h M n := by
  cases M
  · exact pda_coefficients n hn
  · exact yule_coefficients n hn

theorem finiteMean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = ((n-1 : ℕ) : ℝ)-g M n := by
  rw [mean_from_balanced M n hn, (balancedCoefficients M n hn).1]

theorem finiteVariance (M : Model) (n : ℕ) (hn : 1≤n) : variance M n = h M n + g M n - (g M n)^2 := by
  rw [variance_from_balanced M n hn, (balancedCoefficients M n hn).1, (balancedCoefficients M n hn).2]

private theorem normalizing_factor :
    Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using (hc.sub hn).inv₀ (by norm_num)

theorem scaledLimits (M : Model) (v : ℝ)
    (hm : Tendsto (fun n : ℕ => (mean M n - n*alpha M)/Real.sqrt n) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    Tendsto (stairsMean M) atTop (𝓝 (alpha M)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * stairsVar M n) atTop (𝓝 v) := by
  have hs : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun _ : ℕ => alpha M) atTop (𝓝 (alpha M)) := tendsto_const_nhds
  have hm' : Tendsto (fun n : ℕ => mean M n / n) atTop (𝓝 (alpha M)) := by
    have ht : Tendsto (fun n : ℕ => ((mean M n - n*alpha M)/Real.sqrt n) *
        (Real.sqrt (n : ℝ))⁻¹ + alpha M) atTop (𝓝 (alpha M)) := by
      simpa using (hm.mul hs).add ha
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← div_eq_mul_inv, div_div, ← pow_two, Real.sq_sqrt hpos.le]
    field_simp
    ring
  have hnorm (n : ℕ) (hn : 2 ≤ n) : (1 - (n : ℝ)⁻¹)⁻¹ = (n : ℝ) / (n-1 : ℕ) := by
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn' : (1 - (n : ℝ)⁻¹) ≠ 0 := by
      have hlt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    field_simp
  constructor
  · have ht : Tendsto (fun n : ℕ => mean M n / n * (1-(n : ℝ)⁻¹)⁻¹) atTop (𝓝 (alpha M)) :=
      by simpa using hm'.mul normalizing_factor
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [hnorm n hn, (stairsMoments M n (by omega)).1]
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp
  · have ht : Tendsto (fun n : ℕ => variance M n / n * ((1-(n : ℝ)⁻¹)⁻¹)^2)
        atTop (𝓝 v) := by simpa using hv.mul (normalizing_factor.pow 2)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [hnorm n hn, (stairsMoments M n (by omega)).2]
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp

theorem risk_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (fun n : ℕ => (mean M n - n*alpha M)/Real.sqrt n) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => variance M n / n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n :=
  thresholdError_of_limits M v (scaledLimits M v hm hv).1 (scaledLimits M v hm hv).2

end Rogers
