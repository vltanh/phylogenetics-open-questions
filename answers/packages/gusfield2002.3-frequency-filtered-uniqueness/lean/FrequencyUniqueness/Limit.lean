module

public import FrequencyUniqueness.Kingman

public section
noncomputable section
namespace FrequencyUniqueness
open MeasureTheory Filter Topology
open Real (log)

theorem subexponential_nonunique (n a b : ℕ → ℕ)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths (n k))
    (h : ∀ᶠ k in atTop, 0 < n k ∧ 0 < a k ∧ a k ≤ b k ∧ KingmanMarginals (μ k) (T k))
    (small : Tendsto (fun k => (1 + log (2*n k-1 : ℕ)) / a k) atTop (𝓝 0)) :
    Tendsto (fun k => uniqueness (μ k) (T k) (a k) (b k)) atTop (𝓝 0) := by
  have lim : Tendsto (fun k => 4 * Real.sqrt (3*(1 + log (2*n k-1 : ℕ)) / a k))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,mul_div_assoc] using
      ((small.const_mul 3).sqrt.const_mul 4)
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [h] with k hk
    exact (kingman_sqrt hk.2.2.2 hk.1 _ _ hk.2.1 hk.2.2.1).1
  · filter_upwards [h] with k hk
    exact (kingman_sqrt hk.2.2.2 hk.1 _ _ hk.2.1 hk.2.2.1).2

private theorem low :
    Tendsto (fun k : ℕ => log (2*k) / (2*k : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun k : ℕ => 2*(k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hi

theorem quadratic_scale :
    (∀ k : ℕ, 0 < k → (2*k : ℝ)*log (2*k) < ((2*k)^2 : ℕ)) ∧
    Tendsto (fun k : ℕ => (2*k : ℝ) * log (2*k) / ((2*k)^2 : ℕ)) atTop (𝓝 0) := by
  constructor
  · intro k hk
    push_cast
    rw [sq]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (2*k:ℝ))]
  · refine low.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    push_cast
    field_simp

theorem quadratic_small (cut : ℕ) (hc : cut ≤ 2) :
    Tendsto (fun k : ℕ => (1 + log (2*(2*k)^2-cut : ℕ)) / k) atTop (𝓝 0) := by
  have e : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun k : ℕ => (1 : ℝ)/k + 6 * (log (2*k)/(2*k))) atTop (𝓝 0) := by
    simpa using e.add (low.const_mul 6)
  refine squeeze_zero' ?_ ?_ lim
  · apply Filter.Eventually.of_forall
    intro k
    exact div_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have kn : 0 < (k : ℝ) := by positivity
    have hi : 2*(2*k)^2-cut ≤ (2*k)^3 := by
      apply Nat.sub_le_of_le_add
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left ((2*k)^2) (show 2 ≤ 2*k by omega)]
    have pos : 0 < 2*(2*k)^2-cut := by
      have h1 : 4 ≤ (2*k)^2 := by nlinarith
      omega
    have l := Real.log_le_log (by exact_mod_cast pos : 0 < ((2*(2*k)^2-cut:ℕ):ℝ))
      (show ((2*(2*k)^2-cut:ℕ):ℝ) ≤ (2*(k:ℝ))^3 by exact_mod_cast hi)
    rw [Real.log_pow] at l
    change (1 + log ((2*(2*k)^2-cut:ℕ):ℝ)) / k ≤ _
    apply le_trans (div_le_div_of_nonneg_right (add_le_add_right l 1) kn.le)
    exact le_of_eq (by push_cast; field_simp; ring)

theorem quadratic_nonunique
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths ((2*k)^2))
    (h : ∀ k, 0 < k → KingmanMarginals (μ k) (T k)) :
    Tendsto (fun k => uniqueness (μ k) (T k) k k) atTop (𝓝 0) := by
  refine subexponential_nonunique (fun k => (2*k)^2) id id μ T ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact ⟨by positivity,hk,le_rfl,h k hk⟩
  exact quadratic_small 1 (by decide)

end FrequencyUniqueness
