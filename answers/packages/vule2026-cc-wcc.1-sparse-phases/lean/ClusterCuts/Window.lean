module

public import ClusterCuts.Degree

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Topology

private lemma window_order (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => log m ^ (beta * log (critical/c) - 1/2)) := by
  have h := degree_window_order n t c critical beta hc hcrit size thresh
  refine ((Asymptotics.isTheta_refl (fun m : ℕ => (m:ℝ)) atTop).mul h).trans_eventuallyEq ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with m hm
  simp only [rate, rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

private lemma window_log_limit : Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma window_nonneg (n : ℕ → ℕ) (t : ℕ → ℝ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ (m:ℝ) * binTail (n m) (a * log m / m) (t m) := by
  have lim : Tendsto (fun m : ℕ => a * log m / m) atTop (𝓝 0) := by
    simpa [Function.comp_def, ← mul_div_assoc] using
      ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul a
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one),
    window_log_limit.eventually (eventually_gt_atTop 0)] with m hp hL
  have : 0 < 1 - a * log m / m := sub_pos.mpr hp
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro i _
  unfold binMass
  positivity

/-- Below the critical logarithmic correction, deficient singleton cuts
have vanishing expected count. -/
theorem degree_window_upper (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : beta < 1 / (2 * Real.log (critical / c))) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m))
      atTop (nhds 0) := by
  have hl := log_pos ((one_lt_div hc).mpr hcrit)
  have hneg : 0 < 1/2 - beta * log (critical/c) := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * log (critical/c))).mp regime]
  apply (window_order n t c critical beta hc hcrit rate size thresh).tendsto_zero_iff.mpr
  simpa [Function.comp_def, neg_sub] using (tendsto_rpow_neg_atTop hneg).comp window_log_limit

/-- Above the critical logarithmic correction, the expected count of
deficient singleton cuts diverges. -/
theorem degree_window_lower (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : 1 / (2 * Real.log (critical / c)) < beta) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m))
      atTop atTop := by
  have hl := log_pos ((one_lt_div hc).mpr hcrit)
  have hpos : 0 < beta * log (critical/c) - 1/2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * log (critical/c))).mp regime]
  have h := window_order n t c critical beta hc hcrit rate size thresh
  apply Tendsto.congr' _ (h.tendsto_norm_atTop_iff.mpr ?_)
  · filter_upwards [window_nonneg n t critical (hc.trans hcrit)] with m hm
    exact Real.norm_of_nonneg hm
  · refine ((tendsto_rpow_atTop hpos).comp window_log_limit).congr' ?_
    filter_upwards [window_log_limit.eventually (eventually_gt_atTop 0)] with m hL
    exact (Real.norm_of_nonneg (rpow_nonneg hL.le _)).symm

/-- At the boundary, rounding can vary with the graph size while the
expected count stays bounded above and away from zero. -/
theorem degree_window_boundary (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : beta = 1 / (2 * Real.log (critical / c))) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m) ∈ Set.Icc A B := by
  have hl := log_pos ((one_lt_div hc).mpr hcrit)
  have hz : beta * log (critical/c) - 1/2 = 0 := by
    rw [regime]
    field_simp
    ring
  have h := window_order n t c critical beta hc hcrit rate size thresh
  simp only [hz, rpow_zero] at h
  obtain ⟨B, hB, hB'⟩ := Asymptotics.isBigO_iff'.mp h.1
  obtain ⟨A, hA, hA'⟩ := Asymptotics.isBigO_iff'.mp h.2
  refine ⟨A⁻¹, B, inv_pos.mpr hA, hB, ?_⟩
  filter_upwards [window_nonneg n t critical (hc.trans hcrit), hA', hB'] with m hm ha hb
  simp only [Real.norm_of_nonneg hm, norm_one, mul_one] at ha hb
  exact ⟨(inv_le_iff_one_le_mul₀ hA).mpr (by rwa [mul_comm]), hb⟩

end ClusterCuts
