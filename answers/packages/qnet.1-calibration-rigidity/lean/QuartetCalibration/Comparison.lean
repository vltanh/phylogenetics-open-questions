module

public import QuartetCalibration.Defs

@[expose] public section
namespace QuartetCalibration
open Filter Topology

theorem persistent_gap (a b p : ℝ)
    (h : p * (a + |b|) ≤ a / 2) (pos : 0 ≤ p) :
    a / 2 ≤ (1-p)*a+p*b := by
  nlinarith [neg_le_abs b]

theorem posterior_bound (u v z L B d : ℝ) (zpos : 0 ≤ z) (Lpos : 0 ≤ L)
    (le : L ≤ B) (gap : v+d ≤ u) :
    L * (Real.exp v / (Real.exp u + Real.exp v + z)) ≤ B * Real.exp (-d) := by
  have b : Real.exp v / (Real.exp u + Real.exp v + z) ≤ Real.exp v / Real.exp u :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      (by linarith [Real.exp_pos v])
  rw [← Real.exp_sub] at b
  exact mul_le_mul le (b.trans (Real.exp_le_exp.mpr (by linarith))) (by positivity)
    (Lpos.trans le)

theorem lost_weight (a B : ℝ) (ha : 0 < a) (f : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ B * Real.exp (-((n:ℝ)*a))) :
    Tendsto f atTop (𝓝 0) := by
  have hr := Real.exp_pos (-a)
  have hlt : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have t : Tendsto (fun n : ℕ => B * Real.exp (-a)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (h.mono fun n hn => hn.1) ?_
  filter_upwards [h] with n hn
  simpa [← Real.exp_natCast_mul] using hn.2

end QuartetCalibration
