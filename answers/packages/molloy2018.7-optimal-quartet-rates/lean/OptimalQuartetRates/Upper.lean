module

public import OptimalQuartetRates.Moments

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Real

private lemma small_loss (p q : ℝ) (hq : 0 < q) (hp : q < p) (cap : p ≤ 1/2) :
    0 < affinity p q ∧ 0 < -log (affinity p q) ∧
    2*q*(-log (affinity p q)) ≤ (p-q)^2 := by
  have p0 := hq.trans hp
  have h := Real.sqrt_lt_sqrt hq.le hp
  have s := Real.sq_sqrt hq.le
  have t := Real.sq_sqrt p0.le
  have sq : (Real.sqrt p - Real.sqrt q)^2 ≤ p := by
    calc
      _ ≤ (Real.sqrt p)^2 := by gcongr; exact sub_le_self _ (Real.sqrt_nonneg _)
      _ = _ := t
  have lo : 1/2 ≤ affinity p q := by unfold affinity; linarith
  have hi : affinity p q < 1 := by
    unfold affinity
    exact sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr h))
  have pos : 0 < affinity p q := by linarith
  have ub := Real.one_sub_inv_le_log_of_pos pos
  have bd : -log (affinity p q) ≤ 2 * (Real.sqrt p - Real.sqrt q)^2 := by
    have i : (affinity p q)⁻¹ ≤ 2 * (Real.sqrt p - Real.sqrt q)^2 + 1 := by
      rw [inv_le_iff_one_le_mul₀ pos]
      have j := mul_le_mul_of_nonneg_right lo (sq_nonneg (Real.sqrt p - Real.sqrt q))
      unfold affinity at j ⊢
      nlinarith
    linarith
  refine ⟨pos, neg_pos.mpr (log_neg pos hi), ?_⟩
  have j : 4*q ≤ (Real.sqrt p + Real.sqrt q)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (Real.sqrt_nonneg q)]
  calc
    _ ≤ 2*q*(2 * (Real.sqrt p - Real.sqrt q)^2) := by gcongr
    _ = (4*q)*(Real.sqrt p - Real.sqrt q)^2 := by ring
    _ ≤ (Real.sqrt p + Real.sqrt q)^2*(Real.sqrt p - Real.sqrt q)^2 :=
      mul_le_mul_of_nonneg_right j (sq_nonneg _)
    _ = (p-q)^2 := by rw [← mul_pow, ← sq_sub_sq, t, s]

theorem rivalFormula (r τ f : ℝ) (hr : 0 < r) :
    8 * rival r τ f =
      (1 - sister r τ)^2 + (sister r τ)^2 * (2*r/(3+r)) * (stay r f)^2 := by
  unfold rival
  rw [fourth_simple r τ f hr.le]
  ring

theorem rateControl (r τ f : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f) :
    0 < rival r τ f ∧ rival r τ f < matching r τ f ∧ matching r τ f ≤ 1/2 ∧
    0 < affinity (matching r τ f) (rival r τ f) ∧ 0 < exponent r τ f ∧
    2 * rival r τ f * exponent r τ f ≤ (sister r τ * r * f)^2 ∧
    (r / (1+r))^2 ≤ 8 * rival r τ f := by
  have es : exp (-r*τ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have st : stay r f ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have sp : 0 < stay r f := exp_pos _
  have u : 0 < sister r τ := by unfold sister; positivity
  have den : 0 < 1+r := by linarith
  have um : sister r τ ≤ 1/(1+r) := div_le_div_of_nonneg_right es den.le
  have gap : r/(1+r) ≤ 1-sister r τ := by
    have add : r/(1+r)+1/(1+r) = 1 := by rw [← add_div, add_comm, div_self den.ne']
    linarith
  have d0 : 0 < r/(1+r) := by positivity
  have q := rivalFormula r τ f hr
  have floor : (r/(1+r))^2 ≤ 8*rival r τ f := by
    rw [q]
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  have qpos : 0 < rival r τ f := by nlinarith [sq_pos_of_pos d0]
  have signal := (split_signal r τ f).1
  have rise : 0 < 1 - exp (-r*f) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have lt : rival r τ f < matching r τ f := by nlinarith [mul_pos u rise]
  have ws : fourth r τ f ≤ 1 := by
    rw [fourth_simple r τ f hr.le]
    have ratio : 2*r/(3+r) ≤ 2*r := div_le_self (by positivity) (by linarith)
    have small : 2*r/(3+r)*stay r f^2 ≤ 2*r :=
      (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans ratio
    calc
      _ ≤ (1/(1+r))^2 * (1+r)^2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have cap : matching r τ f ≤ 1/2 := by
    have v : 0 < nonsister r τ f := mul_pos u (exp_pos _)
    unfold matching
    linarith
  obtain ⟨pos, good, control⟩ := small_loss _ _ qpos lt cap
  refine ⟨qpos, lt, cap, pos, good, control.trans ?_, floor⟩
  apply pow_le_pow_left₀ (sub_nonneg.mpr lt.le) _ 2
  rw [signal, mul_assoc]
  have slope : 1 - exp (-r*f) ≤ r*f := by linarith [add_one_le_exp (-r*f)]
  nlinarith [mul_le_mul_of_nonneg_left slope u.le, mul_pos u rise]

theorem upperFast (r τ f : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f) :
    exponent r τ f / f^2 ≤ 4 * exp (-r*τ)^2 := by
  obtain ⟨_, _, _, _, pos, main, floor⟩ := rateControl r τ f hr hτ hf
  rw [div_le_iff₀ (by positivity)]
  have up := mul_le_mul_of_nonneg_right floor pos.le
  apply le_of_mul_le_mul_left _ (show 0 < (r/(1+r))^2 by positivity)
  apply up.trans
  calc
    _ ≤ 4*(sister r τ*r*f)^2 := by linarith
    _ = _ := by unfold sister; ring

theorem upperSlow (r τ f b : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f)
    (small : r ≤ 1) (within : f ≤ b) :
    exponent r τ f / f^2 ≤ 8*r / exp (-2*b)^2 := by
  obtain ⟨_, _, _, _, pos, main, _⟩ := rateControl r τ f hr hτ hf
  have u : 0 < sister r τ := by unfold sister; positivity
  have bound : exp (-2*b) ≤ stay r f := exp_le_exp.mpr (by nlinarith)
  have ratio : r/2 ≤ 2*r/(3+r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have floor : sister r τ^2 * (r/2) * exp (-2*b)^2 ≤ 8*rival r τ f := by
    rw [rivalFormula r τ f hr]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)
  rw [div_le_iff₀ (by positivity)]
  have up := mul_le_mul_of_nonneg_right floor pos.le
  apply le_of_mul_le_mul_left _ (show 0 < sister r τ^2 * (r/2) * exp (-2*b)^2 by positivity)
  apply up.trans
  calc
    _ ≤ 4*(sister r τ*r*f)^2 := by linarith
    _ = _ := by field_simp; ring

end OptimalQuartetRates
