module
public import FastMulRFSCritical.Size

@[expose] public noncomputable section

open Filter Topology

namespace FastMulRFSCritical

private lemma normalized_ratio (main accepted adverse : ℝ → ℝ) (r : ℝ)
    (eventualMain : ∀ᶠ C in atTop, 0 < main C)
    (acceptedLimit : Tendsto (fun C => accepted C / main C) atTop (𝓝 1))
    (adverseLimit : Tendsto (fun C => adverse C / main C) atTop (𝓝 r)) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 r) := by
  have limit := adverseLimit.div acceptedLimit one_ne_zero
  rw [div_one] at limit
  refine limit.congr' ?_
  filter_upwards [eventualMain] with C h
  exact div_div_div_cancel_right₀ h.ne' _ _

theorem quartet_gate_adverse_limit (main accepted adverse : ℝ → ℝ)
    (eventualMain : ∀ᶠ C in atTop, 0 < main C)
    (acceptedLimit : Tendsto (fun C => accepted C / main C) atTop (𝓝 1))
    (adverseLimit : Tendsto (fun C => adverse C / main C) atTop (𝓝 (2 / 3))) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2 / 3)) := by
  exact normalized_ratio main accepted adverse _ eventualMain acceptedLimit adverseLimit

theorem complete_gate_adverse_limit (main accepted adverse : ℝ → ℝ)
    (eventualMain : ∀ᶠ C in atTop, 0 < main C)
    (acceptedLimit : Tendsto (fun C => accepted C / main C) atTop (𝓝 1))
    (adverseLimit : Tendsto (fun C => adverse C / main C) atTop (𝓝 (2699 / 2700))) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2699 / 2700)) := by
  exact normalized_ratio main accepted adverse _ eventualMain acceptedLimit adverseLimit

theorem adverse_ratio_error (main accepted adverse r e : ℝ)
    (lo : 0 ≤ r) (hi : r ≤ 1) (small : e < main)
    (acceptError : |accepted - main| ≤ e) (adverseError : |adverse - r * main| ≤ e) :
    0 < accepted ∧ |adverse / accepted - r| ≤ 2 * e / (main - e) := by
  have lower : main - e ≤ accepted := by linarith [(abs_le.mp acceptError).1]
  have hp : 0 < accepted := (sub_pos.mpr small).trans_le lower
  have he := (abs_nonneg _).trans acceptError
  have bound : |adverse - r * accepted| ≤ 2 * e := by
    calc
      _ ≤ |adverse - r * main| + |r * main - r * accepted| := abs_sub_le _ _ _
      _ = |adverse - r * main| + r * |accepted - main| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg lo, abs_sub_comm main accepted]
      _ ≤ e + 1 * e := add_le_add adverseError (mul_le_mul hi acceptError (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  refine ⟨hp, ?_⟩
  rw [show adverse / accepted - r = (adverse - r * accepted) / accepted by
      rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div, abs_of_pos hp]
  exact div_le_div₀ (by positivity) bound (sub_pos.mpr small) lower

theorem adverse_ratio_relative (C K main accepted adverse r : ℝ)
    (pos : 0 < C) (large : K < C) (hm : 0 < main) (lo : 0 ≤ r) (hi : r ≤ 1)
    (acceptError : |accepted - main| ≤ (K / C) * main)
    (adverseError : |adverse - r * main| ≤ (K / C) * main) :
    0 < accepted ∧ |adverse / accepted - r| ≤ 2 * K / (C - K) := by
  have small : K / C * main < main := mul_lt_of_lt_one_left hm ((div_lt_one pos).mpr large)
  obtain ⟨hp, err⟩ := adverse_ratio_error main accepted adverse r _ lo hi small acceptError adverseError
  refine ⟨hp, err.trans_eq ?_⟩
  rw [div_eq_div_iff (sub_pos.mpr small).ne' (sub_pos.mpr large).ne']
  field_simp

theorem adverse_ratio_tendsto (main accepted adverse : ℝ → ℝ) (K r : ℝ)
    (lo : 0 ≤ r) (hi : r ≤ 1)
    (errors : ∀ᶠ C in atTop, 0 < main C ∧
      |accepted C - main C| ≤ (K / C) * main C ∧
      |adverse C - r * main C| ≤ (K / C) * main C) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 r) := by
  have den : Tendsto (fun C => C - K) atTop atTop :=
    tendsto_atTop_add_const_right _ (-K) tendsto_id
  have small : Tendsto (fun C => 2 * K / (C - K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop den
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [errors, eventually_gt_atTop 0, eventually_gt_atTop K] with C h pos large
  rw [Real.norm_eq_abs]
  exact (adverse_ratio_relative C K _ _ _ r pos large h.1 lo hi h.2.1 h.2.2).2

theorem expanded_gate_adverse_bound (C adverse accepted : ℝ)
    (hC : 10000 ≤ C) (nonneg : 0 ≤ adverse)
    (rawBound : adverse ≤ 1300 / C ^ (9 : ℕ))
    (acceptedBound : 1 / (4 * C ^ (6 : ℕ)) ≤ accepted) :
    adverse / accepted ≤ 5200 / C ^ (3 : ℕ) := by
  have pos : 0 < C := by linarith
  calc
    _ ≤ (1300 / C ^ 9) / (1 / (4 * C ^ 6)) :=
      div_le_div₀ (nonneg.trans rawBound) rawBound (by positivity) acceptedBound
    _ = _ := by field_simp; ring

theorem expanded_survival_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let h := 1 / (1 + C ^ 5 + C ^ 6 - 2 / C ^ 20)
    1 / (3 * C ^ 6) ≤ h ∧ h ≤ 2 / C ^ 6 := by
  have pos : 0 < C := by linarith
  have large : 1 ≤ C := by linarith
  have power : C ^ 5 ≤ C ^ 6 := pow_le_pow_right₀ large (by decide)
  have e : 2 / C ^ 20 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (n := 20) large]
  have lower : C ^ 6 / 2 ≤ 1 + C ^ 5 + C ^ 6 - 2 / C ^ 20 := by
    linarith [one_le_pow₀ (n := 5) large]
  have upper : 1 + C ^ 5 + C ^ 6 - 2 / C ^ 20 ≤ 3 * C ^ 6 := by
    linarith [one_le_pow₀ (n := 6) large, show 0 ≤ 2 / C ^ 20 by positivity]
  refine ⟨one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) lower) upper, ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) lower).trans_eq (by ring)

lemma decaying_power (x : ℝ) (lo : 0 < x) (hi : x ≤ 1/10000) {j k : ℕ}
    (gap : j < k) : x^k ≤ x^j / 10000 := by
  calc
    _ ≤ x^(j+1) := pow_le_pow_of_le_one lo.le (by linarith) gap
    _ = x^j * x := pow_succ _ _
    _ ≤ x^j * (1 / 10000) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

private lemma expanded_arithmetic (x s t z h : ℝ)
    (lo : 0 < x) (hi : x ≤ 1/10000)
    (hs : 0 ≤ s) (hs' : s ≤ x^6) (ht : 4*x^6 ≤ t) (ht' : t ≤ 6*x^6)
    (hz : 4*x ≤ z) (hz' : z ≤ 6*x) (hh : x^6/3 ≤ h) (hh' : h ≤ 2*x^6) :
    12*x^20 + 22*x^20 + 15*s^2 + t*z^3 + h*t*z^2 ≤ 1300*x^9 ∧
    x^6/4 ≤ h-12*x^20 := by
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  have t0 : 0 ≤ t := le_trans (by positivity) ht
  have h0 : 0 ≤ h := le_trans (by positivity) hh
  have s2 := pow_le_pow_left₀ hs hs' 2
  have t3 := mul_le_mul ht' (pow_le_pow_left₀ z0 hz' 3) (by positivity) (by positivity)
  have h2 := mul_le_mul (mul_le_mul hh' ht' t0 (by positivity))
    (pow_le_pow_left₀ z0 hz' 2) (by positivity) (by positivity)
  constructor
  · linarith [decaying_power x lo hi (show 9 < 20 by decide),
      decaying_power x lo hi (show 9 < 12 by decide),
      decaying_power x lo hi (show 9 < 14 by decide), show 0 < x^9 by positivity]
  · linarith [decaying_power x lo hi (show 6 < 20 by decide), show 0 < x^6 by positivity]

theorem expanded_mass_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C ^ 5) (singletonRetention C)
    let z := geometricRatio (C ^ 5) (singletonRetention C)
    let h := 1 / (1 + C ^ 5 + C ^ 6 - 2 / C ^ 20)
    12 / C ^ 20 + shortError C + 15 * s ^ 2 + t * z ^ 3 + h * t * z ^ 2 ≤ 1300 / C ^ 9 ∧
      1 / (4 * C ^ 6) ≤ h - 12 / C ^ 20 := by
  obtain ⟨lo,hi⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,ht'⟩ := nonempty_bounds C hC
  obtain ⟨hz,hz'⟩ := ratio_bounds C hC
  obtain ⟨hh,hh'⟩ := expanded_survival_bounds C hC
  rw [show 1 / (3 * C ^ 6) = C⁻¹^6 / 3 by rw [inv_pow]; ring] at hh
  rw [show 2 / C ^ 6 = 2 * C⁻¹^6 by rw [inv_pow]; ring] at hh'
  have bound := expanded_arithmetic _ _ _ _ _ lo hi hs hs' ht ht' hz hz' hh hh'
  dsimp only [shortError]
  rw [show 1 / (4 * C ^ 6) = C⁻¹^6 / 4 by rw [inv_pow]; ring,
      show 12 / C ^ 20 = 12 * C⁻¹^20 by rw [inv_pow]; ring,
      show 22 / C ^ 20 = 22 * C⁻¹^20 by rw [inv_pow]; ring,
      show 1300 / C ^ 9 = 1300 * C⁻¹^9 by rw [inv_pow]; ring]
  exact bound

end FastMulRFSCritical
