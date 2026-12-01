module

public import ExactStar.Finite

/-! Polynomial identities and nonnegative certificates behind the risk comparison. -/
@[expose] public section
noncomputable section
namespace ExactStar

theorem gap_brackets (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ y^3-3*y^2+3 ∧ 2 ≤ 6-x*(y^3+y^2-y+3) := by
  have hx : 0 ≤ 1-x := by linarith
  have hy : 0 ≤ 1-y := by linarith
  have hyy : 0 ≤ y*(1-y) := mul_nonneg hy0 hy
  have hinner : 0 ≤ 2+2*y-y^2 := by nlinarith
  have hp : 0 ≤ (1-y)*(2+2*y-y^2) := mul_nonneg hy hinner
  have hq : 0 ≤ 4*(1-x)+x*(1-y)*(1+y)^2 := by positivity
  constructor <;> nlinarith

theorem catGain_positive (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 0 < catGain x y := by
  obtain ⟨hp, hq⟩ := gap_brackets x y hx0.le hx1.le hy0.le hy1.le
  have hp0 : 0 < y^3-3*y^2+3 := by linarith
  have hq0 : 0 < 6-x*(y^3+y^2-y+3) := by linarith
  have hxx : 0 < 1-x := by linarith
  have hyy : 0 < 1-y := by linarith
  unfold catGain
  positivity

theorem catGain_lower_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x*y/81*((1-x)+2*y*(1-y)) ≤ catGain x y := by
  obtain ⟨hp, hq⟩ := gap_brackets x y hx0 hx1 hy0 hy1
  have hxx : 0 ≤ 1-x := by linarith
  have hyy : 0 ≤ 1-y := by linarith
  have h1 : 0 ≤ (1-x)*(y^3-3*y^2+3-1) := mul_nonneg hxx (by linarith)
  have h2 : 0 ≤ y*(1-y)*(6-x*(y^3+y^2-y+3)-2) :=
    mul_nonneg (mul_nonneg hy0 hyy) (by linarith)
  have hprod := mul_nonneg (show 0 ≤ x*y/81 by positivity) (add_nonneg h1 h2)
  dsimp [catGain]
  nlinarith

theorem cat_phase_gap (x y : ℝ) :
    riskC 5 x y - riskC 1 x y = x*y/162 * catBoundary x y := by
  norm_num [riskC, catBoundary]
  ring

theorem balanced_phase_gap (x y : ℝ) :
    riskB 5 x y - riskB 0 x y = 2*x*y/81 * balBoundary x y := by
  norm_num [riskB, balBoundary]
  ring

theorem cat_middle_gap (x y : ℝ) :
    riskC 5 x y-riskC 3 x y = x*y^2*(1-y)*(6-x*(y^3+y^2-y+3))/54 := by
  norm_num [riskC]
  ring

theorem cat_tie_average (x y : ℝ) :
    riskC 4 x y = (riskC 3 x y + riskC 5 x y)/2 := by
  norm_num [riskC]
  ring

theorem cat_standard_gap (x y : ℝ) :
    (riskC 1 x y+2*riskC 3 x y)/3-riskC 2 x y =
      x*y*(1-x)*(y^3-3*y^2+3)/81 := by
  norm_num [riskC]
  ring

theorem balanced_low_gap (x y : ℝ) :
    riskB 5 x y-riskB 1 x y = 2*x*y*(6-5*x)*(6-5*y)/81 := by
  norm_num [riskB]
  ring

theorem balanced_standard_gap (x y : ℝ) :
    riskB 5 x y-riskB 2 x y = 2*x*y*(6-5*x)*(6-5*y)/243 := by
  norm_num [riskB]
  ring

theorem balanced_high_equal (x y : ℝ) :
    riskB 3 x y = riskB 5 x y ∧ riskB 4 x y = riskB 5 x y := by
  constructor <;> rfl

/-- Positive Bernstein certificate on the open parameter square. -/
theorem cat_low_zero_positive (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 0 < riskC 1 x y-riskC 0 x y := by
  have hx : 0 < 1-x := by linarith
  have hy : 0 < 1-y := by linarith
  have hid : riskC 1 x y-riskC 0 x y = (
      54 * (1-x)^2 * (1-y)^6 +
      252 * (1-x)^2 * y * (1-y)^5 +
      474 * (1-x)^2 * y^2 * (1-y)^4 +
      456 * (1-x)^2 * y^3 * (1-y)^3 +
      234 * (1-x)^2 * y^4 * (1-y)^2 +
      60 * (1-x)^2 * y^5 * (1-y) +
      6 * (1-x)^2 * y^6 +
      54 * x * (1-x) * (1-y)^6 +
      270 * x * (1-x) * y * (1-y)^5 +
      540 * x * (1-x) * y^2 * (1-y)^4 +
      540 * x * (1-x) * y^3 * (1-y)^3 +
      276 * x * (1-x) * y^4 * (1-y)^2 +
      66 * x * (1-x) * y^5 * (1-y) +
      6 * x * (1-x) * y^6 +
      18 * x^2 * y * (1-y)^5 +
      72 * x^2 * y^2 * (1-y)^4 +
      96 * x^2 * y^3 * (1-y)^3 +
      51 * x^2 * y^4 * (1-y)^2 +
      12 * x^2 * y^5 * (1-y) +
      1 * x^2 * y^6)/81 := by
    norm_num [riskC, riskB]
    ring
  rw [hid]
  positivity

/-- Positive Bernstein certificate on the open parameter square. -/
theorem cat_high_one_positive (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 0 < riskC 5 x y-riskC 6 x y := by
  have hx : 0 < 1-x := by linarith
  have hy : 0 < 1-y := by linarith
  have hid : riskC 5 x y-riskC 6 x y = (
      1296 * (1-x)^2 * (1-y)^6 +
      6480 * (1-x)^2 * y * (1-y)^5 +
      13020 * (1-x)^2 * y^2 * (1-y)^4 +
      13200 * (1-x)^2 * y^3 * (1-y)^3 +
      6840 * (1-x)^2 * y^4 * (1-y)^2 +
      1536 * (1-x)^2 * y^5 * (1-y) +
      60 * (1-x)^2 * y^6 +
      864 * x * (1-x) * (1-y)^6 +
      4752 * x * (1-x) * y * (1-y)^5 +
      10116 * x * (1-x) * y^2 * (1-y)^4 +
      10404 * x * (1-x) * y^3 * (1-y)^3 +
      5232 * x * (1-x) * y^4 * (1-y)^2 +
      1140 * x * (1-x) * y^5 * (1-y) +
      84 * x * (1-x) * y^6 +
      144 * x^2 * (1-y)^6 +
      936 * x^2 * y * (1-y)^5 +
      2151 * x^2 * y^2 * (1-y)^4 +
      2040 * x^2 * y^3 * (1-y)^3 +
      708 * x^2 * y^4 * (1-y)^2 +
      84 * x^2 * y^5 * (1-y) +
      4 * x^2 * y^6)/1944 := by
    norm_num [riskC, riskB]
    ring
  rw [hid]
  positivity

/-- Positive Bernstein certificate on the open parameter square. -/
theorem balanced_endpoint_mix_positive (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 0 < (riskB 0 x y+2*riskB 5 x y)/3-riskB 6 x y := by
  have hx : 0 < 1-x := by linarith
  have hy : 0 < 1-y := by linarith
  have hid : (riskB 0 x y+2*riskB 5 x y)/3-riskB 6 x y = (
      72 * (1-x)^2 * (1-y)^2 +
      66 * (1-x)^2 * y * (1-y) +
      2 * (1-x)^2 * y^2 +
      66 * x * (1-x) * (1-y)^2 +
      52 * x * (1-x) * y * (1-y) +
      2 * x * (1-x) * y^2 +
      2 * x^2 * (1-y)^2 +
      2 * x^2 * y * (1-y))/81 := by
    norm_num [riskC, riskB]
    ring
  rw [hid]
  positivity

theorem cat_other_cells (r : Fin 7) (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hr1 : r ≠ 1) (hr5 : r ≠ 5) :
    riskC r x y < max (riskC 1 x y) (riskC 5 x y) := by
  have hL := le_max_left (riskC 1 x y) (riskC 5 x y)
  have hU := le_max_right (riskC 1 x y) (riskC 5 x y)
  obtain ⟨hp, hq⟩ := gap_brackets x y hx0.le hx1.le hy0.le hy1.le
  have hp0 : 0 < y^3-3*y^2+3 := by linarith
  have hq0 : 0 < 6-x*(y^3+y^2-y+3) := by linarith
  have hxx : 0 < 1-x := by linarith
  have hyy : 0 < 1-y := by linarith
  have hmid : 0 < riskC 5 x y-riskC 3 x y := by
    rw [cat_middle_gap]
    positivity
  have hstd : 0 < (riskC 1 x y+2*riskC 3 x y)/3-riskC 2 x y := by
    rw [cat_standard_gap]
    positivity
  have htie := cat_tie_average x y
  have hz := cat_low_zero_positive x y hx0 hx1 hy0 hy1
  have ho := cat_high_one_positive x y hx0 hx1 hy0 hy1
  fin_cases r
  all_goals norm_num at hr1
  all_goals norm_num at hr5
  · change riskC 0 x y < _
    linarith only [hz, hL]
  · change riskC 2 x y < _
    linarith only [hL, hU, hmid, hstd]
  · change riskC 3 x y < _
    linarith only [hmid, hU]
  · change riskC 4 x y < _
    linarith only [htie, hmid, hU]
  · change riskC 6 x y < _
    linarith only [ho, hU]

theorem balanced_other_cells (r : Fin 7) (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hr0 : r ≠ 0) (hr3 : r ≠ 3)
    (hr4 : r ≠ 4) (hr5 : r ≠ 5) :
    riskB r x y < max (riskB 0 x y) (riskB 5 x y) := by
  have hZ := le_max_left (riskB 0 x y) (riskB 5 x y)
  have hU := le_max_right (riskB 0 x y) (riskB 5 x y)
  have hxx : 0 < 6-5*x := by linarith
  have hyy : 0 < 6-5*y := by linarith
  have hlow : 0 < riskB 5 x y-riskB 1 x y := by
    rw [balanced_low_gap]
    positivity
  have hstd : 0 < riskB 5 x y-riskB 2 x y := by
    rw [balanced_standard_gap]
    positivity
  have hone := balanced_endpoint_mix_positive x y hx0 hx1 hy0 hy1
  fin_cases r
  all_goals norm_num at hr0
  all_goals norm_num at hr3
  all_goals norm_num at hr4
  all_goals norm_num at hr5
  · change riskB 1 x y < _
    linarith only [hlow, hU]
  · change riskB 2 x y < _
    linarith only [hstd, hU]
  · change riskB 6 x y < _
    linarith only [hone, hZ, hU]

end ExactStar
