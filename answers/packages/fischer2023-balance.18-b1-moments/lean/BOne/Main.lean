module
public import BOne.PDALimit

public noncomputable section
open scoped BigOperators Classical
open Filter
namespace BOne

theorem fringe_mean (M : Model) (n : ℕ) (hn : 0 < n) :
    mean M n = ∑ k ∈ Finset.Ico 2 n, fringeCount M n k * tau M k := by
  cases M
  · exact fringe_mean_yule n hn
  · exact fringe_mean_pda n hn

theorem limiting_mean (M : Model) :
    Tendsto (fun n : ℕ => (mean M n : ℝ)/n) atTop (nhds (slope M)) := by
  cases M
  · exact limiting_mean_yule
  · exact limiting_mean_pda

theorem equal_height_witness :
    height sixA = 3 ∧ height sixB = 3 ∧ full sixA = 23/6 ∧
    full sixB = 10/3 ∧ weight .yule sixA = 8 ∧ weight .yule sixB = 6 ∧
    weight .pda sixA = 1 ∧ weight .pda sixB = 1 := by
  decide +kernel

theorem position_constants :
    ((8/120 : ℚ)*(6/120))/(4*(8/120+6/120)) = markedVariance .yule ∧
    ((1/42 : ℚ)*(1/42))/(4*(1/42+1/42)) = markedVariance .pda ∧
    limitMass .yule 6 * markedVariance .yule = varFloor .yule ∧
    limitMass .pda 6 * markedVariance .pda = varFloor .pda := by
  decide +kernel

theorem width_toll_bound (m h w : ℝ) (hm : 0 < m) (hh : 1 ≤ h)
    (hw : 0 ≤ w) (levels : m ≤ (h+1)*w) : h⁻¹ ^ 2 ≤ 4*w^2/m^2 := by
  have hpos : 0 < h := by linarith
  have hsize : m ≤ 2*h*w := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hw]
  have hb : h⁻¹ ≤ 2*w/m := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hm]; nlinarith
  calc
    _ ≤ (2*w/m)^2 := by exact pow_le_pow_left₀ (by positivity) hb 2
    _ = _ := by ring

end BOne
