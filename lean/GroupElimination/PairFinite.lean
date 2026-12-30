module
public import GroupElimination.PairProbe
import all GroupElimination.Finite
import all GroupElimination.ThresholdTable
import Mathlib.Tactic

public section
namespace GroupElimination

private theorem pair_six (W : Weights) (h : PairContrast W 2 2) :
    let u := W.q 1 1
    let v := W.q 2 2
    (-25)*u^4 + 17*u^3 + 14*u^2*v - 2*u^2 - 3*u*v + u - 5*v = 0 := by
  simp only [PairContrast, weight, Nat.reduceAdd, Nat.reduceSub, entry_3_1, entry_1_3,
    entry_0_2, entry_0_4, clade_2_1, clade_2_2, clade_2_3] at h
  field_simp [den_4 W, den_5 W] at h
  dsimp
  linarith only [h]

private theorem pair_seven (W : Weights) (h : PairContrast W 2 3) :
    let u := W.q 1 1
    let v := W.q 2 2
    720*u^5 - 160*u^4*v - 663*u^4 - 652*u^3*v + 210*u^3 + 128*u^2*v^2 +
      514*u^2*v - 21*u^2 + 48*u*v^2 - 98*u*v + 6*u - 8*v^2 - 24*v = 0 := by
  simp only [PairContrast, weight, Nat.reduceAdd, Nat.reduceSub, entry_3_2, entry_1_4,
    entry_0_3, entry_2_3, entry_0_5, entry_1_2, clade_2_1, clade_2_2, clade_2_3,
    clade_2_4] at h
  field_simp [den_4 W, den_5 W, den_6 W, den_6_3 W] at h
  dsimp
  linarith only [h]

private theorem pair_candidates (u v : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/3)
    (a : -25*u^4 + 17*u^3 + 14*u^2*v - 2*u^2 - 3*u*v + u - 5*v = 0)
    (b : 720*u^5 - 160*u^4*v - 663*u^4 - 652*u^3*v + 210*u^3 + 128*u^2*v^2 +
      514*u^2*v - 21*u^2 + 48*u*v^2 - 98*u*v + 6*u - 8*v^2 - 24*v = 0) :
    u = 0 ∨ u = 1/5 ∨ u = 1/8 ∨
      (10*u^3 - 15*u^2 + 8*u - 1 = 0 ∧ v = (175*u^2 + 22*u - 3)/176) := by
  have seven : u*(u-2)*(u-1)*(2*u-1)*(2*u+1)*(5*u-1)*(8*u-1)*
      (10*u^3 - 15*u^2 + 8*u - 1) = 0 := by
    linear_combination ((-960*u^6 + 9624*u^5 - 1792*u^4*v - 9192*u^4 - 288*u^3*v -
      450*u^3 + 896*u^2*v + 2676*u^2 + 216*u*v - 570*u - 40*v - 120)/15)*a +
      ((2*u+1)^2*(7*u-5)^2/15)*b
  simp only [mul_eq_zero, or_assoc] at seven
  rcases seven with h | h | h | h | h | h | h | hc
  · exact Or.inl h
  · exfalso; linarith only [h,hi]
  · exfalso; linarith only [h,hi]
  · exfalso; linarith only [h,hi]
  · exfalso; linarith only [h,lo]
  · exact Or.inr (Or.inl (by linarith only [h]))
  · exact Or.inr (Or.inr (Or.inl (by linarith only [h])))
  refine Or.inr (Or.inr (Or.inr ⟨hc, ?_⟩))
  have hv : u^2*(56*v - 51)/4 + u*(149 - 30*v)/10 - 5*v - 41/20 = 0 := by
    linear_combination a + ((50*u+41)/20)*hc
  linear_combination ((-1080*u^2 + 935*u - 369)/1210)*hv -
    ((1080*u*(51 - 56*v) - 25400*v - 29433)/48400)*hc

set_option maxHeartbeats 2000000 in
/-- The comparisons on six survivors are incompatible in the exceptional cubic field. -/
private theorem pair_eight {W : Weights} {u : ℝ} (m : ThresholdMoments W u)
    (h : PairContrast W 2 4) (g : PairContrast W 3 3) : False := by
  simp only [PairContrast, weight, Nat.reduceAdd, Nat.reduceSub, entry_1_5, entry_0_4,
    entry_2_4, entry_0_6, entry_1_3, entry_4_2, m.first, m.second,
    clade_2_1, clade22 m, clade23 m, clade24 m, clade25 m] at h g
  have impossible : (1 : ℝ) = 0 := by
    linear_combination
      ((-7525183680*u^2 + 9958955280*u - 4261572744)/85)*h +
      (-177947700*u^2 + 235499034*u - 100773150)*g +
      ((89857765541118750*u^5 - 57750188764387875*u^4 - 463321282926775*u^3 +
        4158452377119585*u^2 - 1518645316760513*u +
        W.q 3 3*(-10828938172113600*u^3 - 24969264655806240*u^2 +
          25510719784308000*u - 1565136272625024) + 97515758401580)/377829760)*m.cubic
  norm_num at impossible

/-- Comparisons of the survivor splits after removing a prescribed cherry. -/
theorem pair_contrast_trichotomy (W : Weights) (h₆ : PairContrast W 2 2)
    (h₇ : PairContrast W 2 3) (h₈ : PairContrast W 2 4) (g₈ : PairContrast W 3 3) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 := by
  rcases pair_candidates _ _ (moment_bounds W).1 (moment_bounds W).2
      (pair_six W h₆) (pair_seven W h₇) with h | h | h | ⟨hc,hv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (pair_eight (u := W.q 1 1) ⟨hc,rfl,hv⟩ h₈ g₈).elim

/-- Pair elimination through eight leaves forces a canonical balanced quartet probability. -/
theorem pair_quartet (W : Weights)
    (h : ∀ t, leaves t ≤ 6 → joint W 2 t = clade W 2 (leaves t) * mass W t) :
    split W 2 2 = 0 ∨ split W 2 2 = 1/15 ∨ split W 2 2 = 1/9 := by
  have test {i j : ℕ} := @pair_contrast_of_patterns W 6 i j h
  rw [quartet_probability]
  rcases pair_contrast_trichotomy W (test (by decide) (by decide) (by decide))
    (test (by decide) (by decide) (by decide)) (test (by decide) (by decide) (by decide))
    (test (by decide) (by decide) (by decide)) with h | h | h <;> norm_num [h]

end GroupElimination
