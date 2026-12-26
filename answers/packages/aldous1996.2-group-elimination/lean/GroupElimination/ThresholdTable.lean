module
public import GroupElimination.Chart
import Mathlib.Tactic
public section
namespace GroupElimination

/-- Algebraic coordinates of the seven-leaf witness. -/
structure ThresholdMoments (W : Weights) (u : ℝ) : Prop where
  cubic : 10*u^3-15*u^2+8*u-1=0
  first : W.q 1 1 = u
  second : W.q 2 2 = (175*u^2+22*u-3)/176

section
variable {W : Weights} {u : ℝ} (h : ThresholdMoments W u)
include h

/- Probabilities of prescribed root splits and clades, reduced in the cubic field.
Each displayed value is certified directly from the corresponding tree recursion. -/

omit h in
private theorem split11 : split W 1 1 = 1 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_2, entry_0_0]


omit h in
private theorem split12 : split W 1 2 = 1/3 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_3, entry_0_1]


omit h in
private theorem split21 : split W 2 1 = 1/3 := by
  rw [split, weight, W.symm, Nat.add_comm 2 1]
  exact split12 (W:=W)

private theorem split13 : split W 1 3 = (-30*u^2 - 15*u + 16)/70 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_4, entry_0_2, h.first, h.second]
  linear_combination (-3/70) * h.cubic

private theorem split22 : split W 2 2 = (20*u^2 + 10*u + 1)/35 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_4, h.first, h.second]
  linear_combination (2/35) * h.cubic

private theorem split31 : split W 3 1 = (-30*u^2 - 15*u + 16)/70 := by
  rw [split, weight, W.symm, Nat.add_comm 3 1]
  exact split13 h

private theorem split14 : split W 1 4 = u*(1 - 2*u) := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_5, entry_0_3, h.first, h.second]
  linear_combination (-1/2) * h.cubic

private theorem split23 : split W 2 3 = u^2 - u/2 + 1/10 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_5, entry_1_2, h.first, h.second]
  linear_combination (1/4) * h.cubic

private theorem split32 : split W 3 2 = u^2 - u/2 + 1/10 := by
  rw [split, weight, W.symm, Nat.add_comm 3 2]
  exact split23 h

private theorem split41 : split W 4 1 = u*(1 - 2*u) := by
  rw [split, weight, W.symm, Nat.add_comm 4 1]
  exact split14 h

private theorem split15 : split W 1 5 = 5*u*(1 - 2*u)/7 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_6, entry_0_4, h.first, h.second]
  linear_combination (5*(5*u - 17)/176) * h.cubic

private theorem split24 : split W 2 4 = (-8*u^2 + 8*u - 1)/7 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_6, entry_1_3, h.first, h.second]
  linear_combination ((10*u - 39)/88) * h.cubic

private theorem split33 : split W 3 3 = (90*u^2 - 75*u + 11)/35 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_6, h.first, h.second]
  linear_combination (3*(56 - 15*u)/176) * h.cubic

private theorem split42 : split W 4 2 = (-8*u^2 + 8*u - 1)/7 := by
  rw [split, weight, W.symm, Nat.add_comm 4 2]
  exact split24 h

private theorem split51 : split W 5 1 = 5*u*(1 - 2*u)/7 := by
  rw [split, weight, W.symm, Nat.add_comm 5 1]
  exact split15 h

private theorem split16 : split W 1 6 = (50*u^2 - 85*u + 16)/41 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_7, entry_0_5, h.first, h.second]
  linear_combination (175*(73 - 35*u)/14432) * h.cubic

private theorem split25 : split W 2 5 = (-1100*u^2 + 1050*u - 147)/287 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_7, entry_1_4, h.first, h.second]
  linear_combination (25*(385*u - 516)/7216) * h.cubic

private theorem split34 : split W 3 4 = (590*u^2 - 511*u + 74)/287 := by
  unfold split
  apply (div_eq_iff (scale_pos W _).ne').mpr
  norm_num [weight, scale_7, entry_2_3, h.first, h.second]
  linear_combination (25*(517 - 413*u)/14432) * h.cubic

private theorem split43 : split W 4 3 = (590*u^2 - 511*u + 74)/287 := by
  rw [split, weight, W.symm, Nat.add_comm 4 3]
  exact split34 h

private theorem split52 : split W 5 2 = (-1100*u^2 + 1050*u - 147)/287 := by
  rw [split, weight, W.symm, Nat.add_comm 5 2]
  exact split25 h

private theorem split61 : split W 6 1 = (50*u^2 - 85*u + 16)/41 := by
  rw [split, weight, W.symm, Nat.add_comm 6 1]
  exact split16 h

omit h in
private theorem clade10 : clade W 1 0 = 1 := by
  rw [clade]

omit h in
private theorem clade11 : clade W 1 1 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split11 (W:=W), clade10 (W:=W)]


omit h in
private theorem clade12 : clade W 1 2 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split12 (W:=W), split21 (W:=W), clade10 (W:=W), clade11 (W:=W)]


private theorem clade13 : clade W 1 3 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split13 h, split22 h, split31 h, clade10 (W:=W), clade11 (W:=W), clade12 (W:=W)]
  ring

private theorem clade14 : clade W 1 4 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split14 h, split23 h, split32 h, split41 h, clade10 (W:=W), clade11 (W:=W), clade12 (W:=W), clade13 h]
  ring

private theorem clade15 : clade W 1 5 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 5 1 = 5 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide, split15 h, split24 h, split33 h, split42 h, split51 h, clade10 (W:=W), clade11 (W:=W), clade12 (W:=W), clade13 h, clade14 h]
  ring

private theorem clade16 : clade W 1 6 = 1 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 6 1 = 6 by decide, show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide, split16 h, split25 h, split34 h, split43 h, split52 h, split61 h, clade10 (W:=W), clade11 (W:=W), clade12 (W:=W), clade13 h, clade14 h, clade15 h]
  ring

omit h in
private theorem clade20 : clade W 2 0 = 1 := by
  rw [clade]

omit h in
private theorem clade21 : clade W 2 1 = 1/3 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split21 (W:=W), clade20 (W:=W)]


private theorem clade22 : clade W 2 2 = (30*u^2 + 15*u + 19)/105 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split22 h, split31 h, clade20 (W:=W), clade21 (W:=W)]
  ring

private theorem clade23 : clade W 2 3 = 2*(-20*u^2 + 25*u - 1)/35 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split23 h, split32 h, split41 h, clade20 (W:=W), clade21 (W:=W), clade22 h]
  linear_combination (-3*(2*u + 3)/35) * h.cubic

private theorem clade24 : clade W 2 4 = (-60*u^2 + 54*u - 5)/21 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split24 h, split33 h, split42 h, split51 h, clade20 (W:=W), clade21 (W:=W), clade22 h, clade23 h]
  linear_combination (8*(14*u - 11)/245) * h.cubic

private theorem clade25 : clade W 2 5 = (-4500*u^2 + 2730*u - 251)/861 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 5 1 = 5 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide, split25 h, split34 h, split43 h, split52 h, split61 h, clade20 (W:=W), clade21 (W:=W), clade22 h, clade23 h, clade24 h]
  linear_combination (4*(1620*u - 253)/2009) * h.cubic

omit h in
private theorem clade30 : clade W 3 0 = 1 := by
  rw [clade]

private theorem clade31 : clade W 3 1 = (-30*u^2 - 15*u + 16)/70 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split31 h, clade30 (W:=W)]


private theorem clade32 : clade W 3 2 = (30*u^2 - 27*u + 5)/14 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split32 h, split41 h, clade30 (W:=W), clade31 h]
  linear_combination (3*(2*u + 3)/35) * h.cubic

private theorem clade33 : clade W 3 3 = (180*u^2 - 120*u + 19)/70 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split33 h, split42 h, split51 h, clade30 (W:=W), clade31 h, clade32 h]
  linear_combination (27*(1 - 14*u)/490) * h.cubic

private theorem clade34 : clade W 3 4 = (1020*u^2 - 258*u + 23)/287 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split34 h, split43 h, split52 h, split61 h, clade30 (W:=W), clade31 h, clade32 h, clade33 h]
  linear_combination (24*(109 - 1685*u)/10045) * h.cubic

omit h in
private theorem clade40 : clade W 4 0 = 1 := by
  rw [clade]

private theorem clade41 : clade W 4 1 = u*(1 - 2*u) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split41 h, clade40 (W:=W)]


private theorem clade42 : clade W 4 2 = (1 - 4*u)/7 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split42 h, split51 h, clade40 (W:=W), clade41 h]
  linear_combination (2*(2*u + 1)/7) * h.cubic

private theorem clade43 : clade W 4 3 = (62*u^2 - 499*u + 92)/287 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split43 h, split52 h, split61 h, clade40 (W:=W), clade41 h, clade42 h]
  linear_combination (30*(22*u - 1)/287) * h.cubic

omit h in
private theorem clade50 : clade W 5 0 = 1 := by
  rw [clade]

private theorem clade51 : clade W 5 1 = 5*u*(1 - 2*u)/7 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split51 h, clade50 (W:=W)]


private theorem clade52 : clade W 5 2 = (-420*u^2 + 550*u - 77)/287 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split52 h, split61 h, clade50 (W:=W), clade51 h]
  linear_combination (10*(7 - 10*u)/287) * h.cubic

omit h in
private theorem clade60 : clade W 6 0 = 1 := by
  rw [clade]

private theorem clade61 : clade W 6 1 = (50*u^2 - 85*u + 16)/41 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split61 h, clade60 (W:=W)]


omit h in
private theorem root111 : RootTest W 1 1 1 := by
  simp only [RootTest, Nat.reduceAdd, split12 (W:=W), split11 (W:=W), split21 (W:=W), clade11 (W:=W), clade12 (W:=W)]
  ring

private theorem root112 : RootTest W 1 1 2 := by
  simp only [RootTest, Nat.reduceAdd, split13 h, split12 (W:=W), split22 h, clade11 (W:=W), clade12 (W:=W), clade13 h]
  ring

private theorem root211 : RootTest W 2 1 1 := by
  simp only [RootTest, Nat.reduceAdd, split22 h, split11 (W:=W), split31 h, split13 h, clade21 (W:=W), clade22 h]
  ring

private theorem root113 : RootTest W 1 1 3 := by
  simp only [RootTest, Nat.reduceAdd, split14 h, split13 h, split23 h, clade11 (W:=W), clade13 h, clade14 h]
  linear_combination (3*(2*u + 3)/70) * h.cubic

private theorem root122 : RootTest W 1 2 2 := by
  simp only [RootTest, Nat.reduceAdd, split14 h, split22 h, split32 h, split23 h, clade12 (W:=W), clade14 h]
  linear_combination (-2*(2*u + 3)/35) * h.cubic

private theorem root212 : RootTest W 2 1 2 := by
  simp only [RootTest, Nat.reduceAdd, split23 h, split12 (W:=W), split32 h, split14 h, clade21 (W:=W), clade22 h, clade23 h]
  linear_combination (-(2*u + 3)/35) * h.cubic

private theorem root311 : RootTest W 3 1 1 := by
  simp only [RootTest, Nat.reduceAdd, split32 h, split11 (W:=W), split41 h, split14 h, clade31 h, clade32 h]
  linear_combination (3*(2*u + 3)/35) * h.cubic

private theorem root114 : RootTest W 1 1 4 := by
  simp only [RootTest, Nat.reduceAdd, split15 h, split14 h, split24 h, clade11 (W:=W), clade14 h, clade15 h]
  linear_combination ((2*u + 1)/7) * h.cubic

private theorem root123 : RootTest W 1 2 3 := by
  simp only [RootTest, Nat.reduceAdd, split15 h, split23 h, split33 h, split24 h, clade12 (W:=W), clade13 h, clade15 h]
  linear_combination (-(2*u + 1)/14) * h.cubic

private theorem root213 : RootTest W 2 1 3 := by
  simp only [RootTest, Nat.reduceAdd, split24 h, split13 h, split33 h, split15 h, clade21 (W:=W), clade23 h, clade24 h]
  linear_combination ((22*u - 31)/245) * h.cubic

private theorem root222 : RootTest W 2 2 2 := by
  simp only [RootTest, Nat.reduceAdd, split24 h, split22 h, split42 h, clade22 h, clade24 h]
  linear_combination (4*(2*u + 3)/245) * h.cubic

private theorem root312 : RootTest W 3 1 2 := by
  simp only [RootTest, Nat.reduceAdd, split33 h, split12 (W:=W), split42 h, split15 h, clade31 h, clade32 h, clade33 h]
  linear_combination (9*(1 - 14*u)/490) * h.cubic

private theorem root411 : RootTest W 4 1 1 := by
  simp only [RootTest, Nat.reduceAdd, split42 h, split11 (W:=W), split51 h, split15 h, clade41 h, clade42 h]
  linear_combination (2*(2*u + 1)/7) * h.cubic

private theorem root115 : RootTest W 1 1 5 := by
  simp only [RootTest, Nat.reduceAdd, split16 h, split15 h, split25 h, clade11 (W:=W), clade15 h, clade16 h]
  linear_combination (5*(7 - 10*u)/287) * h.cubic

private theorem root124 : RootTest W 1 2 4 := by
  simp only [RootTest, Nat.reduceAdd, split16 h, split24 h, split34 h, split25 h, clade12 (W:=W), clade14 h, clade16 h]
  linear_combination (8*(6 - 5*u)/287) * h.cubic

private theorem root133 : RootTest W 1 3 3 := by
  simp only [RootTest, Nat.reduceAdd, split16 h, split33 h, split43 h, split34 h, clade13 h, clade16 h]
  linear_combination (3*(30*u - 31)/287) * h.cubic

private theorem root214 : RootTest W 2 1 4 := by
  simp only [RootTest, Nat.reduceAdd, split25 h, split14 h, split34 h, split16 h, clade21 (W:=W), clade24 h, clade25 h]
  linear_combination (2*(1 - 90*u)/287) * h.cubic

private theorem root223 : RootTest W 2 2 3 := by
  simp only [RootTest, Nat.reduceAdd, split25 h, split23 h, split43 h, clade22 h, clade23 h, clade25 h]
  linear_combination ((6390*u - 541)/10045) * h.cubic

private theorem root313 : RootTest W 3 1 3 := by
  simp only [RootTest, Nat.reduceAdd, split34 h, split13 h, split43 h, split16 h, clade31 h, clade33 h, clade34 h]
  linear_combination (6*(485*u - 344)/10045) * h.cubic

private theorem root322 : RootTest W 3 2 2 := by
  simp only [RootTest, Nat.reduceAdd, split34 h, split22 h, split52 h, split25 h, clade32 h, clade34 h]
  linear_combination (8*(453 - 2170*u)/10045) * h.cubic

private theorem root412 : RootTest W 4 1 2 := by
  simp only [RootTest, Nat.reduceAdd, split43 h, split12 (W:=W), split52 h, split16 h, clade41 h, clade42 h, clade43 h]
  linear_combination (10*(22*u - 1)/287) * h.cubic

private theorem root511 : RootTest W 5 1 1 := by
  simp only [RootTest, Nat.reduceAdd, split52 h, split11 (W:=W), split61 h, split16 h, clade51 h, clade52 h]
  linear_combination (10*(7 - 10*u)/287) * h.cubic

private theorem sorted_tests {c i j : ℕ} (hc : 0<c) (hi : 0 < i) (hj : 0 < j)
    (order : i ≤ j) (bound : c+i+j ≤ 7) : RootTest W c i j := by
  have hc5 : c ≤ 5 := by omega
  have hi3 : i ≤ 3 := by omega
  have hj5 : j ≤ 5 := by omega
  interval_cases c <;> interval_cases i <;> interval_cases j <;> first | omega | exact root111 (W:=W) | exact root112 h | exact root211 h | exact root113 h | exact root122 h | exact root212 h | exact root311 h | exact root114 h | exact root123 h | exact root213 h | exact root222 h | exact root312 h | exact root411 h | exact root115 h | exact root124 h | exact root133 h | exact root214 h | exact root223 h | exact root313 h | exact root322 h | exact root412 h | exact root511 h

theorem threshold_seven_tests {c i j : ℕ} (hc : 0<c) (hi : 0 < i) (hj : 0 < j)
    (bound : c+i+j ≤ 7) : RootTest W c i j := by
  rcases le_total i j with le | le
  · exact sorted_tests h hc hi hj le bound
  · have e := sorted_tests h hc hj hi le (by omega : c+j+i ≤ 7)
    unfold RootTest at *
    have sym (a b : ℕ) : split W a b = split W b a := by
      unfold split weight
      rw [W.symm, Nat.add_comm a b]
    rw [Nat.add_comm j i, sym j i, sym (c+j) i, sym j (c+i)] at e
    linarith only [e]

end
end GroupElimination
