module
public import GroupElimination.Chart
import Mathlib.Tactic

public section
namespace GroupElimination

set_option maxHeartbeats 3000000

private theorem den_4 (W : Weights) : (W.q 1 1) - 2 ≠ 0 := by
  have hp := scale_pos W 2
  rw [scale_4] at hp
  intro h
  linarith only [hp, h]

private theorem den_5 (W : Weights) : (W.q 1 1) - 1 ≠ 0 := by
  have hp := scale_pos W 3
  rw [scale_5] at hp
  intro h
  linarith only [hp, h]

private theorem den_6 (W : Weights) : 9 * (W.q 1 1) - 2 * (W.q 2 2) - 6 ≠ 0 := by
  have hp := scale_pos W 4
  rw [scale_6] at hp
  intro h
  linarith only [hp, h]

private theorem den_6_1 (W : Weights) : (W.q 1 1) * 9 - 2 * (W.q 2 2) - 6 ≠ 0 := by
  intro h
  apply den_6 W
  linear_combination h

private theorem den_6_2 (W : Weights) : 9 * (W.q 1 1) - (W.q 2 2) * 2 - 6 ≠ 0 := by
  intro h
  apply den_6 W
  linear_combination h

private theorem den_6_3 (W : Weights) : (W.q 1 1) * 9 - (W.q 2 2) * 2 - 6 ≠ 0 := by
  intro h
  apply den_6 W
  linear_combination h

private theorem den_7 (W : Weights) : 2 * (W.q 1 1) - (W.q 2 2) - 1 ≠ 0 := by
  have hp := scale_pos W 5
  rw [scale_7] at hp
  intro h
  linarith only [hp, h]

private theorem den_7_1 (W : Weights) : (W.q 1 1) * 2 - (W.q 2 2) - 1 ≠ 0 := by
  intro h
  apply den_7 W
  linear_combination h

private theorem den_8 (W : Weights) : 10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4 ≠ 0 := by
  have hp := scale_pos W 6
  rw [scale_8] at hp
  intro h
  linarith only [hp, h]

private theorem den_8_1 (W : Weights) : (W.q 1 1) * 10 - 8 * (W.q 2 2) + (W.q 3 3) - 4 ≠ 0 := by
  intro h
  apply den_8 W
  linear_combination h

private theorem den_8_2 (W : Weights) : 10 * (W.q 1 1) - (W.q 2 2) * 8 + (W.q 3 3) - 4 ≠ 0 := by
  intro h
  apply den_8 W
  linear_combination h

private theorem den_8_3 (W : Weights) : (W.q 1 1) * 10 - (W.q 2 2) * 8 + (W.q 3 3) - 4 ≠ 0 := by
  intro h
  apply den_8 W
  linear_combination h

local macro "clear_small_denominators" w:term : tactic =>
  `(tactic| field_simp [den_4 $w, den_5 $w, den_6 $w, den_6_1 $w, den_6_2 $w, den_6_3 $w, den_7 $w, den_7_1 $w, den_8 $w, den_8_1 $w, den_8_2 $w, den_8_3 $w])

private theorem split_1_1 (W : Weights) : split W 1 1 = 1 := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_2, entry_0_0]

private theorem split_1_2 (W : Weights) : split W 1 2 = 1/3 := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_3, entry_0_1]

private theorem split_2_1 (W : Weights) : split W 2 1 = 1/3 := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_3, entry_1_0]

private theorem split_1_3 (W : Weights) : split W 1 3 = (2 * (W.q 1 1) - 1)/(2 * ((W.q 1 1) - 2)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_4, entry_0_2]

  clear_small_denominators W
  ring

private theorem split_2_2 (W : Weights) : split W 2 2 = -(W.q 1 1)/((W.q 1 1) - 2) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_4]

  clear_small_denominators W
  ring

private theorem split_3_1 (W : Weights) : split W 3 1 = (2 * (W.q 1 1) - 1)/(2 * ((W.q 1 1) - 2)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_4, entry_2_0]

  clear_small_denominators W
  ring

private theorem split_1_4 (W : Weights) : split W 1 4 = (3 * (W.q 1 1) - 1)/(5 * ((W.q 1 1) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_5, entry_0_3]

  clear_small_denominators W
  ring

private theorem split_2_3 (W : Weights) : split W 2 3 = -(W.q 1 1)/(5 * ((W.q 1 1) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_5, entry_1_2]

  clear_small_denominators W
  ring

private theorem split_3_2 (W : Weights) : split W 3 2 = -(W.q 1 1)/(5 * ((W.q 1 1) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_5, entry_2_1]

  clear_small_denominators W
  ring

private theorem split_4_1 (W : Weights) : split W 4 1 = (3 * (W.q 1 1) - 1)/(5 * ((W.q 1 1) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_5, entry_3_0]

  clear_small_denominators W
  ring

private theorem split_1_5 (W : Weights) : split W 1 5 = (4 * (W.q 1 1) - 2 * (W.q 2 2) - 1)/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_6, entry_0_4]

  clear_small_denominators W
  ring

private theorem split_2_4 (W : Weights) : split W 2 4 = -((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_6, entry_1_3]

  clear_small_denominators W
  ring

private theorem split_3_3 (W : Weights) : split W 3 3 = -2 * (W.q 2 2)/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_6]

  clear_small_denominators W
  ring

private theorem split_4_2 (W : Weights) : split W 4 2 = -((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_6, entry_3_1]

  clear_small_denominators W
  ring

private theorem split_5_1 (W : Weights) : split W 5 1 = (4 * (W.q 1 1) - 2 * (W.q 2 2) - 1)/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_6, entry_4_0]

  clear_small_denominators W
  ring

private theorem split_1_6 (W : Weights) : split W 1 6 = (5 * (W.q 1 1) - 5 * (W.q 2 2) - 1)/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_0_5]

  clear_small_denominators W
  ring

private theorem split_2_5 (W : Weights) : split W 2 5 = -((W.q 1 1) - 3 * (W.q 2 2))/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_1_4]

  clear_small_denominators W
  ring

private theorem split_3_4 (W : Weights) : split W 3 4 = -(W.q 2 2)/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_2_3]

  clear_small_denominators W
  ring

private theorem split_4_3 (W : Weights) : split W 4 3 = -(W.q 2 2)/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_3_2]

  clear_small_denominators W
  ring

private theorem split_5_2 (W : Weights) : split W 5 2 = -((W.q 1 1) - 3 * (W.q 2 2))/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_4_1]

  clear_small_denominators W
  ring

private theorem split_6_1 (W : Weights) : split W 6 1 = (5 * (W.q 1 1) - 5 * (W.q 2 2) - 1)/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_7, entry_5_0]

  clear_small_denominators W
  ring

private theorem split_1_7 (W : Weights) : split W 1 7 = (6 * (W.q 1 1) - 9 * (W.q 2 2) + 2 * (W.q 3 3) - 1)/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_0_6]

  clear_small_denominators W
  ring

private theorem split_2_6 (W : Weights) : split W 2 6 = -((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_1_5]

  clear_small_denominators W
  ring

private theorem split_3_5 (W : Weights) : split W 3 5 = -((W.q 2 2) - 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_2_4]

  clear_small_denominators W
  ring

private theorem split_4_4 (W : Weights) : split W 4 4 = -(W.q 3 3)/(10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8]

  clear_small_denominators W
  ring

private theorem split_5_3 (W : Weights) : split W 5 3 = -((W.q 2 2) - 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_4_2]

  clear_small_denominators W
  ring

private theorem split_6_2 (W : Weights) : split W 6 2 = -((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_5_1]

  clear_small_denominators W
  ring

private theorem split_7_1 (W : Weights) : split W 7 1 = (6 * (W.q 1 1) - 9 * (W.q 2 2) + 2 * (W.q 3 3) - 1)/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  unfold split
  apply (div_eq_iff (ne_of_gt (scale_pos W _))).2
  norm_num [weight, scale_8, entry_6_0]

  clear_small_denominators W
  ring

private theorem clade_2_0 (W : Weights) : clade W 2 0 = 1 := by
  rw [clade]

private theorem clade_2_1 (W : Weights) : clade W 2 1 = 1/3 := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_2_1, clade_2_0]

private theorem clade_2_2 (W : Weights) : clade W 2 2 = -((W.q 1 1) + 1)/(3 * ((W.q 1 1) - 2)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_2_2, split_3_1, clade_2_0, clade_2_1]

  clear_small_denominators W
  ring

private theorem clade_2_3 (W : Weights) : clade W 2 3 = -(5 * (W.q 1 1)^2 - 2 * (W.q 1 1) - 1)/(5 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split_2_3, split_3_2, split_4_1, clade_2_0, clade_2_1, clade_2_2]

  clear_small_denominators W
  ring

private theorem clade_2_4 (W : Weights) : clade W 2 4 = -(225 * (W.q 1 1)^3 - 50 * (W.q 1 1)^2 * (W.q 2 2) - 201 * (W.q 1 1)^2 + 18 * (W.q 1 1) * (W.q 2 2) + 36 * (W.q 1 1) - 16 * (W.q 2 2) + 12)/(15 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split_2_4, split_3_3, split_4_2, split_5_1, clade_2_0, clade_2_1, clade_2_2, clade_2_3]

  clear_small_denominators W
  ring

private theorem clade_2_5 (W : Weights) : clade W 2 5 = -(882 * (W.q 1 1)^4 - 637 * (W.q 1 1)^3 * (W.q 2 2) - 1041 * (W.q 1 1)^3 + 98 * (W.q 1 1)^2 * (W.q 2 2)^2 + 467 * (W.q 1 1)^2 * (W.q 2 2) + 471 * (W.q 1 1)^2 - 42 * (W.q 1 1) * (W.q 2 2)^2 - 302 * (W.q 1 1) * (W.q 2 2) - 48 * (W.q 1 1) + 112 * (W.q 2 2)^2 + 52 * (W.q 2 2) - 12)/(21 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 5 1 = 5 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide, split_2_5, split_3_4, split_4_3, split_5_2, split_6_1, clade_2_0, clade_2_1, clade_2_2, clade_2_3, clade_2_4]

  clear_small_denominators W
  ring

private theorem clade_2_6 (W : Weights) : clade W 2 6 = -(3780 * (W.q 1 1)^5 - 5754 * (W.q 1 1)^4 * (W.q 2 2) + 378 * (W.q 1 1)^4 * (W.q 3 3) - 5196 * (W.q 1 1)^4 + 2604 * (W.q 1 1)^3 * (W.q 2 2)^2 - 273 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) + 5689 * (W.q 1 1)^3 * (W.q 2 2) - 381 * (W.q 1 1)^3 * (W.q 3 3) + 3279 * (W.q 1 1)^3 - 336 * (W.q 1 1)^2 * (W.q 2 2)^3 + 42 * (W.q 1 1)^2 * (W.q 2 2)^2 * (W.q 3 3) - 1746 * (W.q 1 1)^2 * (W.q 2 2)^2 + 164 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) - 4061 * (W.q 1 1)^2 * (W.q 2 2) + 228 * (W.q 1 1)^2 * (W.q 3 3) - 927 * (W.q 1 1)^2 + 224 * (W.q 1 1) * (W.q 2 2)^3 - 28 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2578 * (W.q 1 1) * (W.q 2 2)^2 - 191 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 1214 * (W.q 1 1) * (W.q 2 2) - 75 * (W.q 1 1) * (W.q 3 3) + 60 * (W.q 1 1) - 784 * (W.q 2 2)^3 + 98 * (W.q 2 2)^2 * (W.q 3 3) - 524 * (W.q 2 2)^2 + 20 * (W.q 2 2) * (W.q 3 3) - 112 * (W.q 2 2) + 18 * (W.q 3 3) + 12)/(7 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 6 1 = 6 by decide, show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide, split_2_6, split_3_5, split_4_4, split_5_3, split_6_2, split_7_1, clade_2_0, clade_2_1, clade_2_2, clade_2_3, clade_2_4, clade_2_5]

  clear_small_denominators W
  ring

private theorem clade_3_0 (W : Weights) : clade W 3 0 = 1 := by
  rw [clade]

private theorem clade_3_1 (W : Weights) : clade W 3 1 = (2 * (W.q 1 1) - 1)/(2 * ((W.q 1 1) - 2)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_3_1, clade_3_0]

private theorem clade_3_2 (W : Weights) : clade W 3 2 = (5 * (W.q 1 1)^2 - 3 * (W.q 1 1) + 1)/(5 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_3_2, split_4_1, clade_3_0, clade_3_1]

  clear_small_denominators W
  ring

private theorem clade_3_3 (W : Weights) : clade W 3 3 = (90 * (W.q 1 1)^3 - 20 * (W.q 1 1)^2 * (W.q 2 2) - 57 * (W.q 1 1)^2 + 6 * (W.q 1 1) * (W.q 2 2) + 27 * (W.q 1 1) - 22 * (W.q 2 2) - 6)/(10 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split_3_3, split_4_2, split_5_1, clade_3_0, clade_3_1, clade_3_2]

  clear_small_denominators W
  ring

private theorem clade_3_4 (W : Weights) : clade W 3 4 = (630 * (W.q 1 1)^4 - 455 * (W.q 1 1)^3 * (W.q 2 2) - 408 * (W.q 1 1)^3 + 70 * (W.q 1 1)^2 * (W.q 2 2)^2 + 163 * (W.q 1 1)^2 * (W.q 2 2) + 222 * (W.q 1 1)^2 - 42 * (W.q 1 1) * (W.q 2 2)^2 - 454 * (W.q 1 1) * (W.q 2 2) - 78 * (W.q 1 1) + 224 * (W.q 2 2)^2 + 116 * (W.q 2 2) + 12)/(35 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split_3_4, split_4_3, split_5_2, split_6_1, clade_3_0, clade_3_1, clade_3_2, clade_3_3]

  clear_small_denominators W
  ring

private theorem clade_4_0 (W : Weights) : clade W 4 0 = 1 := by
  rw [clade]

private theorem clade_4_1 (W : Weights) : clade W 4 1 = (3 * (W.q 1 1) - 1)/(5 * ((W.q 1 1) - 1)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_4_1, clade_4_0]

private theorem clade_4_2 (W : Weights) : clade W 4 2 = (19 * (W.q 1 1)^2 - 2 * (W.q 1 1) * (W.q 2 2) - 9 * (W.q 1 1) - 6 * (W.q 2 2) + 2)/(5 * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, split_4_2, split_5_1, clade_4_0, clade_4_1]

  clear_small_denominators W
  ring

private theorem clade_4_3 (W : Weights) : clade W 4 3 = (204 * (W.q 1 1)^3 - 99 * (W.q 1 1)^2 * (W.q 2 2) - 111 * (W.q 1 1)^2 - 14 * (W.q 1 1) * (W.q 2 2)^2 - 123 * (W.q 1 1) * (W.q 2 2) + 39 * (W.q 1 1) + 98 * (W.q 2 2)^2 + 12 * (W.q 2 2) - 6)/(35 * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 3 1 = 3 by decide, split_4_3, split_5_2, split_6_1, clade_4_0, clade_4_1, clade_4_2]

  clear_small_denominators W
  ring

private theorem clade_4_4 (W : Weights) : clade W 4 4 = (1650 * (W.q 1 1)^4 - 1941 * (W.q 1 1)^3 * (W.q 2 2) + 102 * (W.q 1 1)^3 * (W.q 3 3) - 963 * (W.q 1 1)^3 + 186 * (W.q 1 1)^2 * (W.q 2 2)^2 - 67 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) - 1233 * (W.q 1 1)^2 * (W.q 2 2) + 207 * (W.q 1 1)^2 * (W.q 3 3) + 417 * (W.q 1 1)^2 + 336 * (W.q 1 1) * (W.q 2 2)^3 - 42 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2690 * (W.q 1 1) * (W.q 2 2)^2 - 149 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 150 * (W.q 1 1) * (W.q 2 2) - 243 * (W.q 1 1) * (W.q 3 3) - 108 * (W.q 1 1) - 1232 * (W.q 2 2)^3 + 154 * (W.q 2 2)^2 * (W.q 3 3) + 36 * (W.q 2 2)^2 - 64 * (W.q 2 2) * (W.q 3 3) + 102 * (W.q 3 3) + 12)/(35 * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) := by
  rw [clade]
  norm_num [Fin.sum_univ_succ, show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide, split_4_4, split_5_3, split_6_2, split_7_1, clade_4_0, clade_4_1, clade_4_2, clade_4_3]

  clear_small_denominators W
  ring

theorem test_six (W : Weights) (h : RootTest W 2 2 2) :
    -25 * (W.q 1 1)^4 + 17 * (W.q 1 1)^3 + 14 * (W.q 1 1)^2 * (W.q 2 2) - 2 * (W.q 1 1)^2 - 3 * (W.q 1 1) * (W.q 2 2) + (W.q 1 1) - 5 * (W.q 2 2) = 0 := by
  have e := h
  unfold RootTest at e
  simp only [Nat.reduceAdd, split_2_4, split_2_2, split_4_2, clade_2_2, clade_2_4] at e
  have z : -25 * (W.q 1 1)^4 + 17 * (W.q 1 1)^3 + 14 * (W.q 1 1)^2 * (W.q 2 2) - 2 * (W.q 1 1)^2 - 3 * (W.q 1 1) * (W.q 2 2) + (W.q 1 1) - 5 * (W.q 2 2) = ((-((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) * (-(W.q 1 1)/((W.q 1 1) - 2)) + (-((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) * (-((W.q 1 1) + 1)/(3 * ((W.q 1 1) - 2))) + (-((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) * (-((W.q 1 1) + 1)/(3 * ((W.q 1 1) - 2))) - (-(225 * (W.q 1 1)^3 - 50 * (W.q 1 1)^2 * (W.q 2 2) - 201 * (W.q 1 1)^2 + 18 * (W.q 1 1) * (W.q 2 2) + 36 * (W.q 1 1) - 16 * (W.q 2 2) + 12)/(15 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) * (-(W.q 1 1)/((W.q 1 1) - 2))) * (15 * ((W.q 1 1) - 2)^2 * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)/8) := by
    clear_small_denominators W
    ring
  rw [z, e, sub_self, zero_mul]

theorem test_seven (W : Weights) (h : RootTest W 3 2 2) :
    90 * (W.q 1 1)^5 - 20 * (W.q 1 1)^4 * (W.q 2 2) - 19 * (W.q 1 1)^4 - 156 * (W.q 1 1)^3 * (W.q 2 2) - 10 * (W.q 1 1)^3 + 24 * (W.q 1 1)^2 * (W.q 2 2)^2 + 100 * (W.q 1 1)^2 * (W.q 2 2) + 7 * (W.q 1 1)^2 + 20 * (W.q 1 1) * (W.q 2 2)^2 - 52 * (W.q 1 1) * (W.q 2 2) - 2 * (W.q 1 1) + 4 * (W.q 2 2)^2 + 12 * (W.q 2 2) = 0 := by
  have e := h
  unfold RootTest at e
  simp only [Nat.reduceAdd, split_3_4, split_2_2, split_5_2, split_2_5, clade_3_2, clade_3_4] at e
  have z : 90 * (W.q 1 1)^5 - 20 * (W.q 1 1)^4 * (W.q 2 2) - 19 * (W.q 1 1)^4 - 156 * (W.q 1 1)^3 * (W.q 2 2) - 10 * (W.q 1 1)^3 + 24 * (W.q 1 1)^2 * (W.q 2 2)^2 + 100 * (W.q 1 1)^2 * (W.q 2 2) + 7 * (W.q 1 1)^2 + 20 * (W.q 1 1) * (W.q 2 2)^2 - 52 * (W.q 1 1) * (W.q 2 2) - 2 * (W.q 1 1) + 4 * (W.q 2 2)^2 + 12 * (W.q 2 2) = ((-(W.q 2 2)/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1))) * (-(W.q 1 1)/((W.q 1 1) - 2)) + (-((W.q 1 1) - 3 * (W.q 2 2))/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1))) * ((5 * (W.q 1 1)^2 - 3 * (W.q 1 1) + 1)/(5 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1))) + (-((W.q 1 1) - 3 * (W.q 2 2))/(7 * (2 * (W.q 1 1) - (W.q 2 2) - 1))) * ((5 * (W.q 1 1)^2 - 3 * (W.q 1 1) + 1)/(5 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1))) - ((630 * (W.q 1 1)^4 - 455 * (W.q 1 1)^3 * (W.q 2 2) - 408 * (W.q 1 1)^3 + 70 * (W.q 1 1)^2 * (W.q 2 2)^2 + 163 * (W.q 1 1)^2 * (W.q 2 2) + 222 * (W.q 1 1)^2 - 42 * (W.q 1 1) * (W.q 2 2)^2 - 454 * (W.q 1 1) * (W.q 2 2) - 78 * (W.q 1 1) + 224 * (W.q 2 2)^2 + 116 * (W.q 2 2) + 12)/(35 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) * (-(W.q 1 1)/((W.q 1 1) - 2))) * (35 * ((W.q 1 1) - 2)^2 * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)/6) := by
    clear_small_denominators W
    ring
  rw [z, e, sub_self, zero_mul]

theorem test_eight_quartet (W : Weights) (h : RootTest W 4 2 2) :
    346 * (W.q 1 1)^5 - 179 * (W.q 1 1)^4 * (W.q 2 2) + 50 * (W.q 1 1)^4 * (W.q 3 3) - 43 * (W.q 1 1)^4 - 118 * (W.q 1 1)^3 * (W.q 2 2)^2 - 50 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) - 1178 * (W.q 1 1)^3 * (W.q 2 2) + 106 * (W.q 1 1)^3 * (W.q 3 3) - 48 * (W.q 1 1)^3 + 98 * (W.q 1 1)^2 * (W.q 2 2)^3 + 984 * (W.q 1 1)^2 * (W.q 2 2)^2 - 11 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) + 636 * (W.q 1 1)^2 * (W.q 2 2) - 129 * (W.q 1 1)^2 * (W.q 3 3) + 22 * (W.q 1 1)^2 - 294 * (W.q 1 1) * (W.q 2 2)^3 + 14 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 72 * (W.q 1 1) * (W.q 2 2)^2 - 107 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) - 182 * (W.q 1 1) * (W.q 2 2) + 71 * (W.q 1 1) * (W.q 3 3) - 4 * (W.q 1 1) - 84 * (W.q 2 2)^3 + 42 * (W.q 2 2)^2 * (W.q 3 3) - 56 * (W.q 2 2)^2 + 28 * (W.q 2 2) * (W.q 3 3) + 28 * (W.q 2 2) - 14 * (W.q 3 3) = 0 := by
  have e := h
  unfold RootTest at e
  simp only [Nat.reduceAdd, split_4_4, split_2_2, split_6_2, split_2_6, clade_4_2, clade_4_4] at e
  have z : 346 * (W.q 1 1)^5 - 179 * (W.q 1 1)^4 * (W.q 2 2) + 50 * (W.q 1 1)^4 * (W.q 3 3) - 43 * (W.q 1 1)^4 - 118 * (W.q 1 1)^3 * (W.q 2 2)^2 - 50 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) - 1178 * (W.q 1 1)^3 * (W.q 2 2) + 106 * (W.q 1 1)^3 * (W.q 3 3) - 48 * (W.q 1 1)^3 + 98 * (W.q 1 1)^2 * (W.q 2 2)^3 + 984 * (W.q 1 1)^2 * (W.q 2 2)^2 - 11 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) + 636 * (W.q 1 1)^2 * (W.q 2 2) - 129 * (W.q 1 1)^2 * (W.q 3 3) + 22 * (W.q 1 1)^2 - 294 * (W.q 1 1) * (W.q 2 2)^3 + 14 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 72 * (W.q 1 1) * (W.q 2 2)^2 - 107 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) - 182 * (W.q 1 1) * (W.q 2 2) + 71 * (W.q 1 1) * (W.q 3 3) - 4 * (W.q 1 1) - 84 * (W.q 2 2)^3 + 42 * (W.q 2 2)^2 * (W.q 3 3) - 56 * (W.q 2 2)^2 + 28 * (W.q 2 2) * (W.q 3 3) + 28 * (W.q 2 2) - 14 * (W.q 3 3) = ((-(W.q 3 3)/(10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) * (-(W.q 1 1)/((W.q 1 1) - 2)) + (-((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * ((19 * (W.q 1 1)^2 - 2 * (W.q 1 1) * (W.q 2 2) - 9 * (W.q 1 1) - 6 * (W.q 2 2) + 2)/(5 * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) + (-((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * ((19 * (W.q 1 1)^2 - 2 * (W.q 1 1) * (W.q 2 2) - 9 * (W.q 1 1) - 6 * (W.q 2 2) + 2)/(5 * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) - ((1650 * (W.q 1 1)^4 - 1941 * (W.q 1 1)^3 * (W.q 2 2) + 102 * (W.q 1 1)^3 * (W.q 3 3) - 963 * (W.q 1 1)^3 + 186 * (W.q 1 1)^2 * (W.q 2 2)^2 - 67 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) - 1233 * (W.q 1 1)^2 * (W.q 2 2) + 207 * (W.q 1 1)^2 * (W.q 3 3) + 417 * (W.q 1 1)^2 + 336 * (W.q 1 1) * (W.q 2 2)^3 - 42 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2690 * (W.q 1 1) * (W.q 2 2)^2 - 149 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 150 * (W.q 1 1) * (W.q 2 2) - 243 * (W.q 1 1) * (W.q 3 3) - 108 * (W.q 1 1) - 1232 * (W.q 2 2)^3 + 154 * (W.q 2 2)^2 * (W.q 3 3) + 36 * (W.q 2 2)^2 - 64 * (W.q 2 2) * (W.q 3 3) + 102 * (W.q 3 3) + 12)/(35 * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * (-(W.q 1 1)/((W.q 1 1) - 2))) * (35 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)/4) := by
    clear_small_denominators W
    ring
  rw [z, e, sub_self, zero_mul]

theorem test_eight_six (W : Weights) (h : RootTest W 2 2 4) :
    -20790 * (W.q 1 1)^6 + 61635 * (W.q 1 1)^5 * (W.q 2 2) + 15120 * (W.q 1 1)^5 * (W.q 3 3) + 22401 * (W.q 1 1)^5 - 71260 * (W.q 1 1)^4 * (W.q 2 2)^2 - 10920 * (W.q 1 1)^4 * (W.q 2 2) * (W.q 3 3) - 39033 * (W.q 1 1)^4 * (W.q 2 2) - 35478 * (W.q 1 1)^4 * (W.q 3 3) - 10953 * (W.q 1 1)^4 + 30660 * (W.q 1 1)^3 * (W.q 2 2)^3 + 1680 * (W.q 1 1)^3 * (W.q 2 2)^2 * (W.q 3 3) + 32798 * (W.q 1 1)^3 * (W.q 2 2)^2 + 27012 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) + 12936 * (W.q 1 1)^3 * (W.q 2 2) + 25884 * (W.q 1 1)^3 * (W.q 3 3) + 2322 * (W.q 1 1)^3 - 3920 * (W.q 1 1)^2 * (W.q 2 2)^4 - 9740 * (W.q 1 1)^2 * (W.q 2 2)^3 - 6696 * (W.q 1 1)^2 * (W.q 2 2)^2 * (W.q 3 3) - 28184 * (W.q 1 1)^2 * (W.q 2 2)^2 - 17817 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) + 90 * (W.q 1 1)^2 * (W.q 2 2) - 4131 * (W.q 1 1)^2 * (W.q 3 3) - 198 * (W.q 1 1)^2 + 1848 * (W.q 1 1) * (W.q 2 2)^4 + 336 * (W.q 1 1) * (W.q 2 2)^3 * (W.q 3 3) + 30396 * (W.q 1 1) * (W.q 2 2)^3 + 2574 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2806 * (W.q 1 1) * (W.q 2 2)^2 + 4521 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 102 * (W.q 1 1) * (W.q 2 2) - 2781 * (W.q 1 1) * (W.q 3 3) + 36 * (W.q 1 1) - 10696 * (W.q 2 2)^4 + 1008 * (W.q 2 2)^3 * (W.q 3 3) - 3772 * (W.q 2 2)^3 - 1254 * (W.q 2 2)^2 * (W.q 3 3) + 840 * (W.q 2 2)^2 + 60 * (W.q 2 2) * (W.q 3 3) - 324 * (W.q 2 2) + 882 * (W.q 3 3) = 0 := by
  have e := h
  unfold RootTest at e
  simp only [Nat.reduceAdd, split_2_6, split_2_4, split_4_4, clade_2_2, clade_2_4, clade_2_6] at e
  have z : -20790 * (W.q 1 1)^6 + 61635 * (W.q 1 1)^5 * (W.q 2 2) + 15120 * (W.q 1 1)^5 * (W.q 3 3) + 22401 * (W.q 1 1)^5 - 71260 * (W.q 1 1)^4 * (W.q 2 2)^2 - 10920 * (W.q 1 1)^4 * (W.q 2 2) * (W.q 3 3) - 39033 * (W.q 1 1)^4 * (W.q 2 2) - 35478 * (W.q 1 1)^4 * (W.q 3 3) - 10953 * (W.q 1 1)^4 + 30660 * (W.q 1 1)^3 * (W.q 2 2)^3 + 1680 * (W.q 1 1)^3 * (W.q 2 2)^2 * (W.q 3 3) + 32798 * (W.q 1 1)^3 * (W.q 2 2)^2 + 27012 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) + 12936 * (W.q 1 1)^3 * (W.q 2 2) + 25884 * (W.q 1 1)^3 * (W.q 3 3) + 2322 * (W.q 1 1)^3 - 3920 * (W.q 1 1)^2 * (W.q 2 2)^4 - 9740 * (W.q 1 1)^2 * (W.q 2 2)^3 - 6696 * (W.q 1 1)^2 * (W.q 2 2)^2 * (W.q 3 3) - 28184 * (W.q 1 1)^2 * (W.q 2 2)^2 - 17817 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) + 90 * (W.q 1 1)^2 * (W.q 2 2) - 4131 * (W.q 1 1)^2 * (W.q 3 3) - 198 * (W.q 1 1)^2 + 1848 * (W.q 1 1) * (W.q 2 2)^4 + 336 * (W.q 1 1) * (W.q 2 2)^3 * (W.q 3 3) + 30396 * (W.q 1 1) * (W.q 2 2)^3 + 2574 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2806 * (W.q 1 1) * (W.q 2 2)^2 + 4521 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 102 * (W.q 1 1) * (W.q 2 2) - 2781 * (W.q 1 1) * (W.q 3 3) + 36 * (W.q 1 1) - 10696 * (W.q 2 2)^4 + 1008 * (W.q 2 2)^3 * (W.q 3 3) - 3772 * (W.q 2 2)^3 - 1254 * (W.q 2 2)^2 * (W.q 3 3) + 840 * (W.q 2 2)^2 + 60 * (W.q 2 2) * (W.q 3 3) - 324 * (W.q 2 2) + 882 * (W.q 3 3) = ((-((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * (-((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)) + (-(W.q 3 3)/(10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)) * (-((W.q 1 1) + 1)/(3 * ((W.q 1 1) - 2))) + (-((W.q 1 1) - 4 * (W.q 2 2) + 2 * (W.q 3 3))/(2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * (-(225 * (W.q 1 1)^3 - 50 * (W.q 1 1)^2 * (W.q 2 2) - 201 * (W.q 1 1)^2 + 18 * (W.q 1 1) * (W.q 2 2) + 36 * (W.q 1 1) - 16 * (W.q 2 2) + 12)/(15 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) - (-(3780 * (W.q 1 1)^5 - 5754 * (W.q 1 1)^4 * (W.q 2 2) + 378 * (W.q 1 1)^4 * (W.q 3 3) - 5196 * (W.q 1 1)^4 + 2604 * (W.q 1 1)^3 * (W.q 2 2)^2 - 273 * (W.q 1 1)^3 * (W.q 2 2) * (W.q 3 3) + 5689 * (W.q 1 1)^3 * (W.q 2 2) - 381 * (W.q 1 1)^3 * (W.q 3 3) + 3279 * (W.q 1 1)^3 - 336 * (W.q 1 1)^2 * (W.q 2 2)^3 + 42 * (W.q 1 1)^2 * (W.q 2 2)^2 * (W.q 3 3) - 1746 * (W.q 1 1)^2 * (W.q 2 2)^2 + 164 * (W.q 1 1)^2 * (W.q 2 2) * (W.q 3 3) - 4061 * (W.q 1 1)^2 * (W.q 2 2) + 228 * (W.q 1 1)^2 * (W.q 3 3) - 927 * (W.q 1 1)^2 + 224 * (W.q 1 1) * (W.q 2 2)^3 - 28 * (W.q 1 1) * (W.q 2 2)^2 * (W.q 3 3) + 2578 * (W.q 1 1) * (W.q 2 2)^2 - 191 * (W.q 1 1) * (W.q 2 2) * (W.q 3 3) + 1214 * (W.q 1 1) * (W.q 2 2) - 75 * (W.q 1 1) * (W.q 3 3) + 60 * (W.q 1 1) - 784 * (W.q 2 2)^3 + 98 * (W.q 2 2)^2 * (W.q 3 3) - 524 * (W.q 2 2)^2 + 20 * (W.q 2 2) * (W.q 3 3) - 112 * (W.q 2 2) + 18 * (W.q 3 3) + 12)/(7 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6) * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4))) * (-((W.q 1 1) - 2 * (W.q 2 2))/(9 * (W.q 1 1) - 2 * (W.q 2 2) - 6))) * (105 * ((W.q 1 1) - 2) * ((W.q 1 1) - 1) * (2 * (W.q 1 1) - (W.q 2 2) - 1) * (9 * (W.q 1 1) - 2 * (W.q 2 2) - 6)^2 * (10 * (W.q 1 1) - 8 * (W.q 2 2) + (W.q 3 3) - 4)/2) := by
    clear_small_denominators W
    ring
  rw [z, e, sub_self, zero_mul]

end GroupElimination
