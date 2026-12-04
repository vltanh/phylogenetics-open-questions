import UMDCBias.FiveMatching

/-! Positive polynomial certificates for the complete five-taxon parameter
    classification. The split orderings and boundary were published by
    Allman--Degnan--Rhodes (2018); their UMDC consequences are proved here.
    Certificates use products of positive X,Y,Z and their complements. -/
namespace UMDCBias
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem five_shared_certificate (i j : Fin 15) :
    fiveShared i j = fiveSharedValues i j := by
  fin_cases i <;> fin_cases j <;> decide

lemma five_pseudo_difference (w : Fin 15 → ℝ) (i k : Fin 15) :
    fiveExpected w (fivePseudo i) - fiveExpected w (fivePseudo k) =
      ∑ j, w j * ((fiveShared k j : ℝ) - (fiveShared i j : ℝ)) := by
  rw [five_pseudo_expected, five_pseudo_expected]
  simp only [fivePairWeight, mul_sub, Finset.sum_sub_distrib]
  ring

lemma positive_power_lt_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (n : ℕ) (hn : 0 < n) : x^n < 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n; simpa using hx1
      · have hi := ih (Nat.pos_of_ne_zero hn0)
        calc
          x^(n+1) = x^n*x := pow_succ x n
          _ < 1*x := mul_lt_mul_of_pos_right hi hx
          _ < 1 := by simpa using hx1

/-- Full support of the displayed law on all positive finite branch lengths. -/
theorem lawC_positive {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (j : Fin 15) : 0 < lawC X Y Z j := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases j
  · have he : lawC X Y Z 0 = (1-X)*(1-Y)^3*(1-(Z^6)) + (1-X)*(1-Y)^3*(Z^6) + (7/3:ℝ)*(1-X)*Y*(1-Y)^2*(1-(Z^6)) + (7/3:ℝ)*(1-X)*Y*(1-Y)^2*(Z^6) + (5/3:ℝ)*(1-X)*Y^2*(1-Y)*(1-(Z^6)) + (5/3:ℝ)*(1-X)*Y^2*(1-Y)*(Z^6) + (1/3:ℝ)*(1-X)*Y^3*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y^3*(Z^6) + (1/3:ℝ)*X*(1-Y)^3*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)^3*(Z^6) + (2/3:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (2/3:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 0
    rw [he]
    positivity
  · have he : lawC X Y Z 1 = (1/3:ℝ)*(1-X)*Y*(1-Y)^2*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y*(1-Y)^2*(Z^6) + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*(1-(Z^6)) + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*(Z^6) + (1/3:ℝ)*(1-X)*Y^3*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y^3*(Z^6) + (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 1
    rw [he]
    positivity
  · have he : lawC X Y Z 2 = (1/3:ℝ)*(1-X)*Y*(1-Y)^2*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y*(1-Y)^2*(Z^6) + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*(1-(Z^6)) + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*(Z^6) + (1/3:ℝ)*(1-X)*Y^3*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y^3*(Z^6) + (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/9:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 2
    rw [he]
    positivity
  · have he : lawC X Y Z 3 = (1/3:ℝ)*X*(1-Y)^3*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)^3*(Z^6) + (2/3:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (2/3:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 3
    rw [he]
    positivity
  · have he : lawC X Y Z 4 = (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 4
    rw [he]
    positivity
  · have he : lawC X Y Z 5 = (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/9:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 5
    rw [he]
    positivity
  · have he : lawC X Y Z 6 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 6
    rw [he]
    positivity
  · have he : lawC X Y Z 7 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 7
    rw [he]
    positivity
  · have he : lawC X Y Z 8 = (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/9:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 8
    rw [he]
    positivity
  · have he : lawC X Y Z 9 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 9
    rw [he]
    positivity
  · have he : lawC X Y Z 10 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 10
    rw [he]
    positivity
  · have he : lawC X Y Z 11 = (1/6:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (1/6:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 11
    rw [he]
    positivity
  · have he : lawC X Y Z 12 = (1/3:ℝ)*X*(1-Y)^3*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)^3*(Z^6) + (2/3:ℝ)*X*Y*(1-Y)^2*(1-(Z^6)) + (2/3:ℝ)*X*Y*(1-Y)^2*(Z^6) + (1/3:ℝ)*X*Y^2*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*Y^2*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 12
    rw [he]
    positivity
  · have he : lawC X Y Z 13 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 13
    rw [he]
    positivity
  · have he : lawC X Y Z 14 = (1/18:ℝ)*X*Y^3*(1-(Z^6)) + (1/15:ℝ)*X*Y^3*(Z^6) := by
      norm_num [lawC]
      <;> ring
    change 0 < lawC X Y Z 14
    rw [he]
    positivity

/-- Full support of the displayed law on all positive finite branch lengths. -/
theorem lawB_positive {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (j : Fin 15) : 0 < lawB X Y Z j := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases j
  · have he : lawB X Y Z 0 = (1-X)*(1-Y)^3*(1-Z) + (1-X)*(1-Y)^3*Z + 3*(1-X)*Y*(1-Y)^2*(1-Z) + (7/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + 3*(1-X)*Y^2*(1-Y)*(1-Z) + (5/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + (1-X)*Y^3*(1-Z) + (1/3:ℝ)*(1-X)*Y^3*Z + (1/3:ℝ)*X*(1-Y)^3*(1-Z) + (1/3:ℝ)*X*(1-Y)^3*Z + X*Y*(1-Y)^2*(1-Z) + (2/3:ℝ)*X*Y*(1-Y)^2*Z + X*Y^2*(1-Y)*(1-Z) + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/3:ℝ)*X*Y^3*(1-Z) + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 0
    rw [he]
    positivity
  · have he : lawB X Y Z 1 = (1/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + (1/3:ℝ)*(1-X)*Y^3*Z + (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 1
    rw [he]
    positivity
  · have he : lawB X Y Z 2 = (1/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + (2/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + (1/3:ℝ)*(1-X)*Y^3*Z + (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 2
    rw [he]
    positivity
  · have he : lawB X Y Z 3 = (1/3:ℝ)*X*(1-Y)^3*(1-Z) + (1/3:ℝ)*X*(1-Y)^3*Z + X*Y*(1-Y)^2*(1-Z) + (2/3:ℝ)*X*Y*(1-Y)^2*Z + X*Y^2*(1-Y)*(1-Z) + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/3:ℝ)*X*Y^3*(1-Z) + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 3
    rw [he]
    positivity
  · have he : lawB X Y Z 4 = (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 4
    rw [he]
    positivity
  · have he : lawB X Y Z 5 = (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 5
    rw [he]
    positivity
  · have he : lawB X Y Z 6 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 6
    rw [he]
    positivity
  · have he : lawB X Y Z 7 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 7
    rw [he]
    positivity
  · have he : lawB X Y Z 8 = (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 8
    rw [he]
    positivity
  · have he : lawB X Y Z 9 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 9
    rw [he]
    positivity
  · have he : lawB X Y Z 10 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 10
    rw [he]
    positivity
  · have he : lawB X Y Z 11 = (1/6:ℝ)*X*Y*(1-Y)^2*Z + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 11
    rw [he]
    positivity
  · have he : lawB X Y Z 12 = (1/3:ℝ)*X*(1-Y)^3*(1-Z) + (1/3:ℝ)*X*(1-Y)^3*Z + X*Y*(1-Y)^2*(1-Z) + (2/3:ℝ)*X*Y*(1-Y)^2*Z + X*Y^2*(1-Y)*(1-Z) + (1/3:ℝ)*X*Y^2*(1-Y)*Z + (1/3:ℝ)*X*Y^3*(1-Z) + (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 12
    rw [he]
    positivity
  · have he : lawB X Y Z 13 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 13
    rw [he]
    positivity
  · have he : lawB X Y Z 14 = (1/15:ℝ)*X*Y^3*Z := by
      norm_num [lawB]
      <;> ring
    change 0 < lawB X Y Z 14
    rw [he]
    positivity

/-- Full support of the displayed law on all positive finite branch lengths. -/
theorem lawP_positive {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (j : Fin 15) : 0 < lawP X Y Z j := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases j
  · have he : lawP X Y Z 0 = (1-X)*(1-Y)*(1-(Z^6)) + (1-X)*(1-Y)*(Z^6) + (1/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y*(Z^6) + (1/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)*(Z^6) + (1/9:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 0
    rw [he]
    positivity
  · have he : lawP X Y Z 1 = (1/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 1
    rw [he]
    positivity
  · have he : lawP X Y Z 2 = (1/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (1/3:ℝ)*(1-X)*Y*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 2
    rw [he]
    positivity
  · have he : lawP X Y Z 3 = (1/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 3
    rw [he]
    positivity
  · have he : lawP X Y Z 4 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 4
    rw [he]
    positivity
  · have he : lawP X Y Z 5 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 5
    rw [he]
    positivity
  · have he : lawP X Y Z 6 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 6
    rw [he]
    positivity
  · have he : lawP X Y Z 7 = (1/9:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 7
    rw [he]
    positivity
  · have he : lawP X Y Z 8 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 8
    rw [he]
    positivity
  · have he : lawP X Y Z 9 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 9
    rw [he]
    positivity
  · have he : lawP X Y Z 10 = (1/9:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 10
    rw [he]
    positivity
  · have he : lawP X Y Z 11 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 11
    rw [he]
    positivity
  · have he : lawP X Y Z 12 = (1/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (1/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 12
    rw [he]
    positivity
  · have he : lawP X Y Z 13 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 13
    rw [he]
    positivity
  · have he : lawP X Y Z 14 = (1/18:ℝ)*X*Y*(1-(Z^6)) + (1/15:ℝ)*X*Y*(Z^6) := by
      norm_num [lawP]
      <;> ring
    change 0 < lawP X Y Z 14
    rw [he]
    positivity

/-- Every omitted pseudocaterpillar is strictly worse than a retained one. -/
theorem five_C_other_gap {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (i : Fin 15) (hi0 : i ≠ 0) (hi2 : i ≠ 2) :
    min (fiveExpected (lawC X Y Z) (fivePseudo 0))
        (fiveExpected (lawC X Y Z) (fivePseudo 2)) <
      fiveExpected (lawC X Y Z) (fivePseudo i) := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases i
  · exact (hi0 rfl).elim
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 1) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)^3 + 2*(1-X)*Y*(1-Y)^2 + (1-X)*Y^2*(1-Y) + X*(1-Y)^3 + (11/6:ℝ)*X*Y*(1-Y)^2 + (2/3:ℝ)*X*Y^2*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 1) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · exact (hi2 rfl).elim
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 3) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          (1-X) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 3) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 4) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3 + (16/3:ℝ)*(1-X)*Y*(1-Y)^2 + (14/3:ℝ)*(1-X)*Y^2*(1-Y) + (4/3:ℝ)*(1-X)*Y^3 + X*(1-Y)^3 + (11/6:ℝ)*X*Y*(1-Y)^2 + (2/3:ℝ)*X*Y^2*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 4) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 5) -
          fiveExpected (lawC X Y Z) (fivePseudo 2) =
          (1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 5) -
        fiveExpected (lawC X Y Z) (fivePseudo 2) := by
      rw [he]
      positivity
    have hm := min_le_right (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 6) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 6) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 7) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 7) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 8) -
          fiveExpected (lawC X Y Z) (fivePseudo 2) =
          (1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 8) -
        fiveExpected (lawC X Y Z) (fivePseudo 2) := by
      rw [he]
      positivity
    have hm := min_le_right (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 9) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 9) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 10) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 10) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 11) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3 + (16/3:ℝ)*(1-X)*Y*(1-Y)^2 + (14/3:ℝ)*(1-X)*Y^2*(1-Y) + (4/3:ℝ)*(1-X)*Y^3 + X*(1-Y)^3 + (11/6:ℝ)*X*Y*(1-Y)^2 + (2/3:ℝ)*X*Y^2*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 11) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 12) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          (1-X) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 12) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 13) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 13) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)
  · have he : fiveExpected (lawC X Y Z) (fivePseudo 14) -
          fiveExpected (lawC X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawC, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawC X Y Z) (fivePseudo 14) -
        fiveExpected (lawC X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    have hm := min_le_left (fiveExpected (lawC X Y Z) (fivePseudo 0))
      (fiveExpected (lawC X Y Z) (fivePseudo 2))
    exact lt_of_le_of_lt hm (sub_pos.mp hp)

/-- Every omitted pseudocaterpillar is strictly worse than a retained one. -/
theorem five_B_other_gap {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (i : Fin 15) (hi0 : i ≠ 0) :
    fiveExpected (lawB X Y Z) (fivePseudo 0) <
      fiveExpected (lawB X Y Z) (fivePseudo i) := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases i
  · exact (hi0 rfl).elim
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 1) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)^3*(1-Z) + (1-X)*(1-Y)^3*Z + 3*(1-X)*Y*(1-Y)^2*(1-Z) + 2*(1-X)*Y*(1-Y)^2*Z + 3*(1-X)*Y^2*(1-Y)*(1-Z) + (1-X)*Y^2*(1-Y)*Z + (1-X)*Y^3*(1-Z) + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 1) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 2) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)^3*(1-Z) + (1-X)*(1-Y)^3*Z + 3*(1-X)*Y*(1-Y)^2*(1-Z) + 2*(1-X)*Y*(1-Y)^2*Z + 3*(1-X)*Y^2*(1-Y)*(1-Z) + (1-X)*Y^2*(1-Y)*Z + (1-X)*Y^3*(1-Z) + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 2) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 3) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          (1-X) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 3) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 4) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3*(1-Z) + 2*(1-X)*(1-Y)^3*Z + 6*(1-X)*Y*(1-Y)^2*(1-Z) + (16/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + 6*(1-X)*Y^2*(1-Y)*(1-Z) + (14/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + 2*(1-X)*Y^3*(1-Z) + (4/3:ℝ)*(1-X)*Y^3*Z + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 4) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 5) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3*(1-Z) + 2*(1-X)*(1-Y)^3*Z + 6*(1-X)*Y*(1-Y)^2*(1-Z) + (16/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + 6*(1-X)*Y^2*(1-Y)*(1-Z) + (14/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + 2*(1-X)*Y^3*(1-Z) + (4/3:ℝ)*(1-X)*Y^3*Z + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 5) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 6) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 6) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 7) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (4/3:ℝ)*(1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 7) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 8) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3*(1-Z) + 2*(1-X)*(1-Y)^3*Z + 6*(1-X)*Y*(1-Y)^2*(1-Z) + (16/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + 6*(1-X)*Y^2*(1-Y)*(1-Z) + (14/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + 2*(1-X)*Y^3*(1-Z) + (4/3:ℝ)*(1-X)*Y^3*Z + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 8) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 9) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 9) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 10) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (4/3:ℝ)*(1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 10) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 11) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)^3*(1-Z) + 2*(1-X)*(1-Y)^3*Z + 6*(1-X)*Y*(1-Y)^2*(1-Z) + (16/3:ℝ)*(1-X)*Y*(1-Y)^2*Z + 6*(1-X)*Y^2*(1-Y)*(1-Z) + (14/3:ℝ)*(1-X)*Y^2*(1-Y)*Z + 2*(1-X)*Y^3*(1-Z) + (4/3:ℝ)*(1-X)*Y^3*Z + X*(1-Y)^3*(1-Z) + X*(1-Y)^3*Z + 3*X*Y*(1-Y)^2*(1-Z) + (11/6:ℝ)*X*Y*(1-Y)^2*Z + 3*X*Y^2*(1-Y)*(1-Z) + (2/3:ℝ)*X*Y^2*(1-Y)*Z + X*Y^3*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 11) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 12) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          (1-X) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 12) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 13) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 13) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawB X Y Z) (fivePseudo 14) -
          fiveExpected (lawB X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-Z) + 2*(1-X)*(1-Y)*Z + 2*(1-X)*Y*(1-Z) + (1-X)*Y*Z + (4/3:ℝ)*X*(1-Y)*(1-Z) + (4/3:ℝ)*X*(1-Y)*Z + (4/3:ℝ)*X*Y*(1-Z) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawB, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawB X Y Z) (fivePseudo 14) -
        fiveExpected (lawB X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp

/-- Every omitted pseudocaterpillar is strictly worse than a retained one. -/
theorem five_P_other_gap {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (i : Fin 15) (hi0 : i ≠ 0) :
    fiveExpected (lawP X Y Z) (fivePseudo 0) <
      fiveExpected (lawP X Y Z) (fivePseudo i) := by
  have hXC : 0 < 1-X := sub_pos.mpr hX1
  have hYC : 0 < 1-Y := sub_pos.mpr hY1
  have hZC : 0 < 1-Z := sub_pos.mpr hZ1
  have hZ6 : 0 < Z^6 := pow_pos hZ 6
  have hZ6C : 0 < 1-Z^6 := sub_pos.mpr (positive_power_lt_one hZ hZ1 6 (by decide))
  fin_cases i
  · exact (hi0 rfl).elim
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 1) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)*(1-(Z^6)) + (1-X)*(1-Y)*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 1) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 2) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)*(1-(Z^6)) + (1-X)*(1-Y)*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 2) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 3) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)*(1-(Z^6)) + (1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 3) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 4) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (4/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (4/3:ℝ)*(1-X)*Y*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 4) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 5) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (4/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (4/3:ℝ)*(1-X)*Y*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 5) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 6) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (4/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (4/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 6) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 7) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 7) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 8) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (4/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (4/3:ℝ)*(1-X)*Y*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 8) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 9) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (4/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (4/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 9) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 10) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y) + (4/3:ℝ)*(1-X)*Y + (4/3:ℝ)*X*(1-Y) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 10) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 11) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (4/3:ℝ)*(1-X)*Y*(1-(Z^6)) + (4/3:ℝ)*(1-X)*Y*(Z^6) + X*(1-Y)*(1-(Z^6)) + X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 11) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 12) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          (1-X)*(1-Y)*(1-(Z^6)) + (1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 12) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 13) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (4/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (4/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 13) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp
  · have he : fiveExpected (lawP X Y Z) (fivePseudo 14) -
          fiveExpected (lawP X Y Z) (fivePseudo 0) =
          2*(1-X)*(1-Y)*(1-(Z^6)) + 2*(1-X)*(1-Y)*(Z^6) + (1-X)*Y*(1-(Z^6)) + (1-X)*Y*(Z^6) + (4/3:ℝ)*X*(1-Y)*(1-(Z^6)) + (4/3:ℝ)*X*(1-Y)*(Z^6) + (1/18:ℝ)*X*Y*(1-(Z^6)) := by
      rw [five_pseudo_difference]
      simp_rw [five_shared_certificate]
      norm_num [fiveSharedValues, lawP, Fin.sum_univ_succ]
      <;> ring
    have hp : 0 < fiveExpected (lawP X Y Z) (fivePseudo 14) -
        fiveExpected (lawP X Y Z) (fivePseudo 0) := by
      rw [he]
      positivity
    exact sub_pos.mp hp

theorem five_boundary_identity (X Y Z : ℝ) :
    fiveExpected (lawC X Y Z) (fivePseudo 2) -
      fiveExpected (lawC X Y Z) (fivePseudo 0) = fiveBoundary X Y Z / 18 := by
  rw [five_pseudo_difference]
  simp_rw [five_shared_certificate]
  norm_num [fiveSharedValues, lawC, fiveBoundary, Fin.sum_univ_succ]
  <;> ring

theorem lawP_normalize (X Y Z : ℝ) : (∑ j, lawP X Y Z j) = 1 := by
  norm_num [lawP, Fin.sum_univ_succ]
  <;> ring

end UMDCBias
