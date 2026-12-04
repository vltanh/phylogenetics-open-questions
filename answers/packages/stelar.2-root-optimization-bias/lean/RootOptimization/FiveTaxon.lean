import RootOptimization.FiveDefs

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RootOptimization

theorem pairWith_length (a : Tree (Fin 5)) (fs : Forest) :
    (pairWith a fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons b fs ih => simp [pairWith, ih]

theorem pairMerges_length (fs : Forest) : (pairMerges fs).length = fs.length.choose 2 := by
  induction fs with
  | nil => simp [pairMerges]
  | cons a fs ih =>
      simp only [pairMerges,List.length_append,List.length_map,pairWith_length,ih,List.length_cons]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Closed finite computation of every root-population law: masses are positive
or zero, all outputs use each of the five taxa once, and total mass is one. -/
theorem root_law_valid (i : Fin 9) (j : Fin 2) :
    (rootLaw 5 (leftForest i ++ rightForest j)).all (fun z => decide
      (0 ≤ z.2 ∧ z.1.leaves.Nodup ∧ z.1.leaves.toFinset = Finset.univ)) = true ∧
      rootMass i j = 1 := by
  revert i j
  decide +kernel

/-- Exact scores are evaluated on the literal genealogies and every edge root. -/
theorem root_gap_table (i : Fin 9) (j : Fin 2) : rootGap i j = rootGapTable i j := by
  revert i j
  decide +kernel

theorem left_mass (u x : ℝ) : ∑ i : Fin 9, leftWeight u x i = 1 := by
  simp [leftWeight, Fin.sum_univ_succ]
  ring

theorem right_mass (y : ℝ) : ∑ j : Fin 2, rightWeight y j = 1 := by
  simp [rightWeight, Fin.sum_univ_succ]

theorem left_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin 9) : 0 ≤ leftWeight u x i := by
  have hux : 0 ≤ 1 - u := by linarith
  have hxx : 0 ≤ 1 - x := by linarith
  have hx2 : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ 1 + x by linarith)]
  have hone : 0 ≤ x - x ^ 3 := by
    nlinarith [mul_nonneg hx hx2]
  have htwo : 0 ≤ 2 - 3 * x + x ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ x + 2 by linarith)]
  fin_cases i <;> simp [leftWeight] <;> positivity

theorem right_nonnegative (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : Fin 2) :
    0 ≤ rightWeight y j := by
  fin_cases j <;> simp [rightWeight] <;> linarith

theorem five_law_normalized (u x y : ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 2,
      leftWeight u x i * rightWeight y j * (rootMass i j : ℝ)) = 1 := by
  have hm : ∀ i j, (rootMass i j : ℝ) = 1 := by
    intro i j
    rw [(root_law_valid i j).2]
    norm_num
  simp_rw [hm, mul_one]
  calc
    (∑ i : Fin 9, ∑ j : Fin 2, leftWeight u x i * rightWeight y j) =
        ∑ i : Fin 9, leftWeight u x i * (∑ j : Fin 2, rightWeight y j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = 1 := by
      simp only [right_mass,mul_one]
      exact left_mass u x

theorem five_advantage (u x y : ℝ) :
    fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      (40 * x * y + u * (15 * x * y - 11 * x ^ 3 * y - 10)) / 15 := by
  have he : fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      ∑ i : Fin 9, ∑ j : Fin 2,
        leftWeight u x i * rightWeight y j * (rootGap i j : ℝ) := by
    simp [fiveExpected, rootGap, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  simp_rw [root_gap_table]
  norm_num [rootGapTable, leftWeight, rightWeight, Fin.sum_univ_succ]
  ring

theorem five_point_gap :
    fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveTruth = 3163 / 4800 := by
  rw [five_advantage]
  norm_num

end RootOptimization
