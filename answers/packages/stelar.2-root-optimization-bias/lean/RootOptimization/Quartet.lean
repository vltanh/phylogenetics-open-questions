import RootOptimization.Defs

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RootOptimization

/-- Direct evaluation on literal trees; no score table is an input assumption. -/
theorem best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    best q r g = if q = g then 4 else if r = 0 then 1 else 3 := by
  revert q r g
  decide

/-- Recursive edge-root enumeration gives exactly the same optimum. -/
theorem raw_best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    optimizedScore2 (quartet q r) (quartet g 0) = 2 * best q r g := by
  revert q r g
  decide

theorem quartet_leaves (q : Fin 3) (r : Fin 5) :
    (quartet q r).leaves.toFinset = Finset.univ ∧
      (quartet q r).leaves.Nodup := by
  revert q r
  decide

theorem quartet_score2 (q g : Fin 3) (r s : Fin 5) :
    score2 (quartet q r) (quartet g s) =
      2 * quartetScore (quartet q r) (quartet g s) := by
  revert q g r s
  decide

theorem best_le_four (q g : Fin 3) (r : Fin 5) : best q r g ≤ 4 := by
  rw [best_table]
  split_ifs <;> omega

theorem best_balanced (q g : Fin 3) : best q 0 g = 1 + 3 * if g = q then 1 else 0 := by
  rw [best_table]
  by_cases h : q = g
  · subst g; simp
  · simp [h, Ne.symm h]

theorem best_pendant (q g : Fin 3) (r : Fin 5) (hr : r ≠ 0) :
    best q r g = 3 + if g = q then 1 else 0 := by
  rw [best_table]
  by_cases h : q = g
  · subst g; simp
  · simp [h, Ne.symm h, hr]

/-- The expanded-block quartet formulas are derived from the same literal trees. -/
theorem weighted_balanced (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 0 g = if g = 0 then 3 * a + 1 else a := by
  fin_cases g <;>
    simp [weightedBest, weightedScore, agreement, quartet, quartetOrder, triple,
      Tree.displays, Tree.contains, listMax, Fin.sum_univ_succ, List.ofFn_succ] <;> omega

theorem weighted_pendant (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 1 g = if g = 0 then 3 * a + 1 else 3 * a := by
  fin_cases g <;>
    simp [weightedBest, weightedScore, agreement, quartet, quartetOrder, triple,
      Tree.displays, Tree.contains, listMax, Fin.sum_univ_succ, List.ofFn_succ] <;> omega

theorem weighted_gap (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 1 g = weightedBest a 0 g + (if g = 0 then 0 else 2 * a) := by
  rw [weighted_balanced a ha, weighted_pendant a ha]
  split_ifs <;> omega

end RootOptimization
