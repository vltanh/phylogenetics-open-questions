import StarLS.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace StarLS

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- Two disjoint, fully resolved split systems; even their complements are disjoint. -/
theorem split_systems_valid :
    resolved trueSplits ∧ resolved wrongSplits ∧
      (∀ a ∈ trueSplits, ∀ b ∈ wrongSplits, a ≠ b ∧ a ≠ Finset.univ \ b) := by
  simp only [resolved, trueSplits, wrongSplits, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, compatible, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.inter_eq_left]
  repeat' apply And.intro
  all_goals decide

theorem trees_positive (e : ℝ) (he : 0 < e) :
    positiveTree (trueTree e) ∧ positiveTree (wrongTree e) ∧
      leaves (trueTree e) = Finset.univ ∧ leaves (wrongTree e) = Finset.univ := by
  norm_num [trueTree, wrongTree, cherry, positiveTree, leaves, he] <;> decide

/-- The explicit split arrays are the actual leaf-to-leaf distances, off the diagonal. -/
theorem true_tree_distances (e : ℝ) (i j : Fin 8) (hij : i ≠ j) :
    treeDistance (trueTree e) i j = trueData e i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [trueTree, cherry, treeDistance, rootDistance, leaves,
      trueData, cut, trueCentral, trueTwigs] at * <;> ring

theorem wrong_tree_distances (e : ℝ) (i j : Fin 8) (hij : i ≠ j) :
    treeDistance (wrongTree e) i j = wrongData e i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [wrongTree, cherry, treeDistance, rootDistance, leaves,
      wrongData, cut, wrongCentral, wrongTwigs] at * <;> ring

/-- Complete square decomposition for every possible star, including signed pendant lengths. -/
theorem star_decomposition (e : ℝ) (p : Fin 8 → ℝ) :
    loss (trueData e) (star p) = starValue e +
      6 * (∑ i, (p i - starPendant e)^2) +
      (∑ i, (p i - starPendant e))^2 := by
  norm_num [loss, pairDot, star, trueData, cut, trueCentral, trueTwigs,
    starValue, starPendant, Fin.sum_univ_succ]
  ring

theorem star_minimum (e : ℝ) (p : Fin 8 → ℝ) :
    starValue e ≤ loss (trueData e) (star p) := by
  rw [star_decomposition]
  have h : 0 ≤ ∑ i : Fin 8, (p i - starPendant e)^2 := by
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [sq_nonneg (∑ i : Fin 8, (p i - starPendant e))]

theorem star_attainment (e : ℝ) :
    loss (trueData e) (star (fun _ => starPendant e)) = starValue e := by
  rw [star_decomposition]
  simp

theorem candidate_score (e : ℝ) :
    loss (trueData e) (wrongData e) = wrongValue e := by
  norm_num [loss, pairDot, trueData, wrongData, cut, trueCentral, wrongCentral,
    trueTwigs, wrongTwigs, wrongValue, Fin.sum_univ_succ]
  ring

theorem exact_improvement (e : ℝ) :
    loss (trueData e) (star (fun _ => starPendant e)) -
      loss (trueData e) (wrongData e) = improvement e := by
  rw [star_attainment, candidate_score]
  unfold starValue wrongValue improvement
  ring

theorem improvement_lower_bound (e : ℝ) (he : 0 ≤ e) (hsmall : e ≤ 1/16) :
    (5/112 : ℝ) ≤ improvement e := by
  unfold improvement
  have hprod := mul_nonneg he (sub_nonneg.mpr hsmall)
  nlinarith

/-- A positive-length wrong binary tree beats every star by a fixed positive margin. -/
theorem wrong_tree_beats_all_stars (e : ℝ) (he : 0 < e) (hsmall : e ≤ 1/16)
    (p : Fin 8 → ℝ) :
    positiveTree (trueTree e) ∧ positiveTree (wrongTree e) ∧
      loss (trueData e) (wrongData e) + 5/112 ≤ loss (trueData e) (star p) := by
  obtain ⟨ht, hw, _, _⟩ := trees_positive e he
  refine ⟨ht, hw, ?_⟩
  have hm := star_minimum e p
  have hg := improvement_lower_bound e (le_of_lt he) hsmall
  rw [candidate_score]
  have hi : starValue e - wrongValue e = improvement e := by
    unfold starValue wrongValue improvement
    ring
  linarith

/-- The claimed eight-taxon witness evaluated directly on the metric trees. -/
theorem metric_tree_counterexample (e : ℝ) (he : 0 < e) (hsmall : e ≤ 1/16)
    (p : Fin 8 → ℝ) :
    loss (treeDistance (trueTree e)) (treeDistance (wrongTree e)) + 5/112 ≤
      loss (treeDistance (trueTree e)) (star p) := by
  have hleft : loss (treeDistance (trueTree e)) (treeDistance (wrongTree e)) =
      loss (trueData e) (wrongData e) := by
    unfold loss pairDot
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp [h, true_tree_distances e i j h, wrong_tree_distances e i j h]
  have hright : loss (treeDistance (trueTree e)) (star p) =
      loss (trueData e) (star p) := by
    unfold loss pairDot
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [h]
    · simp [h, true_tree_distances e i j h]
  rw [hleft, hright]
  exact (wrong_tree_beats_all_stars e he hsmall p).2.2

/-- The exact open improvement condition for this entire algebraic family. -/
theorem improvement_iff (e : ℝ) :
    loss (trueData e) (wrongData e) <
      loss (trueData e) (star (fun _ => starPendant e)) ↔
      512*e^2-4*e-3 < 0 := by
  rw [candidate_score, star_attainment]
  unfold wrongValue starValue
  constructor <;> intro h <;> nlinarith

theorem rational_witness :
    starValue (1/100) = 30406/4375 ∧
    wrongValue (1/100) = 4277/625 ∧
    improvement (1/100) = 467/4375 := by
  norm_num [starValue, wrongValue, improvement]

end StarLS
