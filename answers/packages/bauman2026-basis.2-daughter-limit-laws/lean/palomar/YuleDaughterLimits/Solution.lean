import YuleDaughterLimits.Main

set_option autoImplicit false

open scoped BigOperators

namespace YuleDaughterLimitsChallenge

open YuleDaughterLimits

theorem solve_transfer (a x : ℕ → ℝ) (ha : a 1 = 0) (hx : x 1 = 0)
    (recurrence : ∀ n ≥ 2, x n = a n + 2 * splitAverage n x) :
    ∀ n ≥ 1, x n = transfer a n :=
  YuleDaughterLimits.solve_transfer a x ha hx recurrence

theorem expectation_split (trees : ShapeIndex) (n : ℕ) (f : Tree → ℝ) (hn : 2 ≤ n) :
    expectation trees n f =
      splitAverage n (fun i => ∑ l ∈ trees.shapes i, ∑ r ∈ trees.shapes (n - i),
        l.weight * r.weight * f (.node l r)) :=
  YuleDaughterLimits.expectation_split trees n f hn

theorem expectation_one (trees : ShapeIndex) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (fun _ => 1) = 1 :=
  YuleDaughterLimits.expectation_one trees n hn

theorem expectation_total (trees : ShapeIndex) (g : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (Tree.total g) = mean g n :=
  YuleDaughterLimits.expectation_total trees g n hn

theorem covariance_total (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 1 ≤ n) :
    covariance trees n g k = transfer (rootCovariance g k) n :=
  YuleDaughterLimits.covariance_total trees g k n hn

theorem transfer_tail (b : ℕ → ℝ) (t : ℕ) (K : ℝ) (ht : 1 ≤ t)
    (tail : ∀ m > t, b m = K / ((m : ℝ) - 1)) (n : ℕ) (hn : t < n) :
    transfer b n = n *
      ((∑ m ∈ Finset.Icc 2 t, 2*b m/((m : ℝ)*(m+1))) + K/((t : ℝ)*(t+1))) :=
  YuleDaughterLimits.transfer_tail b t K ht tail n hn

theorem four_leaves (trees : ShapeIndex) :
    covariance trees 4 (daughter (1, 2)) (daughter (1, 3)) = 2 / 9 :=
  YuleDaughterLimits.four_leaves trees

end YuleDaughterLimitsChallenge
