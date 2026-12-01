module
public import SharpSmall.Results
public section
namespace SharpSmallChallenge
open Finset
open scoped Classical BigOperators
open SharpSmall

/-- Lemma 1, reduction to at most two positive internal root children. -/
theorem two_smallest_exchange (u v s x : ℝ) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hs : 0 ≤ s ∧ s ≤ 2/3) (hx : 0 ≤ x ∧ x ≤ s) :
    excess u x + excess v (s-x) ≤ max (excess u s) (excess v s) := by
  exact SharpSmall.two_smallest_exchange u v s x hu hv hs hx

/-- Lemma 2, optimal unary and binary attachment masses. -/
theorem unary_binary (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z =
      (Real.sqrt (1-excess (a⁻¹^2) x))⁻¹} (unary a) ∧
    IsLeast {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z=x^3/a^2+(1-x)^3/b^2} ((a+b)⁻¹^2) := by
  exact SharpSmall.unary_binary a b ha hb

/-- Theorem 3, exact global capacity among all rooted skeletons within the budget. -/
theorem sharp_capacity (q : ℕ) (hq : 1 ≤ q) :
    IsGreatest (capacities q) (sharpC q) := by
  exact SharpSmall.sharp_capacity q hq

/-- Theorem 3, equality forces a binary skeleton and at most one terminal unary extension. -/
theorem equality_shape (q : ℕ) (hq : 1 ≤ q) (S : Skeleton) (w : ℕ → ℝ)
    (hv : S.valid) (bound : S.q ≤ q) (hw : simplex S w) (he : capacity S w = sharpC q) :
    shapeExtremal S q := by
  exact SharpSmall.equality_shape q hq S w hv bound hw he

/-- Theorem 4, sampling comparison against the full finite profile. -/
theorem finite_sandwich (n q : ℕ) (hq : 2 ≤ q) (hn : q<n) :
    ratio q ≤ fraction n q ∧ fraction n q ≤ ratio q * n^3 / ((n : ℝ)*(n-1)*(n-2)) := by
  exact SharpSmall.finite_sandwich n q hq hn

/-- Theorem 4, optimal uniform absolute ratio and limit. -/
theorem sharp_absolute (q : ℕ) (hq : 2 ≤ q) :
    sInf {z : ℝ | ∃ n > q, fraction n q=z} = ratio q ∧
    Filter.Tendsto (fun n => fraction n q) Filter.atTop (nhds (ratio q)) := by
  exact SharpSmall.sharp_absolute q hq

/-- Corollary 5, exact child-item optimality for every finite feasible state. -/
theorem finite_knapsack (n q : ℕ) (hq : 1 ≤ q) (hn : q<n) :
    IsGreatest (childValues n q) (full n q) := by
  exact SharpSmall.finite_knapsack n q hq hn

/-- Corollary 5, arbitrary nonnegative weights at the best guarantee for a finite taxon count. -/
theorem finite_weighted (n q : ℕ) (hq : 2 ≤ q) (hn : q<n)
    (w : Trip → ℚ) (hw : ∀ t ∈ profile n, 0 ≤ w t) :
    ∃ T : SmallTree, Valid T n q ∧ fraction n q * (∑ t ∈ profile n, (w t : ℝ))
      ≤ (weights T w n : ℝ) := by
  exact SharpSmall.finite_weighted n q hq hn w hw

end SharpSmallChallenge
