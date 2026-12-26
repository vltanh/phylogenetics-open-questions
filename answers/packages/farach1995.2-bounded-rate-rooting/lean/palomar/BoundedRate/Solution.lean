import BoundedRate.Main

/-! Source-reviewed, uncompiled solution wrappers. Do not import Challenge here. -/
namespace BoundedRateChallenge

open BoundedRate

/-- Lemma 1: interval extension. -/
theorem interval_sum (a b c d h : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ u, a ≤ u ∧ u ≤ b ∧ c ≤ h - u ∧ h - u ≤ d) ↔
      a + c ≤ h ∧ h ≤ b + d := by
  exact BoundedRate.interval_sum a b c d h hab hcd

/-- Theorem 2: every feasible root age. -/
theorem feasible_age_iff (R : ℝ) (hR : 1 ≤ R) (t : Tree)
    (ht : Nonnegative t) (h : ℝ) :
    Dates R t h ↔ Clock R t ∧ maxDepth t ≤ R * h ∧ h ≤ minDepth t := by
  exact BoundedRate.feasible_age_iff R hR t ht h

/-- Theorem 2: simultaneous date feasibility. -/
theorem feasible_iff_clock (R : ℝ) (hR : 1 ≤ R) (t : Tree)
    (ht : Nonnegative t) : (∃ h, Dates R t h) ↔ Clock R t := by
  exact BoundedRate.feasible_iff_clock R hR t ht

/-- Section 2: exact component summaries. -/
theorem summary_clock_iff (R : ℝ) (hR : 1 ≤ R) (t : Tree) (ht : Regular t) :
    Clock R t ↔ (summary t).need ≤ R := by
  exact BoundedRate.summary_clock_iff R hR t ht

/-- Section 2: descendant obstruction. -/
theorem root_only_insufficient (q : ℝ) (hq : 2 < q) :
    let t := Tree.stem (q * q) (Tree.fork (Tree.stem 1 (.leaf 0))
      (Tree.stem q (.leaf 1)))
    maxDepth t ≤ 2 * minDepth t ∧ ¬Clock 2 t := by
  exact BoundedRate.root_only_insufficient q hq

/-- Theorem 3: nearest-leaf balancing. -/
theorem balance_optimal (R L a A b B x : ℝ) (hR : 1 ≤ R)
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hx : RootBound R L a A b B x) :
    RootBound R L a A b B (balanced L a b) := by
  exact BoundedRate.balance_optimal R L a A b B x hR hx0 hxL hx

/-- Theorem 3: admissible optimal root. -/
theorem balanced_positive (L a b : ℝ) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < rootNear L a b (balanced L a b) := by
  exact BoundedRate.balanced_positive L a b hL ha hb

/-- Corollary 4: exact edge optimum. -/
theorem edge_optimum_iff (R L : ℝ) (hR : 1 ≤ R) (hL : 0 < L)
    (a b : Tree) (ha : Regular a) (hb : Regular b) :
    (∃ x, 0 ≤ x ∧ x ≤ L ∧ ∃ h, Dates R (edgeTree L x a b) h) ↔
      edgeNeed L (summary a) (summary b) ≤ R := by
  exact BoundedRate.edge_optimum_iff R L hR hL a b ha hb

/-- Corollary 4: attainment. -/
theorem edge_attains (L : ℝ) (hL : 0 < L) (a b : Tree)
    (ha : Regular a) (hb : Regular b) :
    ∃ x, 0 ≤ x ∧ x ≤ L ∧
      ∃ h, Dates (edgeNeed L (summary a) (summary b)) (edgeTree L x a b) h := by
  exact BoundedRate.edge_attains L hL a b ha hb

/-- Theorem 5: every root for R > 1. -/
theorem root_interval (R L a A b B x : ℝ) (hR : 1 < R) :
    (0 ≤ x ∧ x ≤ L ∧ RootBound R L a A b B x) ↔
      lowerRoot R L a A b B ≤ x ∧ x ≤ upperRoot R L a A b B := by
  exact BoundedRate.root_interval R L a A b B x hR

/-- Theorem 5: exact-clock endpoint. -/
theorem exact_clock_position (L a A b B x : ℝ) (ha : a ≤ A) (hb : b ≤ B) :
    RootBound 1 L a A b B x ↔ A = a ∧ B = b ∧ x = (L + b - a) / 2 := by
  exact BoundedRate.exact_clock_position L a A b B x ha hb

/-- Theorem 6: cached traversal correctness. -/
theorem fast_scan_all_correct (e : EdgeView) :
    fastScanAll e = (allCuts e).map summarizeEdge := by
  exact BoundedRate.fast_scan_all_correct e

/-- Theorem 6: actual edge count. -/
theorem all_cuts_count (e : EdgeView) :
    (fastScanAll e).length = 1 + stems e.left + stems e.right := by
  exact BoundedRate.all_cuts_count e

/-- Theorem 6: global feasibility threshold. -/
theorem global_optimum_iff (R : ℝ) (hR : 1 ≤ R) (e : EdgeView) (he : ValidEdge e) :
    AnyRoot R e ↔ globalNeed e ≤ R := by
  exact BoundedRate.global_optimum_iff R hR e he

/-- Theorem 6: global attainment. -/
theorem global_attains (e : EdgeView) (he : ValidEdge e) : AnyRoot (globalNeed e) e := by
  exact BoundedRate.global_attains e he

/-- Theorem 6: cached computation of optimum. -/
theorem global_computation (e : EdgeView) :
    (fastScanAll e).foldl (fun r f => min r (scoreSummary f)) (scoreView e) = globalNeed e := by
  exact BoundedRate.global_computation e

end BoundedRateChallenge
