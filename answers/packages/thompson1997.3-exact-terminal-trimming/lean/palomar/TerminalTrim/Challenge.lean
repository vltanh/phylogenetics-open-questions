module

public import TerminalTrim.Defs

@[expose] public section

set_option autoImplicit false

namespace TerminalTrim

open MeasureTheory
open scoped BigOperators

theorem row_limit_characterization {n rows : ℕ} (p : Problem n rows)
    (i : Fin rows) (r : Fin (n + 1)) (l : ℕ) :
    (∃ cap, (rowLimits p i)[r.val]? = some (some cap) ∧ l ≤ cap) ↔
      l ≤ r.val ∧ countPrefix p i l + p.minimum i ≤ countPrefix p i r.val := by
  sorry

theorem cut_is_optimal {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (_hLeftCost : 0 ≤ p.leftCost) (_hRightCost : 0 ≤ p.rightCost) :
    feasible p (optimalCut p) ∧
      ∀ c, feasible p c → c = optimalCut p ∨ preferred p (optimalCut p) c := by
  sorry

theorem optimal_cut_earns_each_charge {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (hLeftCost : 0 ≤ p.leftCost) (hRightCost : 0 ≤ p.rightCost) :
    ((optimalCut p).left > 0 → 0 < leftGain p (optimalCut p).left) ∧
      ((optimalCut p).right < n → 0 < rightGain p (optimalCut p).right) := by
  sorry

theorem upper_rank_count {k : ℕ} (scores : Fin k → ℚ) (h : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter (fun i => upperRank scores i ≤ h)).card ≤ h := by
  sorry

theorem calibrated_global_null {k : ℕ} (μ : Measure (Fin k → ℚ))
    [IsProbabilityMeasure μ] (hExchangeable : Exchangeable μ) (target : Fin k)
    (h : ℕ) :
    μ {scores | upperRank scores target ≤ h} ≤ ENNReal.ofReal ((h : ℝ) / (k : ℝ)) := by
  sorry

end TerminalTrim
