import EventScenarios

namespace EventScenariosChallenge
open EventScenarios

theorem projected_edit (segmentLoss : Bool) (keep : Finset ℕ) (a b : Word)
    (h : Edit segmentLoss a b) :
    project keep a = project keep b ∨
      Edit segmentLoss (project keep a) (project keep b) := by
  sorry

theorem finite_state_equivalence (segmentLoss : Bool) (obs : Observations) (k : ℕ) :
    feasible segmentLoss none none obs k ↔
      feasible segmentLoss (some (observedFamilies obs)) (some (cutoff segmentLoss obs k)) obs k := by
  sorry

theorem uniform_feasible_budget (segmentLoss : Bool) (obs : Observations)
    (h : obs ≠ []) :
    feasible segmentLoss none none obs (3 * totalLength obs) := by
  sorry

end EventScenariosChallenge
