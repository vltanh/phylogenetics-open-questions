import BayesPath.Core

namespace BayesPath
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 512

/-- The exact two-coordinate loss frontier. -/
def FrontierProperty (T : Tree) : Prop :=
  T ∈ classA ∨ T = target ∨ T ∈ classB ∨
    (24 ≤ costA T ∧ 39 ≤ costB T ∧ 83 ≤ costA T + costB T)

instance (T : Tree) : Decidable (FrontierProperty T) := inferInstanceAs
  (Decidable (_ ∨ _ ∨ _ ∨ (_ ∧ _ ∧ _)))

/-- Boolean traversal avoids retaining one proof for every finite case. -/
def checkFrontier : Bool :=
  (List.finRange 26).all fun a =>
    (List.finRange 26).all fun b =>
      (List.finRange 26).all fun c =>
        decide (Valid (a,b,c) → FrontierProperty (a,b,c))

/-- Closed computation, verified by the kernel; no native evaluation axiom. -/
theorem checkFrontier_true : checkFrontier = true := by decide +kernel

theorem frontier_all (T : Tree) (hT : Valid T) : FrontierProperty T := by
  have h := checkFrontier_true
  unfold checkFrontier at h
  have ha := List.all_eq_true.mp h T.1 (List.mem_finRange T.1)
  have hb := List.all_eq_true.mp ha T.2.1 (List.mem_finRange T.2.1)
  have hc := List.all_eq_true.mp hb T.2.2 (List.mem_finRange T.2.2)
  exact (of_decide_eq_true hc) hT

end BayesPath
