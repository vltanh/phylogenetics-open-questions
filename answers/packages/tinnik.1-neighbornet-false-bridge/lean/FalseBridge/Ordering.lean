module

public import FalseBridge.Defs

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace FalseBridge

/-- Complete selection certificate for the specified canonical lexicographic
tie convention in the 2007 Neighbor-Net recurrence. -/
theorem selection_trace :
    chosenClusters c0 d0 = (0,1) ∧ chosenEndpoints c0 d0 0 1 = (0,1) ∧
    chosenClusters c1 d0 = (1,3) ∧ chosenEndpoints c1 d0 1 3 = (2,4) ∧
    chosenClusters c2 d0 = (0,1) ∧ chosenEndpoints c2 d0 0 1 = (0,2) ∧
    chosenClusters c3 d2 = (0,1) ∧ chosenEndpoints c3 d2 0 1 = (3,5) ∧
    chosenClusters c4 d2 = (0,1) ∧ chosenEndpoints c4 d2 0 1 = (3,9) := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem cluster_transition_trace :
    mergeClusters c0 0 1 0 1 = c1 ∧
    mergeClusters c1 1 3 2 4 = c2 ∧
    mergeClusters c2 0 1 0 2 = [[1,0,2,4],[3],[5]] ∧
    reduceClusters [[1,0,2,4],[3],[5]] 0 6 7 = [[3],[5],[6,7,4]] ∧
    reduceClusters [[3],[5],[6,7,4]] 2 8 9 = c3 ∧
    mergeClusters c3 0 1 3 5 = c4 ∧
    mergeClusters c4 0 1 3 9 = [[5,3,9,8]] ∧
    reduceClusters [[5,3,9,8]] 0 10 11 = [[10,11,8]] ∧
    maxLabel [[1,0,2,4],[3],[5]] = 5 ∧
    maxLabel [[3],[5],[6,7,4]] = 7 ∧
    maxLabel [[5,3,9,8]] = 9 := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem expansion_trace :
    expand 10 11 5 3 9 [10,11,8] = [5,3,9,8] ∧
    expand 8 9 6 7 4 [5,3,9,8] = [5,3,4,7,6] ∧
    outputOrder = [5,3,4,2,0,1] := by decide +kernel

/-- Rotation gives the canonical order used by the split matrix. -/
theorem canonical_order :
    ((outputOrder.drop 4) ++ (outputOrder.take 4)) =
      (List.finRange 6).map order := by decide +kernel

end FalseBridge
