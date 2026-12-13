import FixedTreeParsimony.Challenge

namespace FixedTreeParsimonySolution
open FixedTreeParsimonyChallenge

/-- The ancestor-first construction realizes a target using all inserted transfer arcs. -/
theorem temporal_graft {n : ℕ} (hn : 2 ≤ n) (target : Tree) (ht : onTaxa target n) :
    ∃ g : Augmentation, g.valid (paddedCaterpillar n) (n - 1) ∧
      g.transfers.card = n - 1 ∧ g.isSwitching g.takeTransfers ∧
      Subdivision (addDummyBackbone n target) g.vertices
        g.takeTransfers g.root g.labels := by
  sorry

/-- The reduction keeps the original decision threshold for an all-column block. -/
theorem single_block_reduction {n : ℕ} (hn : 2 ≤ n)
    (data : FixedTreeParsimonyChallenge.Alignment) (threshold : ℕ) :
    TreeDecision n data threshold ↔
      AugmentationDecision (paddedCaterpillar n) (n - 1) (pad n data) threshold := by
  sorry

/-- Three conditional component minima give exactly the optimized graft-site cost. -/
theorem three_component_cost (left right moved : Bool → ℕ) (threshold : ℕ) :
    threeComponentCost left right moved ≤ threshold ↔
    ∃ b x y z : Bool,
      left x + right y + moved z +
      (if x = b then 0 else 1) + (if y = b then 0 else 1) +
      (if z = b then 0 else 1) ≤ threshold := by
  sorry

end FixedTreeParsimonySolution
