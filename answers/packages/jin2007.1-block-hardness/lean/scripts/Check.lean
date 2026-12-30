import FixedTreeParsimony.Solution

set_option autoImplicit false

namespace FixedTreeParsimony

example {n : ℕ} (hn : 2 ≤ n) (target : Tree) (ht : onTaxa target n) :
    ∃ g : Augmentation, g.valid (paddedCaterpillar n) (n - 1) ∧
      g.transfers.card = n - 1 ∧ g.isSwitching g.takeTransfers ∧
      Subdivision (addDummyBackbone n target) g.vertices
        g.takeTransfers g.root g.labels := by
  exact FixedTreeParsimonyChallenge.temporal_graft hn target ht

example {n : ℕ} (hn : 2 ≤ n)
    (data : Alignment) (threshold : ℕ) :
    TreeDecision n data threshold ↔
      AugmentationDecision (paddedCaterpillar n) (n - 1) (pad n data) threshold := by
  exact FixedTreeParsimonyChallenge.single_block_reduction hn data threshold

example (left right moved : Bool → ℕ) (threshold : ℕ) :
    threeComponentCost left right moved ≤ threshold ↔
    ∃ b x y z : Bool,
      left x + right y + moved z +
      (if x = b then 0 else 1) + (if y = b then 0 else 1) +
      (if z = b then 0 else 1) ≤ threshold := by
  exact FixedTreeParsimonyChallenge.three_component_cost left right moved threshold

end FixedTreeParsimony
