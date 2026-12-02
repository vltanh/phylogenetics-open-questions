import PurvisConsensus.Minimum
import PurvisConsensus.Weights

namespace PurvisConsensusChallenge

open PurvisConsensus

theorem parsimony_is_minimum (H : Family) (col : Column) :
    (∃ on : Family, on ⊆ vertices H ∧ assignmentCost H col on = parsimony H col) ∧
    (∀ on : Family, on ⊆ vertices H → parsimony H col ≤ assignmentCost H col on) := by
  exact PurvisConsensus.parsimony_is_minimum H col

theorem exact_optimizer (t : Tree) (ht : Candidate t) :
    17 ≤ score (clusters t) ∧ (score (clusters t) = 17 ↔ clusters t = target) := by
  exact PurvisConsensus.exact_optimizer t ht

theorem strict_gap (t : Tree) (ht : Candidate t) (hne : clusters t ≠ target) :
    18 ≤ score (clusters t) := by
  exact PurvisConsensus.strict_gap t ht hne

theorem strict_consensus_exact (A : Mask) : CommonOptimalClade A ↔ A ∈ target := by
  exact PurvisConsensus.strict_consensus_exact A

theorem five_failures :
    Candidate inputA ∧ Candidate inputB ∧ Candidate inputC ∧ Candidate witness ∧
    CommonOptimalClade 22 ∧ (22 : Mask) ∉ clusters inputA ∧
    (22 : Mask) ∉ clusters inputB ∧ (22 : Mask) ∉ clusters inputC ∧
    StarDisplays 1 2 0 ∧
    ¬ Displays (clusters inputA) 1 2 0 ∧ ¬ Displays (clusters inputB) 1 2 0 ∧
    ¬ Displays (clusters inputC) 1 2 0 ∧
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧
    Nests target 6 1 ∧ ¬ Nests (clusters inputA) 6 1 ∧
    ¬ Nests (clusters inputB) 6 1 ∧ ¬ Nests (clusters inputC) 6 1 ∧
    Nests (clusters inputA) 3 4 ∧ Nests (clusters inputB) 3 4 ∧
    Nests (clusters inputC) 3 4 := by
  exact PurvisConsensus.five_failures

theorem unanimous_relations_incompatible (t : Tree) (ht : Candidate t) :
    (Displays (clusters t) 0 1 2 → ¬ Displays (clusters t) 1 2 0) ∧
    (Nests (clusters t) 3 4 → ¬ Nests (clusters t) 6 1) := by
  exact PurvisConsensus.unanimous_relations_incompatible t ht

theorem exact_weight_cone (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsMinimizer a b c ↔ InCone a b c := by
  exact PurvisConsensus.exact_weight_cone a b c ha hb hc

theorem exact_unique_weight_cone_nonnegative (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsUniqueMinimizer a b c ↔ 0 < a ∧ InsideCone a b c := by
  exact PurvisConsensus.exact_unique_weight_cone_nonnegative a b c ha hb hc

theorem exact_unique_weight_cone (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsUniqueMinimizer a b c ↔ InsideCone a b c := by
  exact PurvisConsensus.exact_unique_weight_cone a b c ha hb hc

theorem central_weight_interval (b : ℝ) (hb : 0 < b) :
    IsUniqueMinimizer 1 b 1 ↔ (2/3 : ℝ) < b ∧ b < 4 := by
  exact PurvisConsensus.central_weight_interval b hb

end PurvisConsensusChallenge
