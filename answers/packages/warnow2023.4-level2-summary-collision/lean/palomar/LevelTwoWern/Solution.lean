module

public import LevelTwoWern.Main

@[expose] public section

namespace LevelTwoWernChallenge

open LevelTwoWern

/-- Theorem 1, the common clade union and different unrooted seven-port graphs. -/
theorem seven_port_collision :
    Valid firstNet ∧ Valid secondNet ∧ ExactLevelTwo firstNet ∧ ExactLevelTwo secondNet ∧
    GirthSix firstNet ∧ GirthSix secondNet ∧ ¬ UnrootedIso firstNet secondNet ∧
    Clades firstNet = Clades secondNet ∧ GainSets firstNet = GainSets secondNet ∧
    ∀ a b c d, Displays firstNet a b c d ↔ Displays secondNet a b c d := by
  exact LevelTwoWern.seven_port_collision

/-- Theorem 1, grafting at the short port yields witnesses for every larger size. -/
theorem grafted_collision (k : ℕ) :
    let N := graft firstNet k
    let M := graft secondNet k
    N.leaves.card = 7 + k ∧ N.leaves = M.leaves ∧
    Valid N ∧ Valid M ∧ ExactLevelTwo N ∧ ExactLevelTwo M ∧
    GirthSix N ∧ GirthSix M ∧ ¬ UnrootedIso N M ∧ Clades N = Clades M ∧
    GainSets N = GainSets M ∧
    ∀ a b c d, Displays N a b c d ↔ Displays M a b c d := by
  exact LevelTwoWern.grafted_collision k

/-- Lemma 2, the port-count obstruction for fewer than six leaves. -/
theorem level_two_needs_six (N : Network) (valid : Valid N)
    (level : ExactLevelTwo N) (girth : GirthSix N) : 6 ≤ N.leaves.card := by
  exact LevelTwoWern.level_two_needs_six N valid level girth

/-- Theorem 3, sharpness of the quartet collision within the stated graph class. -/
theorem six_leaf_quartets_determine_unrooted_graph (N M : Network)
    (validN : Valid N) (validM : Valid M) (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays N a b c d ↔ Displays M a b c d) :
    UnrootedIso N M := by
  exact LevelTwoWern.six_leaf_quartets_determine_unrooted_graph N M validN validM levelN levelM girthN girthM same size quartets

/-- Theorem 4, the three-state leaf pattern retains information discarded by the unions. -/
theorem three_states_separate :
    ThreeStatePattern firstNet separatingPattern ∧ ¬ ThreeStatePattern secondNet separatingPattern := by
  exact LevelTwoWern.three_states_separate

/-- The conditional single-gain construction leaves the two observed binary laws equal. -/
theorem conditional_one_gain_collision :
    ∃ p q : JointGain, PositiveJointGain firstNet p ∧ PositiveJointGain secondNet q ∧
      ∀ C, ObservedGain firstNet p C = ObservedGain secondNet q C := by
  exact LevelTwoWern.conditional_one_gain_collision

/-- The cut obstruction only uses the paired observations at leaves zero through five. -/
theorem six_observations (tip : ℕ → Fin 3) (h01 : tip 1 = tip 0)
    (h23 : tip 2 = tip 3) (h45 : tip 4 = tip 5) (d12 : tip 1 ≠ tip 2) (d14 : tip 1 ≠ tip 4) :
    ¬ ThreeStatePattern secondNet tip :=
  LevelTwoWern.six_observations tip h01 h23 h45 d12 d14

end LevelTwoWernChallenge
