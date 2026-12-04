module

public import CommonCps.Defs

set_option autoImplicit false

@[expose] public section

namespace CommonCpsChallenge

open CommonCps

/-- The one-reticulation family with exactly one omitted leaf. -/
theorem spine_counterexample (m : ℕ) (hm : 3 ≤ m) :
    (spineWitness m).TreeChild ∧ (spineWitness m).leaves.card = m + 1 ∧
      (spineWitness m).reticulations.card = 1 ∧ (spineTarget m).leaves.card = m ∧
      (spineWitness m).Displays (spineTarget m) ∧
      ¬ CommonMinimal (spineWitness m) (spineTarget m) := by
  sorry

/-- Three or fewer input leaves cannot give a binary counterexample. -/
theorem no_smaller_binary_counterexample (N T : Network)
    (hN : N.TreeChild) (hsize : N.leaves.card ≤ 3) (hT : N.Displays T) :
    CommonMinimal N T := by
  sorry

/-- The explicit five-leaf normal network gives a second counterexample. -/
theorem normal_counterexample :
    normalWitness.Normal ∧ normalWitness.leaves.card = 5 ∧
      normalWitness.reticulations.card = 2 ∧ normalWitness.Displays normalTarget ∧
      ¬ CommonMinimal normalWitness normalTarget := by
  sorry

/-- For a normal network zero or one reticulation always admits a common minimal CPS. -/
theorem normal_one_reticulation (N T : Network)
    (hN : N.Normal) (hcount : N.reticulations.card ≤ 1) (hT : N.Displays T) :
    CommonMinimal N T := by
  sorry

/-- If ineffective picks are admitted, every such tree admits a common CPS. -/
theorem common_with_ineffective_picks (N T : Network)
    (hN : N.TreeChild) (hT : T.Tree) (hY : T.leaves ⊆ N.leaves) :
    ∃ S, CommonReduction N T S ∧
      S.length ≤ N.leaves.card + N.reticulations.card + T.leaves.card - 2 := by
  sorry

end CommonCpsChallenge
