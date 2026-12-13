module

public import HogewegCycle.Main

@[expose] public section

namespace HogewegCycleChallenge

open HogewegCycle

/-- Lemma 1. On each guarded pair or ancestral comparison the diagonal uniquely maximizes score. -/
theorem guard_forces_alignment {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) (gapCost : Matching L → ℚ)
    (guarded : GuardedScore v variableSlots score)
    (zero : gapCost (diagonal L) = 0)
    (positive : ∀ m, Ordered m → m ≠ diagonal L → 0 < gapCost m)
    {m : Matching L} (ordered : Ordered m) (different : m ≠ diagonal L) :
    alignmentScore score gapCost m < alignmentScore score gapCost (diagonal L) := by
  exact HogewegCycle.guard_forces_alignment v variableSlots score gapCost guarded zero positive ordered different

/-- Theorem 2, first conclusion. Strict runs alternate between distinct unrooted topologies. -/
theorem strict_two_cycle :
    ¬ SameUnrooted firstGuide secondGuide ∧
    (∃ t, RunsTo initialDistance true t) ∧
    (∃ t, RunsTo (updateDistance firstGuide) true t) ∧
    (∃ t, RunsTo (updateDistance secondGuide) true t) ∧
    (∀ t, RunsTo initialDistance true t → SameRooted t firstGuide) ∧
    (∀ t, RunsTo (updateDistance firstGuide) true t → SameRooted t secondGuide) ∧
    (∀ t, RunsTo (updateDistance secondGuide) true t → SameRooted t firstGuide) := by
  exact HogewegCycle.strict_two_cycle

/-- Theorem 2, second conclusion. No valid input guide matches an output even up to unrooting. -/
theorem no_unrooted_fixed_point (before after : Tree) (valid : Valid before)
    (run : RunsTo (updateDistance before) false after) :
    ¬ SameUnrooted before after := by
  exact HogewegCycle.no_unrooted_fixed_point before after valid run

end HogewegCycleChallenge
