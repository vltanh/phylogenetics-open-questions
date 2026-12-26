module

public import TemperingBarriers.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace TemperingBarriers

/-- The encoding contains fifteen distinct unordered cherry pairs. -/
theorem fifteen_distinct_encodings :
    (Finset.univ.image cherries).card = 15 := by decide

theorem peak_cherries :
    cherries peakOne = {{0, 1}, {3, 4}} ∧
    cherries peakTwo = {{0, 4}, {1, 3}} := by decide

/-- Direct finite certificate for the local-move obstruction used by the sampler. -/
theorem peaks_not_adjacent :
    peakOne ≠ peakTwo ∧ ¬ adjacent5 peakOne peakTwo ∧ ¬ adjacent5 peakTwo peakOne := by
  unfold adjacent5
  decide

/-- Continuous branch variables are arbitrary: only the topology projection
and its permitted moves are constrained. -/
theorem topology_exit {X T : Type*} (top : X → T) (G : T → T → Prop)
    {a b : T} (hab : a ≠ b) (hno : ¬ G a b)
    {x y : X} (hx : top x = a)
    (hm : top x = top y ∨ G (top x) (top y)) (hy : top y ≠ a) :
    top y ≠ a ∧ top y ≠ b := by
  refine ⟨hy, ?_⟩
  intro hb
  rcases hm with heq | hg
  · exact hy (heq.symm.trans hx)
  · exact hno (by simpa [hx, hb] using hg)

end TemperingBarriers
