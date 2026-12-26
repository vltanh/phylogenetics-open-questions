module
public import HotReplica.Defs

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace HotReplica

theorem fifteen_distinct_encodings :
    (Finset.univ.image cherries).card = 15 := by decide

theorem peak_cherries :
    cherries peakOne = {{1, 2}, {3, 4}} ∧
    cherries peakTwo = {{1, 4}, {2, 3}} := by decide

theorem peaks_not_adjacent :
    peakOne ≠ peakTwo ∧ ¬ adjacent5 peakOne peakTwo ∧ ¬ adjacent5 peakTwo peakOne := by
  unfold adjacent5
  decide

theorem topology_exit {X T : Type*} (top : X → T) (G : T → T → Prop)
    {a b : T} (hno : ¬ G a b)
    {x y : X} (hx : top x = a)
    (hm : top x = top y ∨ G (top x) (top y)) (hy : top y ≠ a) :
    top y ≠ a ∧ top y ≠ b := by
  refine ⟨hy, ?_⟩
  intro hb
  rcases hm with heq | hg
  · exact hy (heq.symm.trans hx)
  · exact hno (by simpa [hx, hb] using hg)

set_option maxHeartbeats 1200000 in
theorem paths : ∀ s t : Tree5, ∃ u v, hop s u ∧ hop u v ∧ hop v t := by
  unfold hop
  decide

end HotReplica
