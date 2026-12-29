module

public import SequenceQuartets.PipelineDefs
public import SequenceQuartets.Resolve

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

/-- Agreement on rooted triple support suffices for the exact NANUQ output. -/
theorem pipeline (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (T : Finset X → X → Prop)
    (hT : ∀ P : Finset X, P.card = 2 → ∀ x ∉ P, (T P x ↔ supports N P x)) :
    Recovered hN hX (resolve T) := by
  have hall : ∀ q : Finset X, q.card = 4 → resolve T q = networkClass N q := by
    intro q hq
    exact resolve_correct hN hBin hLevel hq T
      (fun P _ hp x hx => hT P hp x (mem_sdiff.mp hx).2)
  have hd : nanuqDistance (resolve T) = networkDistance N := nanuqDistance_congr hall
  refine ⟨hall, hd, fun c W hW => ?_⟩
  rw [hd]
  refine ⟨step4_networkDistance hN hBin hLevel c (hW _), fun w hw => ?_⟩
  have hmw := (step4_output hN hBin hLevel (by omega) (hW _) hw).1
  exact ⟨exists_step5 hN hBin hLevel (by omega) hmw, fun _ _ _ _ _ h5 =>
    step5_output hN hBin hLevel (by omega) hmw h5⟩

end SequenceQuartets
