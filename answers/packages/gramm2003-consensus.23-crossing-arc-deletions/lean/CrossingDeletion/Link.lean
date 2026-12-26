module
public import CrossingDeletion.Reduction
@[expose] public noncomputable section
namespace CrossingDeletion
open Finset
open scoped Classical

theorem labelling_reduction (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    ∃ G : Net Point Label,
      G.dom = Sum.elim (palette s t (ka+kb)) (palette t s (ka+kb)) ∧
      G.adj = joined s t (ka+kb) ∧ G.rule = relation s t (ka+kb) ∧
      G.cost = expense ∧ G.reg = (fun _ a => a.2 = false) ∧
      (∀ x ∈ points s t, (G.dom x).card ≤ 4*(ka+kb)+3 ∧
        ((points s t).filter (G.adj x)).card ≤ 6*(ka+kb)+3) ∧
      (∀ a, limits ka kb (G.bill (points s t) a) →
        (G.exceptional (points s t) a).card ≤ 2*quota (ka+kb)) ∧
      (Feasible s t ka kb ↔ ∃ a, G.fits (points s t) a ∧ limits ka kb (G.bill (points s t) a)) := by
  exact ⟨network s t (ka+kb) hs ht,rfl,rfl,rfl,rfl,rfl,graph_size s t _ hs ht,
    charges s t ka kb hs ht,graph_criterion s t ka kb hs ht⟩

end CrossingDeletion
