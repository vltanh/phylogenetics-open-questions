module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

theorem tour_exists {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (t : Tree I E) (ho : observations t = (Finset.univ : Finset I).val)
    (he : (branches t).Nodup) :
    ∃ order : Fin (Fintype.card I) ≃ I, ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} t).card ≤ 2 := by
  sorry

end LikelihoodMST
