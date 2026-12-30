module

public import HeadComponents.Connectivity
public import HeadComponents.Coordinates

@[expose] public section

namespace HeadComponents

variable {α : Type*}

namespace Tree
theorem iso_taxa {a b : Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  induction h with
  | leaf x => rfl
  | direct h k ih ik => simp [ih, ik]
  | cross h k ih ik => simp [ih, ik, add_comm]

end Tree

theorem unorderedTaxa_mk (t : Tree α) :
    unorderedTaxa (Quotient.mk (Tree.isoSetoid α) t) = t.taxa :=
  Tree.iso_taxa (@Quotient.exact _ (Tree.isoSetoid α) _ t (Quotient.out_eq _))

namespace Network

theorem connected_signature {N M : Network α} (h : Connected N M) :
    N.signature = M.signature := by
  induction h with
  | refl N => rfl
  | step h => exact Prod.ext h.1 (step_taxa h.2)
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem lift_core (e : Exterior α) {c d : Core α} (h : Reach c d) :
    Connected (⟨e, c⟩ : Network α) ⟨e, d⟩ := by
  induction h with
  | refl c => exact .refl _
  | step h => exact .step ⟨rfl, h⟩
  | symm h ih => exact .symm ih
  | trans h k ih ik => exact .trans ih ik

/-- Complete component classification in the exact one-cycle representation. -/
theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  constructor
  · exact connected_signature
  · intro he
    rcases N with ⟨e, c⟩
    rcases M with ⟨f, d⟩
    have hef : e = f := congrArg Prod.fst he
    have hcd : c.taxa = d.taxa := congrArg Prod.snd he
    subst f
    exact lift_core e ((core_connected_iff hN.1 hM.1).mpr hcd)

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  have hs := connected_signature h
  have he := congrArg Prod.fst hs
  have hc := congrArg Prod.snd hs
  exact congrArg₂ (· + ·) (congrArg exteriorTaxa he) hc

/-- Thus comparison of two finite signatures decides membership in one component. -/
theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  rw [connected_iff hN hM]
  constructor
  · intro h
    exact Prod.ext h.1 h.2
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Network
end HeadComponents
