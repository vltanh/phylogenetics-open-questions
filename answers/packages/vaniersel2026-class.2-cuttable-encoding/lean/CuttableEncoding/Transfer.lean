module

public import CuttableEncoding.TransferDefs
public import CuttableEncoding.Contacts

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open Classical

variable {V W I : Type} {K : Kernel V I} {J : Kernel W I} {o : I → Prop}

variable [Fintype V] [Fintype W] [Fintype I]

noncomputable def rootIndex (s : Set I) (hs : s.Nonempty) : I := Classical.choose hs

lemma components_le (d : K.Reads J o) (q : J.Attached) :
    Nat.card J.rest.ConnectedComponent ≤ Nat.card K.rest.ConnectedComponent := by
  choose l c h using certify d
  let idx (C : J.rest.ConnectedComponent) := rootIndex (touches J C) (q.2.2 C)
  have terminal (C : J.rest.ConnectedComponent) :
      ∃ b, J.rest.connectedComponentMk (J.pin (idx C) b) = C :=
    Classical.choose_spec (show (touches J C).Nonempty from q.2.2 C)
  choose b hb using terminal
  let f (C : J.rest.ConnectedComponent) :=
    K.rest.connectedComponentMk (K.pin (idx C) (Flip (c (idx C)) (b C)))
  have transport (C : J.rest.ConnectedComponent) : touches K (f C) = touches J C := by
    have e := contacts_eq d ((h (idx C)).rows (Flip (c (idx C)) (b C)))
    rw [flip_flip,hb] at e
    exact e
  refine Nat.card_le_card_of_injective f ?_
  intro C A equal
  have et : touches J C = touches J A := by rw [← transport,← transport,equal]
  have ei : idx C = idx A := by
    unfold idx
    congr
  unfold f at equal
  rw [ei] at equal
  have a := pinned_eq d (h (idx A)) (b C) (b A) equal
  rw [hb A,← ei,hb C] at a
  exact a

end Probe

open Probe in
theorem forest_transfer {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (ordered : I → Prop)
    (p : K.Regular) (q : J.Attached) (d : K.Reads J ordered) :
    J.Regular := by
  refine ⟨q.1,?_,q.2.1⟩
  apply forest_of_size
  by_cases e : Nonempty I
  · obtain ⟨a⟩ := e
    obtain ⟨m,n⟩ := same_size d a p.1 q.1
    have b := p.2.1.ncard_edgeSet_add_card_connectedComponent
    have h := components_le d q
    omega
  have no : IsEmpty W := ⟨fun w => by
    obtain ⟨i,_⟩ := q.2.2 (J.rest.connectedComponentMk w)
    exact e ⟨i⟩⟩
  have h : J.rest.IsAcyclic := SimpleGraph.IsAcyclic.of_card_le_two (by simp)
  exact le_of_eq h.ncard_edgeSet_add_card_connectedComponent

end CuttableEncodingProof
