module

public import CuttableEncoding.Routes

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Vertex

variable {h s : ℕ} (F : Frame h s) (choice : Bool)

lemma degree_three (x u v w : Vertex h s)
    (e : ∀ y, (grove F choice).Adj x y ↔ y = u ∨ y = v ∨ y = w)
    (hu : u ≠ v) (hw : u ≠ w) (hv : v ≠ w) : Degree (grove F choice).Adj x 3 := by
  refine ⟨{u,v,w},fun y => ?_,by simp [hu,hw,hv]⟩
  simp [e]

lemma peak_degree (b : Bool) : Degree (grove F choice).Adj (peak b) 3 := by
  refine degree_three F choice _ (peak (!b)) (root false (pair choice b false))
    (root false (pair choice b true)) (fun _ => Iff.rfl) ?_ ?_ ?_
  · simp [root]
  · simp [root]
  cases choice <;> simp [root,pair]

lemma over_child_ne (r : Bool) (a : Hub) (w : Node h) (b : Bool) :
    over choice r a w ≠ child F r a w b := by
  intro e
  have h := rank_over (s := s) choice r a w
  rw [e,rank_child] at h
  omega

lemma node_degree (r : Bool) (a : Hub) (w : Node h) :
    Degree (grove F choice).Adj (node r a w) 3 := by
  exact degree_three F choice _ (over choice r a w) (child F r a w false)
    (child F r a w true) (fun _ => Iff.rfl) (over_child_ne _ _ _ _ _ _) (over_child_ne _ _ _ _ _ _) (child_ne _ _ _ _)

lemma port_degree (t : Address h) (i : Fin (s+2)) :
    Degree (grove F choice).Adj (port t i) 3 := by
  obtain ⟨e,f,g⟩ := pin_ne F t i
  exact degree_three F choice _ _ _ _ (port_adj F choice t i) f g e

lemma binary : Binary (grove F choice).Adj (labels h s) := by
  refine ⟨connected F choice,?_,?_⟩
  · rintro _ ⟨⟨a,i⟩,rfl⟩
    exact ⟨{port a i},fun _ => Finset.mem_singleton,Finset.card_singleton _⟩
  intro v hv
  cases v with
  | peak b => exact peak_degree _ _ _
  | node r a w => exact node_degree _ _ _ _ _
  | port t i => exact port_degree _ _ _ _
  | leaf t i => exact (hv ⟨(t,i),rfl⟩).elim

end Switch

end CuttableEncodingProof
