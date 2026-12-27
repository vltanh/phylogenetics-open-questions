module

public import CuttableEncoding.Grove

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Vertex

variable {h s : ℕ} (F : Frame h s) (choice : Bool)

lemma feed_tip (r : Bool) (a : Address h) :
    feed F r a.1 a.2.toList (by simp) = tip F r a := by
  unfold feed
  split
  · rename_i g
    simp at g
  rfl

lemma feed_node (r : Bool) (a : Hub) (w : Node h) :
    feed F r a w.val w.property.le = node r a w := by
  unfold feed
  rw [dite_eq_left w.property]

lemma feed_next (r : Bool) (a : Hub) (w : List Bool) (b : Bool)
    (hw : (b :: w).length ≤ h+3) :
    adj F choice (node r a ⟨w,by rw [List.length_cons] at hw; omega⟩)
      (feed F r a (b :: w) hw) := by
  cases b
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr rfl)

lemma parent_child (r : Bool) (t : Address h) :
    adj F choice (parent F r t) (port t (endAt s r)) := by
  have eq : tip F r (channel F r t) = port t (endAt s r) := by simp [tip]
  rw [←eq,←feed_tip]
  suffices hx : ∀ x : Address h, adj F choice
      (node r x.1 ⟨x.2.toList.tail,by simp⟩) (feed F r x.1 x.2.toList (by simp)) from hx _
  intro x
  rcases x with ⟨a,⟨w,hw⟩⟩
  cases w with
  | nil => simp at hw
  | cons b w => exact feed_next F choice r a w b (le_of_eq hw)

lemma back_child (r : Bool) (a : Hub) (w : Node h) (b : Bool) :
    adj F choice (child F r a w b) (node r a w) := by
  unfold child feed
  split
  · left
    simp [over]
  · rename_i g
    let t : Address h := (a,⟨b :: w.val,by
      rw [List.length_cons] at g ⊢
      have := w.property
      omega⟩)
    have he : parent F r ((channel F r).symm t) = node r a w := by
      simp [parent,t,List.Vector.toList]
    rw [←he]
    cases r
    · exact Or.inr (Or.inl (by simp [prev,endAt,t]))
    exact Or.inr (Or.inr (by simp [next,endAt,t]))

lemma back_over (r : Bool) (a : Hub) (w : Node h) :
    adj F choice (over choice r a w) (node r a w) := by
  rcases w with ⟨w,hw⟩
  cases w with
  | nil =>
    cases r
    · right
      exact (hits choice a).imp (fun h => by rw [←h];rfl) (fun h => by rw [←h];rfl)
    left
    simp [over,apex,root,emptyNode,twin_inv]
  | cons b w =>
    have h := feed_next F choice r a w b hw.le
    rw [feed_node F r a ⟨b :: w,hw⟩] at h
    exact h

lemma back_prev (t : Address h) (i : Fin (s+2)) :
    adj F choice (prev F t i) (port t i) := by
  unfold prev
  split
  · rename_i g
    have hi : i = 0 := Fin.ext g
    subst i
    exact parent_child F choice false t
  · right
    right
    rename_i g
    have he : i.val - 1 + 1 = i.val := by omega
    simp [next,he,i.isLt]

lemma back_next (t : Address h) (i : Fin (s+2)) :
    adj F choice (next F t i) (port t i) := by
  unfold next
  split
  · right
    left
    simp [prev]
  · rename_i g
    have hi : i = Fin.last _ := Fin.ext (by rw [Fin.val_last]; omega)
    subst i
    exact parent_child F choice true t

lemma reverse_link {x y : Vertex h s} (e : adj F choice x y) : adj F choice y x := by
  cases x with
  | node r a w =>
    rcases e with rfl|rfl|rfl
    · exact back_over _ _ _ _ _
    · exact back_child _ _ _ _ _ _
    exact back_child _ _ _ _ _ _
  | leaf t i =>
    change y = port t i at e
    subst y
    exact Or.inl rfl
  | port t i =>
    rcases e with rfl|rfl|rfl
    · rfl
    · exact back_prev _ _ _ _
    exact back_next _ _ _ _
  | peak b =>
    rcases e with rfl|rfl|rfl
    · exact Or.inl (by simp)
    · left
      simp [over,emptyNode,apex,half_pair]
    left
    simp [over,emptyNode,apex,half_pair]

lemma no_self (v : Vertex h s) : ¬ adj F choice v v := by
  cases v with
  | leaf => simp [adj]
  | peak b => cases b <;> simp [adj,root]
  | port t i =>
    simp only [adj,reduceCtorEq,false_or]
    unfold prev next
    split <;> split <;> simp [parent,Fin.ext_iff] <;> omega
  | node r a w =>
    have ne (b : Bool) : node r a w ≠ child F r a w b := by
      intro he
      have eq := congrArg rank he
      rw [rank_child] at eq
      simp [rank] at eq
    exact fun e => e.elim (over_ne _ _ _ _) (fun h => h.elim (ne false) (ne true))

def grove : Graph (Vertex h s) where
  Adj := adj F choice
  symmetric _ _ p := reverse_link F choice p
  loopless := no_self F choice

lemma leaf_adj (t : Address h) (i : Fin (s+2)) (y : Vertex h s) :
    (grove F choice).Adj (leaf t i) y ↔ y = port t i := Iff.rfl

lemma port_adj (t : Address h) (i : Fin (s+2)) (y : Vertex h s) :
    (grove F choice).Adj (port t i) y ↔ y = leaf t i ∨ y = prev F t i ∨ y = next F t i :=
  Iff.rfl

end Switch

end CuttableEncodingProof
