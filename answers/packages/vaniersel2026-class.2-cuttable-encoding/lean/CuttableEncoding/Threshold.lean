module

public import CuttableEncoding.Routes
public import CuttableEncoding.Crossing

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Vertex

variable {h s : ℕ} (F : Frame h s) (choice : Bool)

def grade : Vertex h s → ℕ
  | .peak _ => 0
  | .node false _ w => w.val.length+1
  | .port _ i => if i.val = 0 then h+4 else h+5
  | _ => h+5

lemma grade_child (r : Bool) (a : Hub) (w : Node h) (b : Bool) :
    grade (node (s := s) r a w) ≤ grade (child F r a w b)+1 := by
  unfold child feed
  have := w.property
  split <;> cases r <;> simp [grade,tip,endAt]
  omega

lemma grade_over (r : Bool) (a : Hub) (w : Node h) :
    grade (node (s := s) r a w) ≤ grade (over (s := s) choice r a w)+1 := by
  unfold over
  split
  · rename_i he
    cases r <;> simp [grade,he,apex,root]
  cases r <;> simp [grade]
  omega

lemma grade_prev (t : Address h) (i : Fin (s+2)) :
    grade (port t i) ≤ grade (prev F t i)+1 := by
  unfold prev
  split
  · rename_i e
    simp [grade,e,parent]
  simp only [grade]
  split <;> split <;> omega

lemma grade_next (t : Address h) (i : Fin (s+2)) :
    grade (port t i) ≤ grade (next F t i)+1 := by
  unfold next
  split <;> simp [grade,parent] <;> split <;> omega

lemma slopes : DistanceBarrier.Step (net F choice) grade := by
  intro x y e
  cases x with
  | peak b => exact Nat.zero_le _
  | leaf t i =>
    change y = port t i at e
    subst y
    simp only [grade]
    split <;> omega
  | port t i =>
    rcases e with rfl|rfl|rfl
    · simp only [grade]
      split <;> omega
    · exact grade_prev _ _ _
    exact grade_next _ _ _
  | node r a w =>
    rcases e with rfl|rfl|rfl
    · exact grade_over _ _ _ _
    · exact grade_child _ _ _ _ _
    exact grade_child _ _ _ _ _

lemma grade_eq (v : Vertex h s) (e : grade v = h+4) : ∃ t, v = port t 0 := by
  cases v with
  | peak b => simp [grade] at e
  | leaf t i => simp [grade] at e
  | node r a w =>
    have := w.property
    cases r <;> simp [grade] at e
    omega
  | port t i =>
    refine ⟨t,?_⟩
    simp [grade] at e
    rw [e]

lemma common (other : Bool) (x y : Vertex h s)
    (hx : grade x ≠ 0) (hy : grade y ≠ 0) (e : (net F choice).Adj x y) :
    (net F other).Adj x y := by
  cases x with
  | peak b => exact (hx rfl).elim
  | port t i => exact e
  | leaf t i => exact e
  | node r a w =>
    rcases e with rfl|rfl|rfl
    · left
      unfold over at *
      split
      · cases r
        · rename_i he
          simp [he,apex,grade] at hy
        rfl
      rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr rfl)

lemma monotone (other : Bool) (hs : Shortcut s F.wire) (a b : Taxa h s) :
    (net F other).dist (labels h s a) (labels h s b) ≤
      (net F choice).dist (labels h s a) (labels h s b) := by
  apply DistanceBarrier.preserve (n := h+4) (slopes F choice)
    (by simp [grade,labels]) (by simp [grade,labels])
    (reach_iff.mp (connected F choice _ _)) _ (common F choice other)
  intro x y hx hy
  obtain ⟨u,rfl⟩ := grade_eq x hx
  obtain ⟨v,rfl⟩ := grade_eq y hy
  exact detour F choice hs u v

lemma equal_metric (hs : Shortcut s F.wire) (a b : Taxa h s) :
    (net F false).dist (labels h s a) (labels h s b) =
      (net F true).dist (labels h s a) (labels h s b) :=
  le_antisymm (monotone F true false hs a b) (monotone F false true hs a b)

end Switch

end CuttableEncodingProof
