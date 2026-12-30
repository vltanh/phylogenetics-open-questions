module

public import TemporalTraversal.Shift

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma prepend_bridge (h : Good (a :: b :: c :: d :: w)) (ok : k ≤ w.length) :
    Path (a :: b :: c :: d :: w).toFinset (k+1) 1
      ((a :: b :: c :: d :: w).toFinset :: spine (k+1) ((a ∪ d) :: b :: c :: w))
      ((a :: b :: c :: d :: w).toFinset ::
        ((a ∪ c) :: (b ∪ c) :: d :: w).toFinset ::
        spine k ((a ∪ c ∪ d) :: (b ∪ c) :: w)) := by
  have g := h.next.tilt
  have p := (g.combine.spine_ok (k:=k+1) (by simp) (by simpa using ok)).pre g.tree
  have q := ((h.pair.tilt.combine.spine_ok (k:=k) (by simp) (by simpa using ok)).pre
     h.pair.tilt.tree).pre (e:=.reticulation) (A:=(a :: b :: c :: d :: w).toFinset)
     (by simpa only [List.toFinset_cons,Finset.insert_comm] using h.retic)
  have eq : (a :: d :: b :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset := by
    simp [Finset.insert_comm]
  have eq' : ((a ∪ c) :: d :: (b ∪ c) :: w).toFinset =
      ((a ∪ c) :: (b ∪ c) :: d :: w).toFinset := by simp [Finset.insert_comm]
  have z : a ∪ d ∪ c = a ∪ c ∪ d := by ext;simp;tauto
  rw [eq,ret_first,z,credit,Nat.add_zero] at p
  rw [eq',credit,credit,Nat.add_zero] at q
  rw [ret_first,z]
  exact join_head p q (spine_ne (by simp) _)

lemma slide (h : Good (a :: b :: (l ++ d :: w))) :
    Path (a :: b :: (l ++ d :: w)).toFinset l.length (l.length+1)
      ((a :: b :: (l ++ d :: w)).toFinset :: spine l.length ((a ∪ d) :: b :: (l ++ w)))
      (spine l.length (a :: b :: (l ++ d :: w))) := by
  induction l generalizing a b with
  | nil =>
    simp only [List.length_nil,List.nil_append]
    have q := (swap_leaves h).rev
    rw [tree_first a d,show (a :: d :: b :: w).toFinset = (a :: b :: d :: w).toFinset
      by simp [Finset.insert_comm]] at q
    exact q
  | cons c l ih =>
    simp only [List.length_cons,List.cons_append] at *
    have e : (a :: b :: c :: d :: (l ++ w)).toFinset =
      (a :: b :: c :: (l ++ d :: w)).toFinset := by ext; simp
    have g := h.change (((List.perm_middle.cons _).cons _).cons _)
    have p := prepend_bridge g (k:=l.length) (by simp)
    rw [e,show ((a ∪ c) :: (b ∪ c) :: d :: (l ++ w)).toFinset =
      ((a ∪ c) :: (b ∪ c) :: (l ++ d :: w)).toFinset by ext;simp] at p
    have q := (ih h.pair).pre h.retic
    rw [ret_first l.length a b]
    exact (p.join q).slack (by omega)

lemma extend_tree (h : Good (a :: d :: w)) (ok : k ≤ ((a ∪ d) :: w).length - 2) :
    ∃ z, Good z ∧ z.toFinset = ((a ∪ d) :: w).toFinset ∧
      Path (a :: d :: w).toFinset k (8 * k + 6)
       ((a :: d :: w).toFinset :: spine k z) (spine k (a :: d :: w)) := by
  cases k with
  | zero => exact ⟨_,h.combine,rfl,by rw [tree_first];exact .stay ..⟩
  | succ k =>
    cases w with
    | nil => simp at ok
    | cons b w =>
      simp only [List.length_cons] at ok
      let l := w.take (k+1)
      let t := w.drop (k+1)
      have hw : l ++ t = w := List.take_append_drop ..
      have e : l.length = k+1 := by simp [l];omega
      rw [←hw] at h ⊢
      have g : Good (a :: b :: (l ++ d :: t)) :=
        h.change ((List.perm_middle (a:=d) (l₁:=b :: l) (l₂:=t)).symm.cons _)
      have eq : (a :: b :: (l ++ d :: t)).toFinset =
        (a :: d :: b :: (l ++ t)).toFinset := by ext; simp; tauto
      have q := bring (t:=[a]) (l:=b :: l) (a:=d) (w:=t) g (k:=k+1) (by simp [e])
      simp only [List.nil_append,List.cons_append,List.length_cons,List.length_nil,
        eq,e] at q
      have p := slide g
      rw [e,eq] at p
      refine ⟨_,h.combine,rfl,(p.join q).slack ?_⟩
      simp only [toll,le_refl,ite_true];omega
end TemporalTraversal
