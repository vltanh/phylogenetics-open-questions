module

public import TemporalTraversal.Routes

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma eq_swap (a b : Cluster X) (w : List (Cluster X)) :
    (a :: b :: w).toFinset = (b :: a :: w).toFinset := by
  simp [Finset.insert_comm]

lemma eq_triple (a b c : Cluster X) (w : List (Cluster X)) :
    (a :: b :: c :: w).toFinset = (c :: b :: a :: w).toFinset := by
  simp [Finset.insert_comm]

lemma ret_first (k : ℕ) (a b c : Cluster X) (w : List (Cluster X)) :
    spine (k+1) (a :: b :: c :: w) =
    (a :: b :: c :: w).toFinset :: spine k ((a ∪ c) :: (b ∪ c) :: w) := by rw [spine]

lemma tree_first (a b : Cluster X) (w : List (Cluster X)) :
    spine 0 (a :: b :: w) =
    (a :: b :: w).toFinset :: spine 0 ((a ∪ b) :: w) := by rw [spine]

lemma arm_flip (k : ℕ) (a b : Cluster X) (w : List (Cluster X)) :
    spine k (a :: b :: w) = spine k (b :: a :: w) := by
  induction k generalizing a b w with
  | zero =>
    rw [tree_first,tree_first b,eq_swap a,Finset.union_comm a]
  | succ k ih =>
    cases w with
    | nil => rw [spine,spine,eq_swap]
    | cons c t =>
      rw [ret_first,ret_first,eq_swap a,ih]

lemma sweep_base (h : Good (a :: b :: c :: w)) :
    Path (a :: b :: c :: w).toFinset 1 1 (spine 1 (a :: b :: c :: w))
      (spine 1 (c :: b :: a :: w)) := by
  have j := h.spin.tilt
  have x := h.spine_ok (k:=1) (by simp) (by simp)
  have y := j.spine_ok (k:=1) (by simp) (by simp)
  rw [ret_first,tree_first] at x
  rw [ret_first,tree_first,←eq_triple a b c] at y
  have z : (c ∪ a) ∪ (b ∪ a) = (a ∪ c) ∪ (b ∪ c) := by ext; simp; tauto
  rw [z] at y
  rw [ret_first,tree_first,ret_first,tree_first,z,←eq_triple a b c]
  exact join_head x y (spine_ne (by simp) _)

lemma swap_pivots (h : Good (a :: b :: c :: d :: w)) (ok : k ≤ w.length) :
    Path (a :: b :: c :: d :: w).toFinset (k+2) 1 (spine (k+2) (a :: b :: c :: d :: w))
        (spine (k+2) (a :: b :: d :: c :: w)) := by
  have x := h.spine_ok (k:=k+2) (by simp) (by simp;omega)
  have y := h.next.spine_ok (k:=k+2) (by simp) (by simp;omega)
  have eq : (a :: b :: d :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset := by
    simp [Finset.insert_comm]
  have z (i : Cluster X) : i ∪ d ∪ c = i ∪ c ∪ d := by ext; simp; tauto
  rw [ret_first,ret_first] at x
  rw [ret_first,ret_first,z,z,eq] at y
  rw [ret_first,ret_first,ret_first (k+1) a b d,ret_first k (a ∪ d),z,z,eq]
  exact join_head x y (spine_ne (by simp) _)

lemma advance_arm (h : Good (a :: b :: c :: d :: w)) (ok : k ≤ w.length) :
    Path (a :: b :: c :: d :: w).toFinset (k+2) 1
      ((a :: b :: c :: d :: w).toFinset :: spine (k+1) (c :: (b ∪ d) :: (a ∪ d) :: w))
      (spine (k+2) (c :: b :: a :: d :: w)) := by
  have g := h.next.pair.spin.tilt
  have l := g.spine_ok (k:=k+1) (by simp) (by simpa using ok)
  have x : InTier (a :: b :: c :: d :: w).toFinset (k+2)
      ((a :: b :: c :: d :: w).toFinset :: spine (k+1) (c :: (b ∪ d) :: (a ∪ d) :: w)) := by
    refine l.pre (e:=.reticulation) ?_
    simpa only [List.toFinset_cons,Finset.insert_comm] using h.next.retic
  have y := h.spin.tilt.spine_ok (k:=k+2) (by simp) (by simp;omega)
  have z : c ∪ (a ∪ d) = c ∪ a ∪ d := (union_assoc ..).symm
  have z' : (b ∪ d) ∪ (a ∪ d) = b ∪ a ∪ d := by ext; simp
  rw [ret_first,ret_first,←eq_triple a b c] at y
  rw [ret_first,z,z'] at x
  rw [ret_first,z,z',ret_first,ret_first k (c ∪ a),←eq_triple a b c]
  exact join_head x y (spine_ne (by simp) _)

lemma sweep (h : Good (a :: b :: c :: w)) (ok : k ≤ w.length) :
    Path (a :: b :: c :: w).toFinset (k+1) (2*k+1) (spine (k+1) (a :: b :: c :: w))
      (spine (k+1) (c :: b :: a :: w)) := by
  induction k generalizing a b c w with
  | zero => exact sweep_base h
  | succ k ih =>
    cases w with
    | nil => simp at ok
    | cons d w =>
      have bound := Nat.le_of_succ_le_succ ok
      have p := swap_pivots h bound
      have q := (ih h.next.pair bound).pre h.next.retic
      have eq : (a :: b :: d :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset := by
        simp [Finset.insert_comm]
      rw [credit,eq] at q
      rw [ret_first (k+1) a b d,eq] at p
      exact ((p.join q).join (advance_arm h bound)).slack (by omega)
end TemporalTraversal
