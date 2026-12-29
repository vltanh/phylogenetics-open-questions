module

public import TemporalTraversal.Sweeps

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma swap_leaves (h : Good (a :: b :: c :: w)) :
    Path (a :: b :: c :: w).toFinset 0 1 (spine 0 (a :: b :: c :: w))
      (spine 0 (a :: c :: b :: w)) := by
  have x := h.spine_ok (k:=0) (by simp) (by simp)
  have y := h.tilt.spine_ok (k:=0) (by simp) (by simp)
  have eq : (a :: c :: b :: w).toFinset = (a :: b :: c :: w).toFinset := by
    simp [Finset.insert_comm]
  have z : a ∪ c ∪ b = a ∪ b ∪ c := by ext; simp;tauto
  rw [tree_first,tree_first] at x
  rw [tree_first,tree_first,z,eq] at y
  rw [tree_first,tree_first,tree_first a c,tree_first (a ∪ c),z,eq]
  exact join_head x y (spine_ne (by simp) _)

lemma hinge (h : Good (a :: b :: c :: d :: w)) :
    Path (a :: b :: c :: d :: w).toFinset 1 3 (spine 1 (c :: b :: a :: d :: w))
      (spine 1 (d :: b :: a :: c :: w)) := by
  have g := h.spin.tilt
  have j := h.next.spin.tilt
  have lr := (swap_leaves g.pair).pre g.retic
  have rr := (swap_leaves j.pair).pre j.retic
  have l := (g.pair.tilt.spine_ok (k:=0) (by simp) (by simp)).pre (e:=.reticulation)
    (A:=(c :: b :: a :: d :: w).toFinset)
    (by simpa only [List.toFinset_cons,Finset.insert_comm] using g.retic)
  have r := (j.pair.tilt.spine_ok (k:=0) (by simp) (by simp)).pre (e:=.reticulation)
    (A:=(d :: b :: a :: c :: w).toFinset)
    (by simpa only [List.toFinset_cons,Finset.insert_comm] using j.retic)
  have eq : (d :: b :: a :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset := by
    simp [Finset.insert_comm]
  have z : d ∪ a ∪ c = c ∪ a ∪ d := by ext; simp;tauto
  rw [←eq_triple a b c,tree_first,credit,Nat.zero_add] at l
  rw [eq,tree_first,z,credit,Nat.zero_add] at r
  have p := join_head l r (spine_ne (by simp) _)
  rw [←eq_triple a b c,tree_first (c ∪ a) d,credit,Nat.zero_add] at lr
  rw [eq,tree_first (d ∪ a) c,z,credit,Nat.zero_add] at rr
  rw [ret_first,ret_first,←eq_triple a b c,eq]
  exact (lr.join p).join rr.rev

lemma pivot_boundary (h : Good (a :: b :: c :: d :: w)) :
    Path (a :: b :: c :: d :: w).toFinset 1 5 (spine 1 (a :: b :: c :: d :: w))
      (spine 1 (a :: b :: d :: c :: w)) := by
  have f := sweep_base h.next
  rw [show (a :: b :: d :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset by
        simp [Finset.insert_comm]] at f
  exact ((sweep_base h).join (hinge h)).join f.rev

lemma tail_swap (h : Good (a :: b :: l ++ c :: d :: w))
    (ok : k ≤ l.length + 2 + w.length) :
    Path (a :: b :: l ++ c :: d :: w).toFinset k 5
      (spine k (a :: b :: l ++ c :: d :: w)) (spine k (a :: b :: l ++ d :: c :: w)) := by
  induction l generalizing a b k with
  | nil =>
    simp only [List.cons_append,List.nil_append,List.length_nil] at *
    match k with
    | 0 =>
      rw [tree_first,tree_first a b (d :: c :: w)]
      have p := (swap_leaves h.combine).pre h.tree
      rw [show (a :: b :: d :: c :: w).toFinset = (a :: b :: c :: d :: w).toFinset by
        simp [Finset.insert_comm]]
      exact p.slack (by decide)
    | 1 => exact pivot_boundary h
    | k+2 => exact (swap_pivots h (by omega)).slack (by decide)
  | cons p t ih =>
    simp only [List.cons_append,List.length_cons] at *
    have eq : (a :: b :: p :: (t ++ d :: c :: w)).toFinset =
        (a :: b :: p :: (t ++ c :: d :: w)).toFinset := by simp [Finset.insert_comm]
    cases k with
    | zero =>
      rw [tree_first,tree_first a b (p :: (t ++ d :: c :: w)),eq]
      exact (ih (k:=0) h.combine (by omega)).pre h.tree
    | succ k =>
      rw [ret_first,ret_first k a b p,eq]
      exact (ih (k:=k) h.pair (by omega)).pre h.retic
end TemporalTraversal
