module

public import TemporalTraversal.Adjacent

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma adjacent (h : Good (l ++ a :: b :: w)) (ok : k ≤ l.length + w.length) :
    Path (l ++ a :: b :: w).toFinset k (swapCost k l.length)
      (spine k (l ++ a :: b :: w)) (spine k (l ++ b :: a :: w)) := by
  match l with
  | [] =>
    simp only [List.nil_append]
    rw [arm_flip]
    exact .stay ..
  | [c] =>
    simp only [List.singleton_append, List.length_singleton,swapCost,ite_true] at *
    cases k with
    | zero => exact swap_leaves h
    | succ k =>
      have p := sweep h.exchange (k:=k) (by omega)
      rw [eq_swap a,arm_flip _ a,arm_flip _ b] at p
      exact p.slack (by omega)
  | c :: d :: t =>
    simp only [List.length_cons,swapCost,Nat.succ.injEq,Nat.succ_ne_zero,ite_false] at *
    exact tail_swap h (by omega)

def toll (k i : ℕ) := if i ≤ 1 then 2*k else 0

lemma bring (h : Good (t ++ l ++ a :: w)) (ok : k ≤ (t ++ l ++ a :: w).length - 2) :
    Path (t ++ l ++ a :: w).toFinset k (5*l.length + toll k t.length)
      (spine k (t ++ l ++ a :: w)) (spine k (t ++ a :: (l ++ w))) := by
  induction l generalizing t with
  | nil =>
    simp only [List.append_nil,List.nil_append]
    exact .stay ..
  | cons b l ih =>
    have p := ih (t:=t ++ [b]) (by simpa using h) (by simpa using ok)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at p
    have g : Good (t ++ b :: a :: (l ++ w)) := by
      rw [List.append_assoc,List.cons_append] at h
      exact h.change ((List.perm_middle.cons _).append_left _)
    have e : (t ++ b :: a :: (l ++ w)).toFinset = (t ++ b :: (l ++ a :: w)).toFinset := by
      ext; simp
    have j := adjacent g (k:=k) (by simp only [List.length_append,List.length_cons] at *; omega)
    rw [e] at j
    simp only [List.append_assoc,List.cons_append]
    exact (p.join j).slack (by
      simp only [List.length_cons,toll,swapCost]
      split_ifs <;> omega)

lemma pull (h : Good (t ++ w)) (hw : (t ++ w).toFinset = A)
    (mb : a ∈ A) (na : a ∉ t) (ok : k ≤ A.card - 2) :
    ∃ z, Good (t ++ a :: z) ∧ (t ++ a :: z).toFinset = A ∧
    Path A k (5*A.card+2*k) (spine k (t ++ w)) (spine k (t ++ a :: z)) := by
  have mem : a ∈ w := by rw [←hw] at mb;simpa [na] using mb
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  refine ⟨l ++ r,h.change (List.perm_middle.append_left _),?_,?_⟩
  · rw [←hw];ext;simp
  rw [←List.append_assoc] at h hw ⊢
  have e := hw ▸ h.count
  have x := bring h (k:=k) (by omega)
  rw [hw] at x
  exact x.slack (by
    simp only [List.length_append,List.length_cons] at e
    unfold toll;split <;> omega)

lemma Good.splitTwo (g : Good (a :: b :: t)) (h : Good w)
    (eq : (a :: b :: t).toFinset = w.toFinset) (ok : k ≤ w.length - 2) :
    ∃ z, Good (a :: b :: z) ∧ (a :: b :: z).toFinset = w.toFinset ∧
    Path w.toFinset k (2*(5*w.length+2*k)) (spine k w) (spine k (a :: b :: z)) := by
  have mb : b ∈ w.toFinset := by rw [←eq];simp
  have ma : a ∈ w.toFinset := by rw [←eq];simp
  obtain ⟨z,hz,ez,p⟩ := pull (A:=w.toFinset) (t:=[]) (w:=w) h rfl ma (by simp) (k:=k) (by rwa [h.count])
  have ab : b ≠ a := fun h => (List.nodup_cons.mp g.1).1 (by simp [h])
  obtain ⟨l,hl,el,q⟩ := pull (t:=[a]) (w:=z) hz ez mb (by simp [ab]) (k:=k) (by rwa [h.count])
  refine ⟨l,hl,el,?_⟩
  rw [Nat.two_mul,←h.count]
  exact p.join q
end TemporalTraversal
