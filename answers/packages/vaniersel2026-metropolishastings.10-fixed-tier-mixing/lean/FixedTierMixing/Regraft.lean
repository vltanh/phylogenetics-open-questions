module

public import FixedTierMixing.Tube
public import FixedTierMixing.Walk

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {N : V → Finset V} {J : ArcBag → V}
  {A B : ArcBag} {H T : Multiset ℕ} {l : ℕ}

lemma tail_prepend (action : TailAction N H T J) (x : TreeOn H T A) (y : TreeOn H T B)
    (edit : TailEdit A B) {z : V} (w : Reach N univ l (J B) z) :
    Reach N univ (l+1) (J A) z := by
  rcases action _ _ x y edit with eq|e
  · rw [eq]
    exact reach_extend w
  exact .cons (mem_univ _) e w

/-- `lem:growth` -/
theorem coordinate_path {V : Type*} [Fintype V] (N : V → Finset V)
    (H T : Multiset ℕ) (J : ArcBag → V) (action : TailAction N H T J)
    (A B : ArcBag) (x : TreeOn H T A) (y : TreeOn H T B)
    (change : CoordinateChange A B) : Reach N univ 3 (J A) (J B) := by
  cases tube_structure change with
  | empty A p c q d t a =>
    refine tail_prepend action x y ?_ .same
    convert TailEdit.atHost A p t a c q d using 1 <;> ac_rfl
  | tube A p c q d t a u v link =>
    have left := rotate (directed_mono link
      (fun _ e => Multiset.mem_add.mpr (Or.inl e))) x
    have right := rotate (directed_mono link
      (fun _ e => Multiset.mem_add.mpr (Or.inl e))) y
    refine tail_prepend action x left ?_ (tail_prepend action left right ?_
      (tail_prepend action right y ?_ .same))
    · convert TailEdit.atHost (A + arc q d) v t c a p u using 1 <;>
        (first | unfold bottom | unfold top) <;> ac_rfl
    · convert TailEdit.atHost (A + arc v a) p t u c q d using 1 <;>
        unfold top <;> ac_rfl
    · convert TailEdit.atHost (A + arc p c) q t d u v a using 1 <;>
        (first | unfold bottom | unfold top) <;> ac_rfl

end FixedTierMixing.Proof
