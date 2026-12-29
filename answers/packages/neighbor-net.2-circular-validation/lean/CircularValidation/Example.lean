module

public import CircularValidation.Stability

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def reorder : Order 5 where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by decide
  right_inv := by decide

def treeWeight (p : Chord 5) : ℝ :=
  (if p = (0,2) then 2 else 0) + (if p = (0,3) then 3 else 0)

lemma additive_base : fourPoint (reconstruct treeWeight) := by
  intro t _
  by_contra y
  have h : ∀ p ∈ chords 5, 0 ≤ treeWeight p := by
    intro p _; unfold treeWeight; split_ifs <;> norm_num
  obtain ⟨p,_,q,_,r,i,j⟩ := crossing_from_gap h y
  have u (p : Chord 5) (e : 0 < treeWeight p) : p.1 = 0 := by
    unfold treeWeight at e
    split_ifs at e <;> norm_num at e
    all_goals subst p; rfl
  have z := (u p i).trans (u q j).symm
  rcases r with k|k
  · exact k.1.ne z
  · exact k.1.ne z.symm

lemma base_eq (i j : Fin 5) (e : i ≠ j) :
    misorderedTree i j = 2 + inOrder reorder (reconstruct treeWeight) i j := by
  have a : ((0,2) : Chord 5) ∈ chords 5 := by rw [chord_iff];decide
  have b : ((0,3) : Chord 5) ∈ chords 5 := by rw [chord_iff];decide
  simp [inOrder,reconstruct,treeWeight,add_mul,sum_add_distrib,ite_mul,a,b]
  unfold misorderedTree
  rw [ite_eq_right e,add_assoc]
  rfl

lemma base_gap (a b c x y z : ℝ) (d : a = 4 + x) (e : b = 4 + y) (f : c = 4 + z) :
    max a (max b c) - max (min a b) (max (min a c) (min b c)) =
      max x (max y z) - max (min x y) (max (min x z) (min y z)) := by
  rw [d,e,f]
  simp only [← add_max,← add_min]
  abel

lemma bad_tree : fourPoint misorderedTree := by
  intro t e
  rw [← (additive_base.reindex reorder) t e,gap_form,gap_form]
  rcases t with ⟨a,b,c,d⟩
  simp [Quartet.distinct] at e
  obtain ⟨⟨x,y,z⟩,⟨p,q⟩,l⟩ := e
  apply base_gap <;> simp only [firstSum,thirdSum,diagonal,base_eq _ _ x,base_eq _ _ y,
    base_eq _ _ z,base_eq _ _ p,base_eq _ _ q,base_eq _ _ l] <;> ring

/-- `ex:wrong` An additive matrix in an incorrect order has positive crossing coordinates. -/
theorem Proof.wrong_order_example :
    fourPoint misorderedTree ∧ coefficient misorderedTree (0, 2) = 3 ∧
      coefficient misorderedTree (1, 3) = 2 ∧ coefficient misorderedTree (0, 3) < 0 ∧
      gap misorderedTree (witness (0, 2) (1, 3)) = 0 := by
  refine ⟨bad_tree,?_,?_,?_,bad_tree _ ?_⟩
  · norm_num [coefficient,after,misorderedTree,splitDistance]
  · norm_num [coefficient,after,misorderedTree,splitDistance]
  · norm_num [coefficient,after,misorderedTree,splitDistance]
  · unfold witness Quartet.distinct;decide

end
end CircularValidation
