module

public import BoundaryTrees.Reduction

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

variable {T : TreeSplits X o}

lemma CycleData.reduced.spread (m : b.reduced i) (s : Fin C.n → Finset X) (g : X → Character) :
    (∏ j, factor (s j) (b.back j) g) = factor (s i) b.f g := by
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · rw [factor,factor,CycleData.f,CycleData.seg,prod_eq_single_of_mem i (mem_univ _)]
    intro j _ v
    rw [m.2 j v];rfl
  intro j _ v
  rw [m.2 j v];rfl

/-- `lem:replacement` A reduced cycle equals its connector star on all balanced
port sums, including assignments with several observations per port. -/
theorem Proof.replace {X : Type} [Fintype X] [DecidableEq X] (C : BoundaryTrees.Cycle X) (D : Law)
    (b : CycleData C) (d : b.active D) (i : Fin C.n) (m : b.reduced i) (g : X → Character)
    (z : ∑ x, g x = 0) :
    b.core g = factor (C.left i) b.L g * factor (C.right i) b.R g * factor C.hub b.Z g := by
  have u : ∑ x ∈ C.left i, g x + (∑ x ∈ C.right i, g x) + ∑ x ∈ C.hub, g x = 0 := by
    rw [add_right_comm,← sum_union (C.disjoint i).symm,Cycle.right,sum_add_sum_compl,z]
  rw [CycleData.core,m.spread,m.spread]
  exact (d.matching m.1).2.2.2 _ _ _ u

lemma atCut_norm {f : Spectrum} (m : positiveNormalized f) (o : X) (s t : Finset X) :
    positiveNormalized (atCut o s f t) := by
  unfold atCut;split
  · exact m
  exact normalized_id

lemma eval_cut (f : Spectrum) (q : canonical o s ∈ T.sides) (g : X → Character) :
    ∏ t ∈ T.sides, factor t (atCut o s f t) g = factor s f (balance o g) := by
  rw [prod_eq_single_of_mem _ q]
  · rw [atCut,ite_eq_left rfl,factor,canonical_balance];rfl
  intro t _ n
  rw [atCut,ite_eq_right n.symm];rfl

lemma CycleData.reduced.inserted (d : b.active D) (m : b.reduced i)
    (l : canonical o (C.left i) ∈ T.sides) (r : canonical o (C.right i) ∈ T.sides)
    (z : canonical o C.hub ∈ T.sides) (g : X → Character) :
    (∏ t ∈ T.sides, factor t (b.insert o i t) g) = b.core (balance o g) := by
  rw [Proof.replace _ _ _ d _ m _ (balanced o g)]
  rw [← eval_cut b.L l,← eval_cut b.R r,← eval_cut b.Z z]
  simp only [factor,insert,prod_mul_distrib]

lemma CycleData.reduced.insert_trimmed (d : b.active D) (m : b.reduced i)
    (l : canonical o (C.left i) ∈ T.sides) (r : canonical o (C.right i) ∈ T.sides)
    (z : canonical o C.hub ∈ T.sides) : trimmed T.sides (b.insert o i) := by
  have u := d.matching m.1
  refine ⟨T.nonempty,fun s f => ?_,fun s => normalized_mul
    (normalized_mul (atCut_norm u.1 _ _ _) (atCut_norm u.2.1 _ _ _))
      (atCut_norm u.2.2.1 _ _ _)⟩
  have a : canonical o (C.left i) ≠ s := fun e => f (e ▸ l)
  have c : canonical o (C.right i) ≠ s := fun e => f (e ▸ r)
  have k : canonical o C.hub ≠ s := fun e => f (e ▸ z)
  funext p
  simp [CycleData.insert,atCut,a,c,k,identity]

end
end BoundaryTrees
