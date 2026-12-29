module

public import BoundaryTrees.Cycles
public import BoundaryTrees.Marginals
public import BoundaryTrees.Sufficient

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

lemma CycleData.active.norm (d : b.active D) (I : Finset (Fin C.n)) :
    positiveNormalized (b.seg I) := by
  exact ⟨prod_eq_one (fun i _ => (d.2.2.2.2 i).1.1.1),
    fun _ => prod_pos fun i _ => (d.2.2.2.2 i).1.1.2 _⟩

lemma CycleData.active.bound (d : b.active D) (I : Finset (Fin C.n)) :
    unitBounded (b.seg I) := by
  intro k
  unfold seg
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact (mul_le_of_le_one_right ((d.2.2.2.2 i).1.1.2 k).le ih).trans ((d.2.2.2.2 i).1.2.1 k)

lemma CycleData.active.part (d : b.active D) (m : i ∈ I) (k : Character) :
    b.seg I k ≤ b.back i k := by
  rw [seg,← mul_prod_erase _ _ m]
  exact mul_le_of_le_one_right ((d.2.2.2.2 i).1.1.2 k).le (d.bound _ k)

lemma CycleData.active.base (d : b.active D) : Base b.f b.A b.B :=
  ⟨d.norm _,d.bound _,fun _ => mul_pos d.1 (d.2.2.1.1.1.2 _),
   fun _ => mul_pos (sub_pos.mpr d.2.1) (d.2.2.2.1.1.1.2 _),
   by rw [A,B,d.2.2.1.1.1.1,d.2.2.2.1.1.1.1];ring⟩

lemma CycleData.active.core (d : b.active D) : healthy b.core := by
  have v (i : Fin C.n) := (d.2.2.2.2 i).1.1
  constructor
  · have e (s : Finset X) (i : Fin C.n) : factor s (b.back i) 0 = 1 := by
      simp [factor,(v i).1]
    simpa only [CycleData.core,Pi.zero_apply,sum_const_zero,e,prod_const_one,mul_one] using
      d.base.share
  intro g
  exact add_pos (mul_pos (d.base.posA _) (prod_pos (fun i _ => (v i).2 _)))
    (mul_pos (d.base.posB _) (prod_pos (fun i _ => (v i).2 _)))

lemma CycleData.active.all_unit (d : b.active D) (e : b.f p = 1) (i : Fin C.n) :
    b.back i p = 1 :=
  le_antisymm ((d.2.2.2.2 i).1.2.1 p) (e ▸ d.part (mem_univ i) p)

lemma CycleData.active.nonunit (d : b.active D) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (e : b.f p = 1) (ne : b.back i ≠ identity) :
    b.back i q < 1 := by
  have a := (d.2.2.2.2 i).1
  have u := d.all_unit e i
  apply lt_of_le_of_ne (a.2.1 q)
  intro m
  have z := (a.2.2.2 r p q hr hp hq pr.symm qr.symm pq).1
  have j : b.back i r = 1 := by linarith [a.2.1 r]
  apply ne
  funext k
  by_cases y : k = 0
  · rw [y];exact a.1.1
  rcases char_cases p q r k hp hq hr pq pr qr y with h|h|h
  · rw [h];exact u
  · rw [h];exact m
  rw [h];exact j

lemma CycleData.active.matching (d : b.active D) (h : localCriterion b.f b.A b.B) :
    starMatch b.f b.A b.B b.L b.R b.Z :=
  (Proof.three_port_connectors _ _ _ d.base.ref d.base.bound d.base.posA d.base.posB
    d.base.share h).1

lemma CycleData.active.jc (d : b.active D) (m : D.model = .JC)
    (h : localCriterion b.f b.A b.B) : b.f = identity := by
  rcases h with c|⟨p,q,r,hp,hq,_,_,_,_,e,_,f,_⟩
  · exact c
  have eq : b.f p = b.f q := by
    unfold CycleData.f seg
    refine prod_congr rfl (fun i _ => ?_)
    have z := (d.2.2.2.2 i).1.2.2.1
    rw [m] at z
    exact z p q hp hq
  exact False.elim (f.ne (eq.symm.trans e))

end
end BoundaryTrees
