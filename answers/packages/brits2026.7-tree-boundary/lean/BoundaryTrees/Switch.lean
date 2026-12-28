module

public import BoundaryTrees.Blocks
public import BoundaryTrees.JC

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

lemma point_eq : C.point x = C.point y ↔ C.samePort x y := by
  rw [Cycle.point,Cycle.point,EmbeddingLike.apply_eq_iff_eq,Subtype.ext_iff]
  simp [Cycle.pattern,Cycle.samePort,funext_iff]

lemma group_sum (g : X → Character) (o : X) (s : Finset X)
    (n : ∀ x y, C.samePort x y → (x ∈ s ↔ y ∈ s)) :
    ∑ u ∈ C.group o s, groupSum C.point g u = ∑ x ∈ s, balance o g x := by
  have q (x y) (e : C.point x = C.point y) (k : y ∈ canonical o s) : x ∈ canonical o s := by
    have m := n x y (point_eq.mp e)
    unfold canonical at *
    split at k <;> simp_all
  rw [← canonical_balance]
  let t := canonical o s
  change ∑ u ∈ t.image C.point, groupSum C.point g u = ∑ x ∈ t, g x
  rw [← sum_fiberwise_of_maps_to (g := C.point)
    (t := t.image C.point) (fun _ hx => mem_image_of_mem _ hx) g]
  refine sum_congr rfl (fun u hu => ?_)
  obtain ⟨y,k,rfl⟩ := mem_image.mp hu
  unfold groupSum
  have e : (univ.filter fun x => C.point x = C.point y) =
      t.filter (fun x => C.point x = C.point y) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun a => ⟨q _ _ a k,a⟩,And.right⟩
  rw [e]

lemma CycleData.active.setting (d : b.active D) (o : X) : (b.setting o).valid D false := by
  refine ⟨fun _ => ⟨d.1.le,d.2.1.le,fun _ => ⟨d.1,d.2.1⟩⟩,?_⟩
  change ∀ i : Fin (C.n+2), D.accepts ((b.setting o).spec i)
  simp only [Fin.forall_fin_succ,CycleData.setting,Fin.cons_zero,Fin.cons_succ]
  exact d.2.2

lemma read_active (s : Setting (C.block o)) (m : s.valid D false) : (C.read o s).active D := by
  obtain ⟨i,j⟩ := (m.1 (0 : Fin 1)).2.2 rfl
  exact ⟨i,j,m.2 _,m.2 _,fun _ => m.2 _⟩

lemma read_setting (s : Setting (C.block o)) : (C.read o s).setting o = s := by
  obtain ⟨p,a⟩ := s
  change Fin (C.n+1+1) → Spectrum at a
  unfold CycleData.setting Cycle.read
  congr 1
  · exact funext (fun i : Fin 1 => congrArg p (Subsingleton.elim (0 : Fin 1) i))
  change (Fin.cons (α := fun _ : Fin (C.n+2) => Spectrum) (a (0 : Fin (C.n+2)))
    (Fin.cons (a (Fin.succ (0 : Fin (C.n+1)))) (fun i => a i.succ.succ))) = a
  simp only [funext_iff,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,forall_const,true_and]
  exact fun _ => trivial

lemma sum_bool_fun (f : (Fin 1 → Bool) → ℝ) :
    ∑ w, f w = f (fun _ => true) + f (fun _ => false) := by
  rw [← Fintype.sum_bool (fun b => f (fun _ => b))]
  exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ (fun w => congrArg f
    (funext fun i => congrArg w (Subsingleton.elim _ _)))

lemma CycleData.active.table (d : b.active D) (o : X) (g : X → Character) :
    (b.setting o).table (groupSum C.point g) = b.core (balance o g) := by
  have l (i) := group_sum (C := C) g o (C.left i) (fun _ _ m => m.2 i)
  have r (i) := group_sum (C := C) g o (C.right i)
    (fun _ _ m => by simp only [Cycle.right,mem_compl,mem_union,m.1,m.2 i])
  have z := group_sum (C := C) g o C.hub (fun _ _ m => m.1)
  rw [Setting.table]
  erw [sum_bool_fun]
  simp only [Setting.word,CycleData.setting,Cycle.block,weight,chance,Cycle.sides,
    ite_true,ite_false,Bool.false_eq_true,factor,CycleData.core,A,B]
  erw [Fin.prod_univ_succ (n := 0),Fin.prod_univ_succ (n := 0),
    Fin.prod_univ_succ (n := C.n+1),Fin.prod_univ_succ (n := C.n),
    Fin.prod_univ_succ (n := C.n+1),Fin.prod_univ_succ (n := C.n)]
  simp only [Finset.univ_eq_empty,prod_empty,mul_one,Fin.cons_zero,Fin.cons_succ,
    sum_empty,d.2.2.1.1.1.1,d.2.2.2.1.1.1.1,one_mul]
  have hl : (∏ i, b.back i (∑ u ∈ C.group o (C.left i), groupSum C.point g u)) =
      ∏ i, b.back i (∑ x ∈ C.left i, balance o g x) := by simp only [l]
  have hr : (∏ i, b.back i (∑ u ∈ C.group o (C.right i), groupSum C.point g u)) =
      ∏ i, b.back i (∑ x ∈ C.right i, balance o g x) := by simp only [r]
  erw [hl,hr,z]
  ring

end
end BoundaryTrees
