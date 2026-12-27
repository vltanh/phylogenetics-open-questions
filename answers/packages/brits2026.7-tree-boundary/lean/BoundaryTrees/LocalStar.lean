module

public import BoundaryTrees.Outside

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

structure Reps (C : Cycle X) (x y z : X) : Prop where
  zhub : z ∈ C.hub
  yout : y ∉ C.hub
  xl : ∀ i, x ∈ C.left i
  yo : ∀ i, y ∉ C.left i

lemma Reps.existsReps (C : Cycle X) : ∃ x y z, Reps C x y z := by
  obtain ⟨x,y,z,k,m,n,q⟩ := C.parents
  exact ⟨x,y,z,k,m,n,q⟩

lemma Reps.zl (a : Reps C x y z) (i : Fin C.n) : z ∉ C.left i :=
  disjoint_left.mp (C.disjoint i) a.zhub

lemma Reps.xout (a : Reps C x y z) : x ∉ C.hub :=
  disjoint_right.mp (C.disjoint C.edge) (a.xl _)

lemma Reps.xy (a : Reps C x y z) : x ≠ y := fun e => a.yo C.edge (e ▸ a.xl _)
lemma Reps.xz (a : Reps C x y z) : x ≠ z := fun e => a.xout (e.symm ▸ a.zhub)
lemma Reps.yz (a : Reps C x y z) : y ≠ z := fun e => a.yout (e.symm ▸ a.zhub)

lemma Reps.sparse (a : Reps C x y z) (p q t : Character) :
    C.sparse (singletonLabel x p + singletonLabel y q + singletonLabel z t) := by
  intro u v h k w
  have r := w.1
  have s := w.2 C.edge
  have m (u : X) (n : (singletonLabel x p + singletonLabel y q + singletonLabel z t) u ≠ 0) :
      u = x ∨ u = y ∨ u = z := by
    by_contra! f
    exact n (by simp [singletonLabel,f.1,f.2.1,f.2.2])
  have i := m u h
  have j := m v k
  have b := a.xl C.edge
  have c := a.yo C.edge
  have e := a.zhub
  have f := a.yout
  have l := a.xout
  grind

lemma Reps.core (a : Reps C x y z) (b : CycleData C) (p q t : Character) :
    b.core (singletonLabel x p + singletonLabel y q + singletonLabel z t) =
    threePort b.f b.A b.B p q t := by
  simp only [CycleData.core,Pi.add_apply,sum_add_distrib,sum_single,factor,Cycle.right,
    mem_compl,mem_union,a.xl,a.yo,a.zl,a.xout,a.yout,a.zhub,true_or,false_or,
    not_true_eq_false,not_false_eq_true,ite_false,ite_true,zero_add,add_zero,
    threePort,CycleData.f,CycleData.seg]

lemma Reps.external (a : Reps C x y z) (L : X → Spectrum) (m : ∀ k, positiveNormalized (L k))
    (p q t : Character) :
    ∏ u, L u ((singletonLabel x p + singletonLabel y q + singletonLabel z t) u) =
    L x p * L y q * L z t := by
  rw [singles_add L m _ _ (by simp [singletonLabel,a.xz.symm,a.yz.symm]),
    singles_add L m _ _ (by simp [singletonLabel,a.xy.symm]),singles _ m]

lemma normalized_div {f g : Spectrum} (u : positiveNormalized f) (v : positiveNormalized g) :
    positiveNormalized (fun h => f h / g h) :=
  ⟨by simp [u.1,v.1],fun _ => div_pos (u.2 _) (v.2 _)⟩

/-- `lem:pendant` Positive external channels cancel in the three-port criterion. -/
theorem Proof.pendant (f A B l r z : Spectrum) (i : positiveNormalized l)
    (j : positiveNormalized r) (k : positiveNormalized z) :
    star (pendantTriple f A B l r z) ↔ ∃ L R Z, starMatch f A B L R Z := by
  constructor
  · rintro ⟨L,R,Z,n,m,w,e⟩
    refine ⟨_,_,_,normalized_div n i,normalized_div m j,normalized_div w k,
      fun p q t b => ?_⟩
    have u := e p q t b
    unfold pendantTriple at u
    have hl := i.2 p
    have hr := j.2 q
    have hz := k.2 t
    field_simp
    linarith
  rintro ⟨L,R,Z,n,m,w,e⟩
  refine ⟨_,_,_,normalized_mul n i,normalized_mul m j,normalized_mul w k,
    fun p q t b => ?_⟩
  dsimp only [pendantTriple]
  rw [e p q t b];ring

/-- `prop:local` A tree-valued signal satisfies the three-port criterion at each
active cycle. -/
theorem Proof.local_test {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (i : Fin H.count) (m : singleTree o T (H.signal c a)) :
    localCriterion (c i).f (c i).A (c i).B := by
  obtain ⟨x,y,z,u⟩ := Reps.existsReps (H.cycle i)
  obtain ⟨L,k,j⟩ := Proof.isolate_cycle H D c a h i
  have v := (h.2 i).base
  apply (Proof.three_port_boundary _ _ _ v.ref v.bound v.posA v.posB v.share).mp
  apply (Proof.pendant _ _ _ _ _ _ (k x) (k y) (k z)).mp
  obtain ⟨A,B,C,n,l,t,e⟩ := Proof.triple _ _ _ m x y z
  refine ⟨A,B,C,n,l,t,fun p q r b => ?_⟩
  have w := e p q r b
  have f : ∑ x', (singletonLabel x p + singletonLabel y q + singletonLabel z r) x' = 0 := by
    simp only [Pi.add_apply,sum_add_distrib,sum_single,mem_univ,ite_true,b]
  dsimp only at w
  rw [j _ f (u.sparse _ _ _),u.core,u.external _ k] at w
  exact w

end
end BoundaryTrees
