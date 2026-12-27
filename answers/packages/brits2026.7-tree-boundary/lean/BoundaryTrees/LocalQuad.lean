module

public import BoundaryTrees.LocalStar

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

structure Four (C : Cycle X) (x w y z : X) : Prop extends Reps C x y z where
  before : ∃ i, w ∉ C.left i
  after : ∃ j, w ∈ C.left j

def quad (x w y z : X) (p q r t : Character) :=
  singletonLabel x p + singletonLabel w q + singletonLabel y r + singletonLabel z t

def pre (C : Cycle X) (w : X) := univ.filter (fun i => w ∉ C.left i)

lemma pre_in : i ∈ pre C w ↔ w ∉ C.left i := by simp [pre]
lemma post_in : i ∈ (pre C w)ᶜ ↔ w ∈ C.left i := by simp [pre]

lemma Four.wo (a : Four C x w y z) : w ∉ C.hub := by
  obtain ⟨i,m⟩ := a.after
  exact disjoint_right.mp (C.disjoint i) m

lemma Four.wx (a : Four C x w y z) : w ≠ x := by
  obtain ⟨i,m⟩ := a.before
  exact fun e => m (e.symm ▸ a.xl i)

lemma Four.wy (a : Four C x w y z) : w ≠ y := by
  obtain ⟨i,m⟩ := a.after
  exact fun e => a.yo i (e ▸ m)

lemma Four.wz (a : Four C x w y z) : w ≠ z := fun e => a.wo (e.symm ▸ a.zhub)

lemma Four.sparse (a : Four C x w y z) (p q r t : Character) :
    C.sparse (quad x w y z p q r t) := by
  intro u v h k d
  obtain ⟨i,f⟩ := a.before
  obtain ⟨j,l⟩ := a.after
  have s := d.1
  have b := d.2 i
  have c := d.2 j
  have m (u) (n : quad x w y z p q r t u ≠ 0) : u = x ∨ u = w ∨ u = y ∨ u = z := by
    by_contra! e
    exact n (by simp [quad,singletonLabel,e.1,e.2.1,e.2.2.1,e.2.2.2])
  have e := m u h
  have g := m v k
  have m₁ := a.xl i
  have m₂ := a.yo i
  have m₃ := a.yo j
  have m₄ := a.zhub
  have m₅ := a.yout
  have m₆ := a.xout
  have m₇ := a.wo
  grind

lemma Four.core (a : Four C x w y z) (b : CycleData C) (p q r t : Character) :
    b.core (quad x w y z p q r t) =
    b.A t * (b.seg (pre C w) (q+r) * b.seg (pre C w)ᶜ r) +
    b.B t * (b.seg (pre C w) p * b.seg (pre C w)ᶜ (p+q)) := by
  let g := quad x w y z p q r t
  have hh : ∑ k ∈ C.hub, g k = t := by
    simp only [g,quad,Pi.add_apply,sum_add_distrib,sum_single,a.xout,a.yout,a.wo,a.zhub,
      ite_false,ite_true,zero_add]
  have rr : (∏ i, factor (C.right i) (b.back i) g) =
      b.seg (pre C w) (q+r) * b.seg (pre C w)ᶜ r := by
    rw [← prod_mul_prod_compl (pre C w),CycleData.seg,CycleData.seg]
    congr 1
    · refine prod_congr rfl (fun i hi => ?_)
      simp [factor,g,quad,sum_add_distrib,sum_single,Cycle.right,a.xl,a.yo,a.zl,
        a.yout,a.zhub,a.wo,pre_in.mp hi]
    refine prod_congr rfl (fun i hi => ?_)
    simp [factor,g,quad,sum_add_distrib,sum_single,Cycle.right,a.xl,a.yo,a.zl,
      a.yout,a.zhub,post_in.mp hi]
  have ll : (∏ i, factor (C.left i) (b.back i) g) =
      b.seg (pre C w) p * b.seg (pre C w)ᶜ (p+q) := by
    rw [← prod_mul_prod_compl (pre C w),CycleData.seg,CycleData.seg]
    congr 1
    · refine prod_congr rfl (fun i hi => ?_)
      simp [factor,g,quad,sum_add_distrib,sum_single,a.xl,a.yo,a.zl,pre_in.mp hi]
    refine prod_congr rfl (fun i hi => ?_)
    simp [factor,g,quad,sum_add_distrib,sum_single,a.xl,a.yo,a.zl,post_in.mp hi]
  change b.core g = _
  rw [CycleData.core,hh,rr,ll]

lemma Four.external (a : Four C x w y z) (L : X → Spectrum) (m : ∀ k, positiveNormalized (L k))
    (p q r t : Character) :
    ∏ u, L u (quad x w y z p q r t u) = L x p * L w q * L y r * L z t := by
  rw [quad,singles_add L m _ _ (by simp [singletonLabel,a.xz.symm,a.yz.symm,a.wz.symm]),
    singles_add L m _ _ (by simp [singletonLabel,a.xy.symm,a.wy.symm]),
    singles_add L m _ _ (by simp [singletonLabel,a.wx]),singles _ m]

end
end BoundaryTrees
