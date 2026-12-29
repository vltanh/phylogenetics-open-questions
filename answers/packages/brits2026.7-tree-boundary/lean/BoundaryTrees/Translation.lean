module

public import BoundaryTrees.Switch

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

/-- `prop:separation` Cycle port encodings form separated blocks. -/
theorem Proof.separation {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) : H.network.separated := by
  intro i j n
  obtain ⟨u,h⟩ := H.localCycles i j n
  by_cases k : ((H.cycle j).far u).Nonempty
  · obtain ⟨x,m⟩ := k
    refine ⟨(H.cycle i).point x,(H.cycle j).point u,fun y => ?_⟩
    by_cases l : (H.cycle j).samePort u y
    · exact Or.inr (point_eq.mpr l).symm
    exact Or.inl (point_eq.mpr (h y (by simp [Cycle.far,l]) x m))
  refine ⟨(H.cycle i).point o,(H.cycle j).point u,fun y => Or.inr ?_⟩
  by_contra b
  exact k ⟨y,by simp [Cycle.far,show ¬ (H.cycle j).samePort u y from
    fun z => b (point_eq.mpr z).symm]⟩

def Layout.encode (H : Layout X o) (c : H.Data) : H.network.Core := fun i => (c i).setting o

def Layout.decode (H : Layout X o) (s : H.network.Core) : H.Data :=
  fun i => (H.cycle i).read o (s i)

lemma Layout.identity (H : Layout X o) (s : H.network.Core) : H.encode (H.decode s) = s :=
  funext (fun i => read_setting (C := H.cycle i) (o := o) (s i))

lemma Layout.legal.encoded (h : H.legal D c a) :
    H.signal c a = H.network.mixture (H.encode c) a := by
  rw [Proof.mix]
  funext g
  rw [Layout.signal,extend,extend,one,one_mul,mul_comm]
  exact congrArg (fun x => x * ∏ s ∈ H.base.sides, factor s (a s) g)
    (prod_congr rfl (fun i _ => ((h.2 i).table o g).symm))

/-- `thm:translation` The cycle layout and the switch-table model agree for
strict inheritance weights. -/
theorem Proof.translation {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) : H.image D = H.network.image D false := by
  ext Q
  constructor
  · rintro ⟨c,a,h,rfl⟩
    exact ⟨H.encode c,a,fun i => (h.2 i).setting _,h.1,h.encoded⟩
  rintro ⟨s,a,v,w,rfl⟩
  have h : H.legal D (H.decode s) a :=
    ⟨w,fun i => read_active (C := H.cycle i) (o := o) _ (v i)⟩
  exact ⟨_,a,h,by rw [h.encoded,H.identity]⟩

end
end BoundaryTrees
