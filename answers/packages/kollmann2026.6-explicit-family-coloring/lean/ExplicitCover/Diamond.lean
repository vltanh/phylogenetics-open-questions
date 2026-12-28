module

public import ExplicitCover.Search
public import ExplicitCover.Hybrid

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}

def crown : Network :=
  ⟨0,{(0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6)}⟩

def depth (u : ℕ) : ℕ := if u = 0 then 0 else if u ≤ 2 then 1 else if u = 6 then 3 else 2

def Layered (B : Network) (d : ℕ → ℕ) := ∀ u v, B.E u v → d v = d u + 1

lemma Layered.rise {d : ℕ → ℕ} (g : Layered B d) (p : B.Before x y) : d x < d y := by
  induction p with
  | single e => rw [g _ _ e];omega
  | tail _ e ih => rw [g _ _ e];omega

lemma Layered.normal {d : ℕ → ℕ} (g : Layered B d) (h : B.TreeChild) : B.Normal := by
  refine ⟨h,?_⟩
  rintro ⟨u,v⟩ a p
  change TransGen (arcRel (B.arcs.erase (u,v))) u v at p
  have q := g u v a
  cases p with
  | single e => exact (mem_erase.mp e).1 rfl
  | tail k e =>
    have rise := g _ _ (mem_erase.mp e).2
    have w := g.rise (TransGen.mono (show arcRel (B.arcs.erase (u,v)) ≤ B.E from
      fun _ _ f => (mem_erase.mp f).2) _ _ k)
    omega

lemma Layered.rename {d : ℕ → ℕ} (g : Layered B d) (σ : Perm) :
    Layered (B.ren σ) (d ∘ σ.symm) := by
  intro u v
  obtain ⟨u,rfl⟩ := σ.surjective u
  obtain ⟨v,rfl⟩ := σ.surjective v
  simp
  exact g _ _

lemma TreeChild.ren (h : N.TreeChild) (σ : Perm) : (N.ren σ).TreeChild := by
  refine ⟨h.1.ren σ,?_⟩
  intro x hx ho
  obtain ⟨u,rfl⟩ := σ.surjective x
  rw [ren_out] at ho
  obtain ⟨v,hv,e⟩ := h.2 u ((ren_node σ).mp hx) ho
  exact ⟨σ v,by simp [mem_children.mp hv],by rw [ren_in,e]⟩


lemma crown_height : Layered crown depth := by
  intro u v e
  simp [E,arcRel,crown] at e
  grind [depth]

lemma crown_tc : crown.TreeChild := by
  refine ⟨⟨?_,.inl ?_,fun u p => lt_irrefl _ (crown_height.rise p),?_⟩,?_⟩
  all_goals decide

lemma crown_size : crown.reticulations.card = 1 ∧ crown.leaves.card = 3 ∧
    4 ∈ crown.leaves ∧ crown.arcs ≠ ∅ := by decide

set_option maxRecDepth 4000 in
lemma crown_row : crown.SequenceOK true [(6,4),(6,5),(5,4)] := by
  refine ⟨(live_iff crown_tc.1).mp ?_,fun _ => (tc_iff _).mp ?_⟩
  all_goals decide

lemma move_away (X W : Finset ℕ) :
    ∃ σ : Perm, Disjoint (X.image σ) W := by
  let f : ↥X → ℕ := fun i => W.sup id + 1 + i.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Nat.add_left_cancel e)
  let e := Equiv.ofInjective _ inj
  refine ⟨e.extendSubtype,disjoint_left.mpr ?_⟩
  intro v hv h
  obtain ⟨u,m,rfl⟩ := mem_image.mp hv
  rw [Equiv.extendSubtype_apply_of_mem e _ m] at h
  have le := Finset.le_sup (s := W) (f := id) h
  change W.sup id + 1 + u ≤ W.sup id at le
  omega

end
end Network
end Raw

end ExplicitCover
