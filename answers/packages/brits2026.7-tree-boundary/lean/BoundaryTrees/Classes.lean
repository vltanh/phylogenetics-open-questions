module

public import BoundaryTrees.Compact

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {D : Law} {p : Bool}
    {c : N.Core} {d : M.Core} {r t : X → Character} {i j : Fin N.count}

lemma same_carrier (m : N.separated) (b : connectedPair r t)
    (a : carried (N.block i).port r) (h : carried (N.block j).port t) : i = j := by
  by_contra ne
  obtain ⟨u,v,e⟩ := m i j ne
  obtain ⟨f,p⟩ := a
  obtain ⟨g,q⟩ := h
  obtain ⟨x,w,k⟩ := b (f u) (g v)
  rcases e x with l|l
  · exact w (by rw [← p,Function.comp_apply,l])
  exact k (by rw [← q,Function.comp_apply,l])

lemma carrier_of_visible (u : visible N c r) : ∃ i, carried (N.block i).port r := by
  rw [← in_profiles]
  by_contra h
  exact u.2 (missed h)

lemma propagate (m : N.separated) (a : carried (N.block i).port r)
    (n : linked N c r t) : carried (N.block i).port t := by
  induction n with
  | refl => exact a
  | tail _ k ih =>
    obtain ⟨j,b⟩ := carrier_of_visible k.2.1
    rw [same_carrier m k.2.2 ih b]
    exact b

lemma linked.visible (u : BoundaryTrees.visible N c r) (h : linked N c r t) :
    BoundaryTrees.visible N c t := by
  rcases Relation.ReflTransGen.cases_tail h with l|⟨_,_,k⟩
  · rw [l];exact u
  exact k.2.1

variable [Fintype X] [DecidableEq X]

lemma shared_visible (u : N.valid D p c) (v : M.valid D p d)
    (k : D.fit N.free M.free (N.core c) (M.core d)) (z : visible N c r) : visible M d r := by
  have e := k.1 r z.1.ne (z.1.outside _)
  rw [Proof.scores N D p c u,Proof.scores M D p d v] at e
  exact ⟨z.1,e ▸ z.2⟩

lemma shared_link (u : N.valid D p c) (v : M.valid D p d)
    (k : D.fit N.free M.free (N.core c) (M.core d)) (h : linked N c r t) : linked M d r t := by
  induction h with
  | refl => exact .refl
  | tail _ b ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨shared_visible u v k b.1,shared_visible u v k b.2.1,b.2.2⟩

/-- `thm:classes` Each connected class of visible labelings has a common
carrier in either network and preserves its entire list of coefficients. -/
theorem Proof.classes {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (m : N.separated) (n : M.separated)
    (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d)
    (k : D.fit N.free M.free (N.core c) (M.core d))
    (r : X → Character) (z : visible N c r) :
    ∃ i j, ∀ t, linked N c r t →
      carried (N.block i).port t ∧ carried (M.block j).port t ∧
      (c i).score t ≠ 0 ∧ (c i).score t = (d j).score t := by
  obtain ⟨i,a⟩ := carrier_of_visible z
  obtain ⟨j,b⟩ := carrier_of_visible (shared_visible u v k z)
  refine ⟨i,j,fun t h => ?_⟩
  have w := h.visible z
  have f := propagate m a h
  have g := propagate n b (shared_link u v k h)
  have y : (c i).score t ≠ 0 := by rw [← sole_score w.1 m f];exact w.2
  obtain ⟨l,⟨q,e⟩,_⟩ := Proof.carry N M m n D p c d u v k t w.1 i y
  rw [sole w.1 n q g] at e
  exact ⟨f,g,y,e⟩

end
end BoundaryTrees
