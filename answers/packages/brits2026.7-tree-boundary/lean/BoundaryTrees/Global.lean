module

public import BoundaryTrees.Ports

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {B : Block X} {D : Law} {p : Bool}
    {c : N.Core} {r : X → Character}

/-- `thm:regions` All common signals of arbitrary switch tables. -/
theorem Proof.regions {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    N.image D p ∩ M.image D p =
    {Q | ∃ c d, N.valid D p c ∧ M.valid D p d ∧
       D.fit N.free M.free (N.core c) (M.core d) ∧ Q ∈ D.joint N.free M.free (N.core c) (M.core d)} := by
  ext Q
  simp only [Set.mem_inter_iff,Network.image_iff,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c,u,h⟩,d,v,k⟩
    refine ⟨c,d,u,v,?_,?_⟩
    · exact (Proof.fits D _ _ N.proper M.proper _ _ u.healthy_core v.healthy_core).mp ⟨Q,h,k⟩
    rw [← Proof.slices D _ _ N.proper M.proper _ _ u.healthy_core v.healthy_core]
    exact ⟨h,k⟩
  rintro ⟨c,d,u,v,_,k⟩
  rw [← Proof.slices D _ _ N.proper M.proper _ _ u.healthy_core v.healthy_core] at k
  exact ⟨⟨c,u,k.1⟩,d,v,k.2⟩

/-- `cor:exists` A core parameter test with no adjustable split channels. -/
theorem Proof.overlap {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    (N.image D p ∩ M.image D p).Nonempty ↔
    ∃ c d, N.valid D p c ∧ M.valid D p d ∧ D.fit N.free M.free (N.core c) (M.core d) := by
  rw [Proof.regions]
  constructor
  · rintro ⟨_,c,d,u,v,k,_⟩
    exact ⟨c,d,u,v,k⟩
  rintro ⟨c,d,u,v,k⟩
  obtain ⟨Q,h⟩ := (Proof.fits D _ _ N.proper M.proper _ _ u.healthy_core v.healthy_core).mpr k
  rw [Proof.slices D _ _ N.proper M.proper _ _ u.healthy_core v.healthy_core] at h
  exact ⟨Q,c,d,u,v,k,h⟩

/-- `prop:membership` Target recognition from core parameters. -/
theorem Proof.explain {X : Type} [Fintype X] [DecidableEq X] (N : Network X)
    (D : Law) (p : Bool) (Q : Signal X) : Q ∈ N.image D p ↔ N.explains D p Q := by
  constructor
  · intro h
    have q := Network.image_healthy h
    obtain ⟨c,v,u⟩ := (Network.image_iff _).mp h
    obtain ⟨j,l⟩ := (Proof.bridge D _ N.proper _ _ v.healthy_core q).mp u
    exact ⟨q,c,v,fun r ne z => (Proof.scores N D p c v r).symm.trans (j r ne z),l⟩
  rintro ⟨q,c,v,j,l⟩
  exact (Network.image_iff _).mpr ⟨c,v,(Proof.bridge D _ N.proper _ _ v.healthy_core q).mpr
    ⟨fun r ne z => (Proof.scores N D p c v r).trans (j r ne z),l⟩⟩

/-- `thm:new` Recognition of exactly the points gained by admitting unit eigenvalues,
with the inheritance convention fixed. -/
theorem Proof.new_points {X : Type} [Fintype X] [DecidableEq X] (N M : Network X)
    (D : Law) (p : Bool) (Q : Signal X) :
    Q ∈ N.additional M D p ↔
    N.explains D.boundary p Q ∧ M.explains D.boundary p Q ∧
    (¬N.explains D.interior p Q ∨ ¬M.explains D.interior p Q) := by
  simp only [Network.additional,Set.mem_sdiff,Set.mem_inter_iff,Proof.explain]
  tauto

/-- `prop:carriers` A nonzero diverse coefficient in a separated system forces a unique
matching block in any other separated system giving an intersection. -/
theorem Proof.carry {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (m : N.separated) (n : M.separated)
    (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d)
    (j : D.fit N.free M.free (N.core c) (M.core d))
    (r : X → Character) (z : diverse r) (i : Fin N.count) (h : (c i).score r ≠ 0) :
    ∃! k, carried (M.block k).port r ∧ (c i).score r = (d k).score r := by
  have a : carried (N.block i).port r := by
    by_contra b
    exact h (uncarried b)
  have e := j.1 r z.ne (z.outside _)
  rw [Proof.scores N D p c u,Proof.scores M D p d v,sole_score z m a] at e
  have ex : ∃ k, carried (M.block k).port r := by
    by_contra! f
    exact h (e.trans (sum_eq_zero (fun k _ => uncarried (f k))))
  obtain ⟨k,g⟩ := ex
  exact ⟨k,⟨g,e.trans (sole_score z n g d)⟩,fun _ t => sole z n t.1 g⟩

end
end BoundaryTrees
