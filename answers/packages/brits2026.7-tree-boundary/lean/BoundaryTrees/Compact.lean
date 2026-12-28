module

public import BoundaryTrees.Profiles
public import BoundaryTrees.Global

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {D : Law} {p : Bool}
    {c : N.Core} {d : M.Core} {r t : X → Character} {i j : Fin N.count}

lemma in_profiles : r ∈ N.profiles ↔ ∃ i, carried (N.block i).port r := by
  classical
  simp [Network.profiles,carried]

lemma missed (k : r ∉ N.profiles) : N.score c r = 0 :=
  sum_eq_zero (fun i _ => uncarried (fun h => k (in_profiles.mpr ⟨i,h⟩)))

/-- `lem:bound` The number of labelings to compare is bounded by a sum
of local table sizes. -/
theorem Proof.local_size {X : Type} (N : Network X) :
    N.profiles.card ≤ ∑ i, 4 ^ (N.block i).size := by
  classical
  unfold Network.profiles
  refine card_biUnion_le.trans (sum_le_sum (fun i _ => card_image_le.trans ?_))
  simp [Character,ZMod.card]

variable [Fintype X] [DecidableEq X]

lemma local_exact (u : N.valid D p c) (s : Finset X) :
    N.localSplit c s = splitSpectrum (N.core c) s := by
  funext h
  simp only [Network.localSplit,splitSpectrum,Proof.scores N D p c u]

lemma local_ratio (u : N.valid D p c) (v : M.valid D p d) (s : Finset X) :
    N.ratio M c d s = correction (N.core c) (M.core d) s := by
  funext h
  simp only [Network.ratio,correction,local_exact u,local_exact v]

/-- `thm:compact` An exact fit test using block tables and split lists only. -/
theorem Proof.compact {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d) :
    D.fit N.free M.free (N.core c) (M.core d) ↔ N.passes M D c d := by
  simp only [Law.fit,agrees,Network.passes,Proof.scores N D p c u,Proof.scores M D p d v,
    local_ratio u v]
  apply and_congr_left'
  constructor
  · exact fun m r _ => m r
  intro k r z f
  by_cases n : r ∈ N.profiles ∪ M.profiles
  · exact k r n z f
  rw [missed (fun h => n (mem_union_left _ h)),missed (N := M) (fun h => n (mem_union_right _ h))]

/-- `cor:compact` Nonemptiness of the intersection expressed entirely in internal
block parameters and local tests. -/
theorem Proof.intersects {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    (N.image D p ∩ M.image D p).Nonempty ↔
    ∃ c d, N.valid D p c ∧ M.valid D p d ∧ N.passes M D c d := by
  rw [Proof.overlap]
  constructor
  · rintro ⟨c,d,u,v,k⟩
    exact ⟨c,d,u,v,(Proof.compact _ _ _ _ _ _ u v).mp k⟩
  rintro ⟨c,d,u,v,k⟩
  exact ⟨c,d,u,v,(Proof.compact _ _ _ _ _ _ u v).mpr k⟩

end
end BoundaryTrees
