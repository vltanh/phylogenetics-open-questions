module

public import WangNetworkSpine.Components

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

def reach (M : Matrix n m) (x : Fin m) : Sites m :=
  univ.filter (InsideWalk M univ x)

lemma reach_iff : y ∈ reach M x ↔ InsideWalk M univ x y := by simp [reach]

lemma single_edge (h : conflicts M x y) : InsideWalk M univ x y :=
  .next (mem_univ _) h (.stay _ (mem_univ _))

lemma InsideWalk.join (h : InsideWalk M univ x y) (g : InsideWalk M univ y z) :
    InsideWalk M univ x z := by
  induction h with
  | stay => exact g
  | next d t _ ih => exact .next d t (ih g)

lemma InsideWalk.flip (h : InsideWalk M univ x y) : InsideWalk M univ y x := by
  induction h with
  | stay i t => exact .stay i t
  | next d t _ ih =>
    exact ih.join (single_edge ⟨by rw [inter_comm];exact t.1,t.2.2,t.2.1⟩)

lemma InsideWalk.limit (h : InsideWalk M univ x y) (g : InsideWalk M univ z x) :
    InsideWalk M (reach M z) x y := by
  induction h with
  | stay => exact .stay _ (reach_iff.mpr g)
  | next _ t _ ih => exact .next (reach_iff.mpr g) t (ih (g.join (single_edge t)))

lemma reach_eq (h : InsideWalk M univ x y) : reach M x = reach M y := by
  ext z
  exact reach_iff.trans (Iff.trans ⟨fun u => h.flip.join u,fun u => h.join u⟩ reach_iff.symm)

/-- `thm:partition` Reachability in the conflict graph supplies a partition on every matrix. -/
theorem Proof.partition_exists {n m : ℕ} (M : Matrix n m) :
    ∃ parts, ConflictPartition M parts := by
  refine ⟨univ.image (reach M),?_,?_,?_⟩
  · exact fun i => ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,reach_iff.mpr (.stay _ (mem_univ _))⟩
  · intro C c
    obtain ⟨z,_,rfl⟩ := mem_image.mp c
    refine ⟨⟨_,reach_iff.mpr (.stay _ (mem_univ _))⟩,?_,?_⟩
    · intro x t y u
      exact ((reach_iff.mp t).flip.join (reach_iff.mp u)).limit (reach_iff.mp t)
    · intro x t y u
      exact reach_iff.mpr ((reach_iff.mp t).join (single_edge u))
  · intro C c D d h
    obtain ⟨x,_,rfl⟩ := mem_image.mp c
    obtain ⟨y,_,rfl⟩ := mem_image.mp d
    exact disjoint_left.mpr fun _ t u =>
      h ((reach_eq (reach_iff.mp t)).trans (reach_eq (reach_iff.mp u)).symm)

end
end WangNetworkSpineChallenge
