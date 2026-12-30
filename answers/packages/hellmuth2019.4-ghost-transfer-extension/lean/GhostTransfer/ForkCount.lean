module

public import GhostTransfer.ForkShape

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Forks

def leaves (s : S) := (univ.filter fun v => I.event v = .leaf).filter fun v => I.species v = s
def grants (s : S) := (donors I).filter fun v => guide I v = s

theorem all_leaves : (∑ s, (leaves I s).card) = Fintype.card (Leaf I) := by
  have e := sum_fiberwise (univ.filter fun v => I.event v = .leaf) I.species (fun _ => (1:ℕ))
  simpa [leaves,Leaf,Fintype.card_subtype] using e

theorem all_grants : (∑ s, (grants I s).card) = (donors I).card := by
  have e := sum_fiberwise (donors I) (guide I) (fun _ => (1:ℕ))
  simpa [grants] using e

theorem upper_card (s : S) :
    ((net I).prev (.upper s)).card - 1 = (leaves I s).card + (grants I s).card := by
  have eq : (net I).prev (.upper s) =
      insert .crown (((leaves I s) ∪ (grants I s)).image Socket.gene) := by
    ext x
    simp only [prev_mem,link,mem_insert,mem_image,mem_union,leafAt,donateAt,leaves,grants,donors,mem_filter,mem_univ,
      true_and]
    constructor
    · rintro (h|⟨u,e,h⟩)
      · exact .inl h
      · exact .inr ⟨u,h,e.symm⟩
    · rintro (h|⟨u,h,e⟩)
      · exact .inl h
      · exact .inr ⟨u,e.symm,h⟩
  have dis : Disjoint (leaves I s) (grants I s) := by
    apply disjoint_left.mpr
    intro _ hl hg
    have l := (mem_filter.mp (mem_filter.mp hl).1).2
    have g := (mem_filter.mp (mem_filter.mp hg).1).2
    rw [l] at g
    contradiction
  rw [eq,card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ e => Socket.gene.inj e),
    card_union_of_disjoint dis,Nat.add_sub_cancel]

theorem lower_card (s : S) : ((net I).prev (.lower s)).card - 1 = (leaves I s).card := by
  have eq : (net I).prev (.lower s) = insert (.upper s) ((leaves I s).image Socket.gene) := by
    ext x
    simp only [prev_mem,link,mem_insert,mem_image,leafAt,leaves,mem_filter,mem_univ,true_and]
    constructor
    · rintro (h|⟨u,e,h⟩)
      · exact .inl h
      · exact .inr ⟨u,h,e.symm⟩
    · rintro (h|⟨u,h,e⟩)
      · exact .inl h
      · exact .inr ⟨u,e.symm,h⟩
  rw [eq,card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ e => Socket.gene.inj e),
    Nat.add_sub_cancel]

theorem hybrid_set : (net I).hybrids =
    univ.image Socket.upper ∪ univ.image Socket.lower := by
  ext x
  rw [Host.hybrids,mem_filter]
  have m : x ∈ (net I).nodes := mem_univ x
  cases x with
  | plant => simp [plant_in]
  | crown => simp [crown_in]
  | gene v => simp [gene_in]
  | tip s => simp [tip_in]
  | upper s => simp [m,upper_in I s]
  | lower s => simp [m,lower_in I s]

/-- `lem:forkrank` The paired hybrids give excess twice the gene leaf count plus the number of transfer vertices. -/
theorem count :
    (net I).hybrids.card = 2 * Fintype.card S ∧
    (net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  have dis : Disjoint (univ.image (Socket.upper (V := V) (S := S)))
      (univ.image Socket.lower) := by
    apply disjoint_left.mpr
    intro x m n
    obtain ⟨s,_,rfl⟩ := mem_image.mp m
    simp at n
  have up : Function.Injective (Socket.upper (V := V) (S := S)) := fun _ _ e => Socket.upper.inj e
  have lo : Function.Injective (Socket.lower (V := V) (S := S)) := fun _ _ e => Socket.lower.inj e
  constructor
  · rw [hybrid_set,card_union_of_disjoint dis,card_image_of_injective _ up,card_image_of_injective _ lo,
      card_univ,two_mul]
  · have sub : (net I).hybrids ⊆ (net I).nodes := filter_subset _ _
    unfold Host.excess
    rw [← sum_subset sub]
    · rw [hybrid_set,sum_union dis,sum_image up.injOn,sum_image lo.injOn]
      simp only [upper_card,lower_card,sum_add_distrib,all_leaves,all_grants]
      omega
    · intro x m n
      have : ¬ 2 ≤ ((net I).prev x).card := fun h => n (mem_filter.mpr ⟨m,h⟩)
      omega

end Forks

end
end GhostTransfer
