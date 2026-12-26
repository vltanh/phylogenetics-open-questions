module
public import BNNICertificates.Root
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem binary.normal (h : binary n F) (hi : i ∈ «universe» n) :
    (∑ j ∈ («universe» n).erase i, mass (crown n i F) j) = 1 ∧
    ∀ s ∈ crown n i F, (∑ j ∈ s, mass (below (crown n i F) s) j) = 1 := by
  have eq : ((«universe» n).erase i).card = (crown n i F).card + 1 := by
    rw [card_erase_of_mem hi,crown,card_insert_of_notMem (h.root_absent hi),
      reroot,card_image_iff.mpr (h.inject _),«universe»,card_range,h.2.1]
    have := h.1
    omega
  have ne := card_pos.mp (eq ▸ Nat.succ_pos _ : 0 < ((«universe» n).erase i).card)
  exact ((h.rooted hi).saturated ne).2 eq

theorem binary.row_sum (h : binary n F) (hi : i ∈ «universe» n) :
    ∑ j ∈ («universe» n).erase i, weight F i j = 1 := by
  apply Eq.trans _ (h.normal hi).1
  apply sum_congr rfl
  intro j hj
  have jn := (mem_erase.mp hj).2
  have ne : («universe» n).erase i ∉ (reroot n i F).filter (fun t => j ∈ t) :=
    fun e => h.root_absent hi (mem_filter.mp e).1
  unfold mass weight
  rw [crown,filter_insert,ite_eq_left hj,card_insert_of_notMem ne,reroot,filter_image,
    card_image_iff.mpr ((h.inject i).mono (filter_subset _ _)),one_div,one_div,inv_pow,add_comm 1]
  simp only [mem_turn jn]

theorem binary.normal_side (h : binary n F) (hs : s ∈ F) :
    ∑ i ∈ s, mass (below F s) i = 1 := by
  have root : reroot n 0 F = F := by
    unfold reroot
    exact (image_congr (g := id) (fun t ht => by simp [turn,(h.2.2.1 _ ht).2.1])).trans image_id
  have no : ¬ («universe» n).erase 0 ⊆ s := by
    intro sub
    have bound := card_le_card sub
    rw [card_erase_of_mem h.anchor,«universe»,card_range] at bound
    have := (h.2.2.1 s hs).2.2.2
    have := h.1
    omega
  have z := (h.normal h.anchor).2 s (mem_insert_of_mem (root.symm ▸ hs))
  rwa [crown,root,below,filter_insert,ite_eq_right no] at z

theorem binary.opposite (h : binary n F) (hs : s ∈ F) (hi : i ∈ s) :
    ∑ j ∈ «universe» n \ s, mass (below (reroot n i F) («universe» n \ s)) j = 1 := by
  obtain ⟨sub,_,two,_⟩ := h.2.2.1 _ hs
  have in' := sub hi
  have no : ¬ («universe» n).erase i ⊆ «universe» n \ s := by
    intro bad
    have u := card_le_card bad
    rw [card_erase_of_mem in',card_sdiff_of_subset sub] at u
    have := card_le_card sub
    omega
  have mem : «universe» n \ s ∈ reroot n i F :=
    mem_image.mpr ⟨s,hs,by simp [turn,hi]⟩
  have z := (h.normal in').2 _ (mem_insert_of_mem mem)
  rwa [crown,below,filter_insert,ite_eq_right no] at z

end BNNICertificates
