module

public import AnchoredCycle.Private
public import AnchoredCycle.Swap

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} [DecidableEq α] {s : Color → α → α} {g h : α} {d : ℕ}

theorem block_eq (s : Color → α → α) (g : α) :
    block s g = {s 0 g, s 1 g, s 2 g} := by
  rw [block, show (univ : Finset Color) = {0,1,2} from by decide]
  simp

theorem private_pair (hn : g ≠ h) :
    privateTaxa s {g,h} = (block s g \ block s h) ∪ (block s h \ block s g) := by
  ext x
  rw [private_iff, exists_mem_insert, erase_insert (by simp [hn])]
  have h₂ : ({g,h} : Finset α).erase h = {g} := by rw [erase_insert_of_ne hn]; simp
  simp only [mem_singleton, exists_eq_left, h₂]
  simp

theorem common_label (hs : Safe (2*d) s) (hd : 2 ≤ d) (hn : g ≠ h)
    (hc : (privateTaxa s {g,h}).card ≤ 4) :
    ∃ z ∈ block s g ∩ block s h,
       privateTaxa s {g,h} = (block s g).erase z ∪ (block s h).erase z := by
  have hl := hit_once hs hd hn
  have hh : (block s g ∩ block s h).card = 1 := by
    have hne : (block s g ∩ block s h).Nonempty := by
      by_contra! he
      have he' : Disjoint (block s g) (block s h) := disjoint_iff_inter_eq_empty.mpr he
      rw [private_pair hn, sdiff_eq_self_of_disjoint he', sdiff_eq_self_of_disjoint he'.symm,
        card_union_of_disjoint he', block_size hs (by omega), block_size hs (by omega)] at hc
      omega
    have := card_pos.mpr hne
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hh
  refine ⟨z, by rw [hz]; simp, ?_⟩
  rw [private_pair hn]
  ext x
  have hx : x ∈ block s g ∧ x ∈ block s h ↔ x = z := by
    rw [← mem_inter, hz, mem_singleton]
  simp only [mem_union,mem_sdiff,mem_erase]
  tauto

theorem decompose (hs : Safe (2*d) s) (hd : 1 ≤ d)
    {z : α} (hz : z ∈ block s g) :
    ∃ (u v : α) (a : Bool), (block s g).erase z = {u,v} ∧
      ∀ f : α → ℚ, sideCondition a (f u) (f v) (f z) →
        middle (f (s 0 g)) (f (s 1 g)) (f (s 2 g)) := by
  have hi := distinct_colors hs hd g
  have h01 : s 0 g ≠ s 1 g := hi.ne (by decide)
  have h02 : s 0 g ≠ s 2 g := hi.ne (by decide)
  have h12 : s 1 g ≠ s 2 g := hi.ne (by decide)
  rw [block_eq] at hz ⊢
  rcases (by simpa only [mem_insert, mem_singleton] using hz :
      z = s 0 g ∨ z = s 1 g ∨ z = s 2 g) with rfl | rfl | rfl
  · exact ⟨s 1 g,s 2 g,false,by rw [erase_insert (by simp [h01,h02])],fun _ h => h⟩
  · exact ⟨s 0 g,s 2 g,true,by rw [erase_insert_of_ne h01, erase_insert (by simp [h12])],fun _ h => h⟩
  · refine ⟨s 1 g,s 0 g,false,?_,?_⟩
    · rw [erase_insert_of_ne h02, erase_insert_of_ne h12, erase_singleton]
      exact pair_comm _ _
    · intro f h
      simpa [sideCondition, middle, or_comm] using h

end AnchoredCycle.Sparse
