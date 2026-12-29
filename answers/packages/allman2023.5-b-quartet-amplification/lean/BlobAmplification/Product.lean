module

public import BlobAmplification.MatrixDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import BlobAmplification.Masks
public import BlobAmplification.Extremal

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U F q : Finset α} {T : Table α} {B D : Finset (Finset α)}
    {a b c : α}

/-- `lem:product` A positive integer product entry detects a common neighbor. -/
theorem entry_positive (U P : Finset α) (B : Finset (Finset α)) (a b : α) :
    0 < ∑ z ∈ U, pairEntry B P a z * pairEntry B P b z ↔ squareEntry U B P a b := by
  constructor
  · intro h
    by_contra hn
    apply Nat.ne_of_gt h
    apply sum_eq_zero
    intro z hz
    by_cases ha : adjacent B P a z
    · have hb : ¬ adjacent B P b z := fun hb => hn ⟨z,hz,ha,hb⟩
      simp [pairEntry,hb]
    simp [pairEntry,ha]
  rintro ⟨z,hz,ha,hb⟩
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,hz, by
    rw [pairEntry,pairEntry,ite_eq_left ha,ite_eq_left hb]
    decide⟩

/-- `lem:product` The common neighbor is exactly a shared replacement taxon. -/
theorem squareEntry_iff (U : Finset α) (B : Finset (Finset α))
    (ha : a ∈ q) (hb : b ∈ q) (hne : a ≠ b) :
    squareEntry U B ((q.erase a).erase b) a b ↔
      ∃ z ∈ U \ q, swapRow q a z ∈ B ∧ swapRow q b z ∈ B := by
  let P := (q.erase a).erase b
  have hrow (z : α) :
      ({a,z} ∪ P : Finset α) = swapRow q b z ∧
      ({b,z} ∪ P : Finset α) = swapRow q a z := by
    constructor
    · rw [pair_comm,insert_union,singleton_union]
      unfold P
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hne,ha⟩)]
      rfl
    · rw [pair_comm,insert_union,singleton_union]
      unfold P
      rw [insert_erase (mem_erase.mpr ⟨hne.symm,hb⟩)]
      rfl
  constructor
  · rintro ⟨z,hz,⟨_,hzn,haz,he⟩,_,_,hbz,hf⟩
    have he' := hrow z
    rw [show ({a,z} ∪ (q.erase a).erase b : Finset α) = _ from he'.1] at he
    rw [show ({b,z} ∪ (q.erase a).erase b : Finset α) = _ from he'.2] at hf
    exact ⟨z,mem_sdiff.mpr ⟨hz,fun h => hzn (mem_erase.mpr
      ⟨hbz.symm,mem_erase.mpr ⟨haz.symm,h⟩⟩)⟩,hf,he⟩
  rintro ⟨z,hz,hx,hy⟩
  obtain ⟨hzu,hzq⟩ := mem_sdiff.mp hz
  have hza : a ≠ z := fun e => hzq (e ▸ ha)
  have hzb : b ≠ z := fun e => hzq (e ▸ hb)
  have hzp : z ∉ P := fun h => hzq (mem_of_mem_erase (mem_of_mem_erase h))
  exact ⟨z,hzu,⟨by simp,hzp,hza,(hrow z).1.symm ▸ hy⟩,
    ⟨by simp,hzp,hzb,(hrow z).2.symm ▸ hx⟩⟩

theorem square_iff :
    q ∈ square U T B ↔ q ∈ B ∨ (q ∈ quartets U ∧
      ∃ a ∈ q, ∃ b ∈ q, a ≠ b ∧ ({a,b} : Finset α) ∉ T q ∧
        ∃ z ∈ U \ q, swapRow q a z ∈ B ∧ swapRow q b z ∈ B) := by
  rw [square,mem_union,mem_filter]
  apply or_congr_right
  constructor
  · rintro ⟨hq,a,ha,b,hb,hne,ht,h⟩
    exact ⟨hq,a,ha,b,hb,hne,ht,(squareEntry_iff U B ha hb hne).mp h⟩
  rintro ⟨hq,a,ha,b,hb,hne,ht,h⟩
  exact ⟨hq,a,ha,b,hb,hne,ht,(squareEntry_iff U B ha hb hne).mpr h⟩

theorem round_iff :
    q ∈ round U T B ↔ q ∈ B ∨ (∃ F ⊆ U, F.card = 5 ∧ trigger T B F ∧ q ∈ quartets F) := by
  simp only [round,mem_union,mem_biUnion,mem_filter,mem_powersetCard,and_assoc]

/-- `thm:square` One product round only derives ordinary conclusions. -/
theorem square_to_round (U : Finset α) (T : Table α) (B : Finset (Finset α)) :
    square U T B ⊆ round U T B := by
  intro q hq
  apply round_iff.mpr
  rcases square_iff.mp hq with hk | ⟨hq,a,ha,b,hb,hab,ht,z,hz,haz,hbz⟩
  · exact Or.inl hk
  obtain ⟨hsub,h4⟩ := mem_powersetCard.mp hq
  obtain ⟨hzu,hzq⟩ := mem_sdiff.mp hz
  have hza : z ≠ a := fun h => hzq (h.symm ▸ ha)
  have hzb : z ≠ b := fun h => hzq (h.symm ▸ hb)
  refine Or.inr ⟨insert z q,insert_subset hzu hsub,by rw [card_insert_of_notMem hzq,h4],?_,
    mem_powersetCard.mpr ⟨subset_insert _ _,h4⟩⟩
  refine ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,hab,?_,?_,
    z,mem_insert_self _ _,hza,hzb,Or.inr ?_⟩
  · rw [erase_insert_of_ne hza]
    exact haz
  · rw [erase_insert_of_ne hzb]
    exact hbz
  rwa [erase_insert hzq]
theorem pair_square (hf : F ⊆ U) (h5 : F.card = 5) (ha : a ∈ F) (hb : b ∈ F)
    (hab : a ≠ b) (hA : F.erase a ∈ B) (hB : F.erase b ∈ B)
    (hc : c ∈ F) (hca : c ≠ a) (hcb : c ≠ b)
    (ht : ({a,b} : Finset α) ∉ T (F.erase c)) :
    F.erase c ∈ square U T B := by
  apply square_iff.mpr
  exact Or.inr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hf,
    by rw [card_erase_of_mem hc,h5]⟩,
    a,mem_erase.mpr ⟨hca.symm,ha⟩,b,mem_erase.mpr ⟨hcb.symm,hb⟩,hab,ht,c,
    mem_sdiff.mpr ⟨hf hc,notMem_erase _ _⟩,by rwa [swap_erase hc hca.symm],
    by rwa [swap_erase hc hcb.symm]⟩

theorem three_square (hT : Matching U T) (hf : F ⊆ U) (h5 : F.card = 5)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hA : F.erase a ∈ B) (hB : F.erase b ∈ B)
    (hc : c ∈ F) (hca : c ≠ a) (hcb : c ≠ b) (hC : F.erase c ∈ B) :
    quartets F ⊆ square U T B := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := row_erase h5 hq
  by_cases hza : z = a
  · exact mem_union_left _ (hza.symm ▸ hA)
  by_cases hzb : z = b
  · exact mem_union_left _ (hzb.symm ▸ hB)
  by_cases hzc : z = c
  · exact mem_union_left _ (hzc.symm ▸ hC)
  by_cases h : ({a,b} : Finset α) ∈ T (F.erase z)
  · have he := hT _ (quartets_mono hf hq) a (mem_erase.mpr ⟨Ne.symm hza,ha⟩)
      b (mem_erase.mpr ⟨Ne.symm hzb,hb⟩) c (mem_erase.mpr ⟨Ne.symm hzc,hc⟩) hcb.symm h
    exact pair_square hf h5 ha hc hca.symm hA hC hz hza hzc he
  exact pair_square hf h5 ha hb hab hA hB hz hza hzb h

/-- `thm:square` Two product rounds include every ordinary conclusion under the partner restriction. -/
theorem round_to_squares (hT : Matching U T) (B : Finset (Finset α)) :
    round U T B ⊆ square U T (square U T B) := by
  intro q hq
  rcases round_iff.mp hq with hk | ⟨F,hf,h5,htrigger,hq'⟩
  · exact mem_union_left _ (mem_union_left _ hk)
  obtain ⟨a,ha,b,hb,hab,hA,hB,c,hc,hca,hcb,hc'⟩ := htrigger
  have hC : F.erase c ∈ square U T B :=
    hc'.elim (fun h => mem_union_left _ h) (pair_square hf h5 ha hb hab hA hB hc hca hcb)
  exact three_square hT hf h5 ha hb hab (mem_union_left _ hA) (mem_union_left _ hB)
    hc hca hcb hC hq'

/-- `lem:round` Fixed points of simultaneous inference are precisely closed families. -/
theorem round_closed (U : Finset α) (T : Table α) (B : Finset (Finset α)) :
    round U T B = B ↔ Closed U T B := by
  constructor
  · intro he F hf h5 a ha b hb hab hA hB hw q hq
    exact he ▸ (round_iff.mpr
      (Or.inr ⟨F,hf,h5,⟨a,ha,b,hb,hab,hA,hB,hw⟩,hq⟩) : q ∈ round U T B)
  intro h
  refine Subset.antisymm ?_ subset_union_left
  intro q hq
  rcases round_iff.mp hq with h' | ⟨F,hf,h5,⟨a,ha,b,hb,hab,hA,hB,hw⟩,hq'⟩
  · exact h'
  exact h _ hf h5 a ha b hb hab hA hB hw q hq'

/-- `thm:square` A single product pass checks closedness. -/
theorem square_closed (hT : Matching U T) (B : Finset (Finset α)) :
    square U T B = B ↔ Closed U T B := by
  rw [← round_closed]
  constructor
  · intro h
    refine Subset.antisymm ?_ subset_union_left
    have hl := round_to_squares hT B
    rw [h,h] at hl
    exact hl
  intro h
  refine Subset.antisymm ?_ subset_union_left
  have hl := square_to_round U T B
  rwa [h] at hl

end BlobAmplification
