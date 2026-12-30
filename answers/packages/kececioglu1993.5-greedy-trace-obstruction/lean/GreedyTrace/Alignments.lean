module

public import GreedyTrace.Continuation

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma image_indices (n : ℕ) :
    (univ : Finset (Fin n)).image Fin.val = Ico 0 n := by
  ext i
  simp only [mem_image, mem_univ, true_and, mem_Ico]
  exact ⟨by rintro ⟨j,rfl⟩; exact ⟨Nat.zero_le _,j.isLt⟩,
    fun h => ⟨⟨i,h.2⟩,rfl⟩⟩

lemma image_total {n : ℕ} (S : Finset (Fin n)) (right : Bool) :
    sideTotal n right (S.image Fin.val) =
      ∑ i ∈ S, if i.val % 2 = right.toNat then matchWeight n i.val else 0 := by
  rw [total_filter, sum_image Fin.val_injective.injOn]

def inFirst {n : ℕ} (a : Alignment n) : Finset (Fin n) :=
  univ.filter (fun i => a.singletonColumn i = a.yColumn 0)

def pairScore {n : ℕ} (a : Alignment n) : ℤ :=
  ∑ P ∈ (univ : Finset (Fin n)).powersetCard 2,
    if ∀ i ∈ P, ∀ j ∈ P, a.singletonColumn i = a.singletonColumn j
    then (n : ℤ) else 0

def bonus {n : ℕ} (a : Alignment n) (i : Fin n) : ℤ :=
  if a.singletonColumn i = a.yColumn ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  then matchWeight n i.val else 0

lemma score_split {n : ℕ} (a : Alignment n) :
    alignmentScore a = pairScore a + ∑ i, bonus a i := rfl

lemma pair_bound {n : ℕ} (a : Alignment n) :
    pairScore a ≤ pairValue n ((inFirst a).image Fin.val) +
      pairValue n ((univ \ inFirst a).image Fin.val) := by
  let P := (univ : Finset (Fin n)).powersetCard 2
  let f := fun S : Finset (Fin n) => ∀ i ∈ S, ∀ j ∈ S, a.singletonColumn i = a.singletonColumn j
  have hsub : P.filter f ⊆ (inFirst a).powersetCard 2 ∪
      (univ \ inFirst a).powersetCard 2 := by
    intro S hS
    obtain ⟨hp,hf⟩ := mem_filter.mp hS
    obtain ⟨hu,hsize⟩ := mem_powersetCard.mp hp
    by_cases h : ∃ i ∈ S, i ∈ inFirst a
    · obtain ⟨i,hi,he⟩ := h
      apply mem_union.mpr
      left
      refine mem_powersetCard.mpr ⟨?_,hsize⟩
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(hf j hj i hi).trans (mem_filter.mp he).2⟩
    · exact mem_union.mpr (.inr (mem_powersetCard.mpr ⟨fun i hi =>
        mem_sdiff.mpr ⟨hu hi, fun t => h ⟨i,hi,t⟩⟩,hsize⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_powersetCard, card_powersetCard] at hc
  have heq : pairScore a = ∑ _X ∈ P.filter f, (n : ℤ) := by
    rw [sum_filter]
    rfl
  rw [heq]
  unfold pairValue
  rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ Fin.val_injective]
  have hl := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hc) (show 0 ≤ (n : ℤ) by positivity)
  rw [Nat.cast_add] at hl
  simp only [sum_const, nsmul_eq_mul]
  linarith

lemma bonus_bound {n : ℕ} (a : Alignment n) :
    ∑ i, bonus a i ≤ sideTotal n false ((inFirst a).image Fin.val) +
      sideTotal n true ((univ \ inFirst a).image Fin.val) := by
  have hp (i : Fin n) : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rw [← sum_sdiff (subset_univ (inFirst a)), add_comm, image_total, image_total]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have he := (mem_filter.mp hi).2
    rcases hp i with h|h
    · simp [bonus, h, he]
    · simp [bonus, h, he, a.yOrder.ne]
  · apply sum_le_sum
    intro i hi
    have he : a.singletonColumn i ≠ a.yColumn 0 :=
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases hp i with h|h
    · simp [bonus, h, he]
    · simp only [bonus, h, Bool.toNat_true, ↓reduceIte]
      split
      · exact le_rfl
      · exact (weight_pos _ _).le

theorem alignment_bound {n : ℕ} (hn : 7 ≤ n) (a : Alignment n) :
    alignmentScore a ≤ bestValue n n := by
  have hpair := pair_bound a
  have hbonus := bonus_bound a
  have hc : (inFirst a).image Fin.val ⊆ Ico 0 n := by
    rw [← image_indices]
    exact image_mono Fin.val (subset_univ _)
  have hu := partition_bound hc (n := n) (fun i hi => (mem_Ico.mp hi).2)
    (by simp [hn])
  rw [best_suffix (Nat.zero_le n), Nat.sub_zero] at hu
  rw [image_sdiff _ _ Fin.val_injective, image_indices] at hpair hbonus
  unfold jointValue at hu
  unfold sideTotal at hbonus
  rw [score_split]
  linarith

lemma joint_early (n : ℕ) :
    alignmentScore (cliqueAlignment n) = jointValue n false (Ico 0 n) := by
  have h := image_total (n := n) univ false
  rw [image_indices] at h
  unfold sideTotal at h
  unfold jointValue pairValue
  rw [h]
  simp [alignmentScore, cliqueAlignment, card_powersetCard, eq_comm, mul_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 = i.val % 2 <;> simp [h]

lemma joint_late (n : ℕ) :
    alignmentScore (oppositeAlignment n) = jointValue n true (Ico 0 n) := by
  have h := image_total (n := n) univ true
  rw [image_indices] at h
  unfold sideTotal at h
  unfold jointValue pairValue
  rw [h]
  simp [alignmentScore, oppositeAlignment, card_powersetCard, eq_comm, mul_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : 1 = i.val % 2 <;> simp [h]

theorem alignment_optimum {n : ℕ} (hn : 7 ≤ n) :
    max (alignmentScore (cliqueAlignment n)) (alignmentScore (oppositeAlignment n)) =
      bestValue n n ∧
    ∀ a : Alignment n, alignmentScore a ≤ bestValue n n := by
  refine ⟨?_,alignment_bound hn⟩
  rw [joint_early, joint_late]
  simpa only [Nat.sub_zero, bestJoint] using best_suffix (Nat.zero_le n)

end

end GreedyTrace
