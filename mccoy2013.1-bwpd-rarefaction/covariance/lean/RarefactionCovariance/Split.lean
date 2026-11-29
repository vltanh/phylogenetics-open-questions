import Rarefaction.Mean
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace RarefactionCovariance
open Finset Rarefaction

/-- Weighted form of the explicit splitting bijection proved in PR #7. -/
theorem sum_split_fiber {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) (F : Finset α → ℝ) :
    (∑ S ∈ (U.powersetCard m).filter (fun S => (S ∩ A).card = k), F S) =
      ∑ a ∈ A.powersetCard k, ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  let P := (A.powersetCard k) ×ˢ ((U \ A).powersetCard (m-k))
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2)
    (fun S _ => (S ∩ A, S \ A)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    rcases mem_powersetCard.mp hp1 with ⟨hp1, hc1⟩
    rcases mem_powersetCard.mp hp2 with ⟨hp2, hc2⟩
    have hd : Disjoint p.1 p.2 := by
      exact disjoint_of_subset_left hp1 (disjoint_of_subset_right hp2 disjoint_sdiff_self_right)
    have hi : (p.1 ∪ p.2) ∩ A = p.1 := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, ha⟩
        · exact h
        · exact False.elim ((mem_sdiff.mp (hp2 h)).2 ha)
      · intro h
        exact ⟨Or.inl h, hp1 h⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hp1.trans hAU) (hp2.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hd, hc1, hc2]
      omega
    · simpa [hi] using hc1
  · intro S hS
    rcases mem_filter.mp hS with ⟨hS, hcount⟩
    rcases mem_powersetCard.mp hS with ⟨hSU, hSm⟩
    simp only [P, mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hcount⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · have h := card_sdiff_add_card_inter S A
      omega
  · intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := (mem_powersetCard.mp hp1).1
    have h2 := (mem_powersetCard.mp hp2).1
    apply Prod.ext
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, ha⟩
        · exact hx
        · exact False.elim ((mem_sdiff.mp (h2 hx)).2 ha)
      · intro hx
        exact ⟨Or.inl hx, h1 hx⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hnot⟩
        · exact False.elim (hnot (h1 hx))
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, (mem_sdiff.mp (h2 hx)).2⟩
  · intro S hS
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      by_cases ha : x ∈ A
      · exact Or.inl ⟨hx, ha⟩
      · exact Or.inr ⟨hx, ha⟩

  · intro p hp
    rfl

/-- Decompose every actual sample by its intersection with a cut. -/
theorem sum_split_samples {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard m, F S) =
      ∑ k ∈ range (m+1), ∑ a ∈ A.powersetCard k,
        ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  have hmap : ∀ S ∈ U.powersetCard m, (S ∩ A).card ∈ range (m+1) := by
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    have hi := card_le_card (inter_subset_left : S ∩ A ⊆ S)
    simp only [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmap F]
  apply sum_congr rfl
  intro k hk
  exact sum_split_fiber U A hAU m k (by simpa only [mem_range, Nat.lt_succ_iff] using hk) F

/-- Unnormalised exact count transform; also valid for empty sample spaces. -/
theorem sum_count {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ U.powersetCard m, f (S ∩ A).card) =
      ∑ k ∈ range (m+1), ((A.card.choose k * (U.card-A.card).choose (m-k) : ℕ) : ℝ) * f k := by
  have hmap : ∀ S ∈ U.powersetCard m, (S ∩ A).card ∈ range (m+1) := by
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    have hi := card_le_card (inter_subset_left : S ∩ A ⊆ S)
    simp only [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to' hmap f]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  simp [split_fiber_card U A hAU m k hkm, nsmul_eq_mul]

end RarefactionCovariance
