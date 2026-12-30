import UnconditionalPD.Defs

/-! The generic subset splitting bijection is adapted, with open scoped Classical

namespace change,
from PR #62, Rarefaction/Main.lean, ultimately PR #7. See UPSTREAM.md. -/
namespace UnconditionalPD
open Finset

/-- Counting derives the hypergeometric law from uniform subsets. -/
theorem split_fiber_card {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) :
    ((U.powersetCard m).filter (fun S => (S ∩ A).card = k)).card =
      A.card.choose k * (U.card - A.card).choose (m-k) := by
  let P := (A.powersetCard k) ×ˢ ((U \ A).powersetCard (m-k))
  have hcard : P.card = A.card.choose k * (U.card - A.card).choose (m-k) := by
    simp [P, card_sdiff_of_subset hAU]
  rw [← hcard]
  symm
  refine card_bij' (fun p _ => p.1 ∪ p.2)
    (fun S _ => (S ∩ A, S \ A)) ?_ ?_ ?_ ?_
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

end UnconditionalPD
