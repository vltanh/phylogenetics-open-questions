import Rarefaction.CovarianceDefs

namespace Rarefaction
open Finset
variable {α : Type*} [DecidableEq α]
variable {A B C a b c S : Finset α}

lemma parts_disjoint (hAB : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    Disjoint a b := by
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  exact Finset.disjoint_left.mp hAB (ha hxa) (hb hxb)

lemma left_part (hAB : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    (a ∪ b) ∩ A = a := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hA⟩
    · exact hx
    · exact False.elim (Finset.disjoint_left.mp hAB hA (hb hx))
  · intro hx
    exact ⟨Or.inl hx, ha hx⟩

lemma right_part (hAB : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    (a ∪ b) ∩ B = b := by
  simpa only [union_comm] using left_part hAB.symm hb ha

lemma union_parts (hS : S ⊆ A ∪ B) : (S ∩ A) ∪ (S ∩ B) = S := by
  ext x
  simp only [mem_union, mem_inter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases mem_union.mp (hS hx) with hA | hB
    · exact Or.inl ⟨hx, hA⟩
    · exact Or.inr ⟨hx, hB⟩

lemma three_disjoint (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (A ∪ B) C := by
  apply Finset.disjoint_left.mpr
  intro x hx hC
  rcases mem_union.mp hx with hA | hB
  · exact Finset.disjoint_left.mp hAC hA hC
  · exact Finset.disjoint_left.mp hBC hB hC

lemma three_parts (hS : S ⊆ (A ∪ B) ∪ C) :
    ((S ∩ A) ∪ (S ∩ B)) ∪ (S ∩ C) = S := by
  ext x
  simp only [mem_union, mem_inter]
  constructor
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases mem_union.mp (hS hx) with hAB | hC
    · rcases mem_union.mp hAB with hA | hB
      · exact Or.inl (Or.inl ⟨hx, hA⟩)
      · exact Or.inl (Or.inr ⟨hx, hB⟩)
    · exact Or.inr ⟨hx, hC⟩

lemma three_left (hAB : Disjoint A B) (hAC : Disjoint A C)
    (ha : a ⊆ A) (hb : b ⊆ B) (hc : c ⊆ C) :
    ((a ∪ b) ∪ c) ∩ A = a := by
  have hBC : Disjoint A (B ∪ C) := (three_disjoint hAB.symm hAC.symm).symm
  simpa only [union_assoc] using left_part hBC ha (union_subset_union hb hc)

lemma three_middle (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ha : a ⊆ A) (hb : b ⊆ B) (hc : c ⊆ C) :
    ((a ∪ b) ∪ c) ∩ B = b := by
  have hAC : Disjoint B (A ∪ C) := (three_disjoint hAB hBC.symm).symm
  have h := left_part hAC hb (union_subset_union ha hc)
  have heq : (b ∪ (a ∪ c)) = ((a ∪ b) ∪ c) := by
    ext x
    simp only [mem_union]
    tauto
  rwa [heq] at h

lemma three_right (hAC : Disjoint A C) (hBC : Disjoint B C)
    (ha : a ⊆ A) (hb : b ⊆ B) (hc : c ⊆ C) :
    ((a ∪ b) ∪ c) ∩ C = c :=
  right_part (three_disjoint hAC hBC) (union_subset_union ha hb) hc

/-- Multivariate hypergeometric numerator for three disjoint cells. -/
theorem three_fiber_card {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (m i j : ℕ) (hij : i + j ≤ m) :
    ((((A ∪ B) ∪ C).powersetCard m).filter
      fun S => (S ∩ A).card = i ∧ (S ∩ B).card = j).card =
        Nat.choose A.card i * Nat.choose B.card j * Nat.choose C.card (m - i - j) := by
  have hbij :
      ((A.powersetCard i) ×ˢ ((B.powersetCard j) ×ˢ
        (C.powersetCard (m - i - j)))).card =
      ((((A ∪ B) ∪ C).powersetCard m).filter
        fun S => (S ∩ A).card = i ∧ (S ∩ B).card = j).card := by
    apply Finset.card_bij (fun p _ => (p.1 ∪ p.2.1) ∪ p.2.2)
    · intro p hp
      rcases mem_product.mp hp with ⟨ha, hbc⟩
      rcases mem_product.mp hbc with ⟨hb, hc⟩
      rcases mem_powersetCard.mp ha with ⟨ha, hca⟩
      rcases mem_powersetCard.mp hb with ⟨hb, hcb⟩
      rcases mem_powersetCard.mp hc with ⟨hc, hcc⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset_union (union_subset_union ha hb) hc, ?_⟩, ?_, ?_⟩
      · rw [card_union_of_disjoint
          (parts_disjoint (three_disjoint hAC hBC) (union_subset_union ha hb) hc),
          card_union_of_disjoint (parts_disjoint hAB ha hb), hca, hcb, hcc]
        omega
      · rw [three_left hAB hAC ha hb hc, hca]
      · rw [three_middle hAB hBC ha hb hc, hcb]
    · intro p hp q hq heq
      rcases mem_product.mp hp with ⟨hpA, hpBC⟩
      rcases mem_product.mp hpBC with ⟨hpB, hpC⟩
      rcases mem_product.mp hq with ⟨hqA, hqBC⟩
      rcases mem_product.mp hqBC with ⟨hqB, hqC⟩
      have hpA' := (mem_powersetCard.mp hpA).1
      have hpB' := (mem_powersetCard.mp hpB).1
      have hpC' := (mem_powersetCard.mp hpC).1
      have hqA' := (mem_powersetCard.mp hqA).1
      have hqB' := (mem_powersetCard.mp hqB).1
      have hqC' := (mem_powersetCard.mp hqC).1
      apply Prod.ext
      · have h := congrArg (fun T : Finset α => T ∩ A) heq
        rwa [three_left hAB hAC hpA' hpB' hpC',
          three_left hAB hAC hqA' hqB' hqC'] at h
      · apply Prod.ext
        · have h := congrArg (fun T : Finset α => T ∩ B) heq
          rwa [three_middle hAB hBC hpA' hpB' hpC',
            three_middle hAB hBC hqA' hqB' hqC'] at h
        · have h := congrArg (fun T : Finset α => T ∩ C) heq
          rwa [three_right hAC hBC hpA' hpB' hpC',
            three_right hAC hBC hqA' hqB' hqC'] at h
    · intro T hT
      rcases mem_filter.mp hT with ⟨hT, hiT, hjT⟩
      rcases mem_powersetCard.mp hT with ⟨hT, hcT⟩
      have hc : (T ∩ A).card + (T ∩ B).card + (T ∩ C).card = m := by
        rw [← card_union_of_disjoint
          (parts_disjoint hAB inter_subset_right inter_subset_right),
          ← card_union_of_disjoint (parts_disjoint (three_disjoint hAC hBC)
            (union_subset_union inter_subset_right inter_subset_right) inter_subset_right),
          three_parts hT, hcT]
      refine ⟨(T ∩ A, T ∩ B, T ∩ C), mem_product.mpr ⟨?_, mem_product.mpr ⟨?_, ?_⟩⟩,
        three_parts hT⟩
      · exact mem_powersetCard.mpr ⟨inter_subset_right, hiT⟩
      · exact mem_powersetCard.mpr ⟨inter_subset_right, hjT⟩
      · refine mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩
        change (T ∩ C).card = m - i - j
        omega
  simpa only [card_product, card_powersetCard, mul_assoc] using hbij.symm

/-- Three cells suffice for joint moments of nested or disjoint rooted tree splits. -/
theorem sampleMean_three {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (h : ℕ → ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => h (S ∩ A).card (S ∩ B).card) =
      threeMean A.card B.card C.card m h := by
  have hmap : ∀ S ∈ ((A ∪ B) ∪ C).powersetCard m,
      ((S ∩ A).card, (S ∩ B).card) ∈ triangle m := by
    intro S hS
    have hcS := (mem_powersetCard.mp hS).2
    have hle : (S ∩ A).card + (S ∩ B).card ≤ m := by
      rw [← card_union_of_disjoint (parts_disjoint hAB inter_subset_right inter_subset_right)]
      rw [← hcS]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    simp only [triangle, mem_filter, mem_product, mem_range]
    omega
  have hsum :
      (∑ S ∈ ((A ∪ B) ∪ C).powersetCard m, h (S ∩ A).card (S ∩ B).card) =
      ∑ p ∈ triangle m,
        ((Nat.choose A.card p.1 * Nat.choose B.card p.2 *
          Nat.choose C.card (m - p.1 - p.2) : ℕ) : ℝ) * h p.1 p.2 := by
    calc
      _ = ∑ p ∈ triangle m,
          ∑ S ∈ ((A ∪ B) ∪ C).powersetCard m with
            ((S ∩ A).card, (S ∩ B).card) = p, h p.1 p.2 :=
        (Finset.sum_fiberwise_of_maps_to' hmap (fun p => h p.1 p.2)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1 + p.2 ≤ m := (mem_filter.mp hp).2
        have heq :
            (((A ∪ B) ∪ C).powersetCard m).filter
              (fun S => ((S ∩ A).card, (S ∩ B).card) = p) =
            (((A ∪ B) ∪ C).powersetCard m).filter
              (fun S => (S ∩ A).card = p.1 ∧ (S ∩ B).card = p.2) := by
          ext S
          simp only [mem_filter, Prod.ext_iff]
        rw [heq, Finset.sum_const, nsmul_eq_mul,
          three_fiber_card A B C hAB hAC hBC m p.1 p.2 hp']
  unfold sampleMean threeMean
  rw [hsum, card_union_of_disjoint (three_disjoint hAC hBC),
    card_union_of_disjoint hAB]

theorem triangle_card_le (m : ℕ) : (triangle m).card ≤ (m + 1) ^ 2 := by
  calc
    _ ≤ ((range (m + 1)) ×ˢ (range (m + 1))).card :=
      card_le_card (filter_subset _ _)
    _ = (m + 1) ^ 2 := by simp only [card_product, card_range, pow_two]

end Rarefaction
