import RarefactionCovariance.Defs
import RarefactionCovariance.Split
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace RarefactionCovariance
open Finset Rarefaction

private theorem union_inter_main {α : Type*} [DecidableEq α]
    {U A a b : Finset α} (ha : a ⊆ A) (hb : b ⊆ U \ A) :
    (a ∪ b) ∩ A = a := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hA⟩
    · exact hx
    · exact False.elim ((mem_sdiff.mp (hb hx)).2 hA)
  · intro hx
    exact ⟨Or.inl hx, ha hx⟩

/-- The exact mixed moment for disjoint cuts, from actual uniform subsets. -/
theorem sampleMean_pair_disjoint {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      disjointMoment U.card A.card B.card m f g := by
  have hBUA : B ⊆ U \ A := by
    intro x hx
    refine mem_sdiff.mpr ⟨hB hx, ?_⟩
    intro hxA
    exact (disjoint_left.mp hAB) hxA hx
  unfold sampleMean disjointMoment
  congr 1
  rw [sum_split_samples U A hA]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ a ∈ A.powersetCard k, ∑ b ∈ (U \ A).powersetCard (m-k),
        f k * g (b ∩ B).card := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have haA := (mem_powersetCard.mp ha).1
      have hbUA := (mem_powersetCard.mp hb).1
      have hiA := union_inter_main haA hbUA
      have hiB : (a ∪ b) ∩ B = b ∩ B := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact False.elim ((disjoint_left.mp hAB) (haA hx) hxB)
          · exact ⟨hx, hxB⟩
        · rintro ⟨hx, hxB⟩
          exact ⟨Or.inr hx, hxB⟩
      rw [hiA, hiB, (mem_powersetCard.mp ha).2]
    _ = (A.card.choose k : ℝ) *
        (∑ b ∈ (U \ A).powersetCard (m-k), f k * g (b ∩ B).card) := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ = (A.card.choose k : ℝ) *
        (∑ j ∈ range (m-k+1),
          ((B.card.choose j * ((U \ A).card-B.card).choose (m-k-j) : ℕ) : ℝ) *
            (f k * g j)) := by
      rw [sum_count (U \ A) B hBUA (m-k) (fun j => f k * g j)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [card_sdiff_of_subset hA]
      ring

/-- The exact mixed moment when the second cut lies in the first. -/
theorem sampleMean_pair_nested {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hBA : B ⊆ A)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      nestedMoment U.card A.card B.card m f g := by
  unfold sampleMean nestedMoment
  congr 1
  rw [sum_split_samples U A hA]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ a ∈ A.powersetCard k, ∑ b ∈ (U \ A).powersetCard (m-k),
        f k * g (a ∩ B).card := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have haA := (mem_powersetCard.mp ha).1
      have hbUA := (mem_powersetCard.mp hb).1
      have hiA := union_inter_main haA hbUA
      have hiB : (a ∪ b) ∩ B = a ∩ B := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact ⟨hx, hxB⟩
          · exact False.elim ((mem_sdiff.mp (hbUA hx)).2 (hBA hxB))
        · rintro ⟨hx, hxB⟩
          exact ⟨Or.inl hx, hxB⟩
      rw [hiA, hiB, (mem_powersetCard.mp ha).2]
    _ = ∑ a ∈ A.powersetCard k,
        (((U \ A).card).choose (m-k) : ℝ) * (f k * g (a ∩ B).card) := by
      apply sum_congr rfl
      intro a ha
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ = ∑ j ∈ range (k+1),
        ((B.card.choose j * (A.card-B.card).choose (k-j) : ℕ) : ℝ) *
          ((((U \ A).card).choose (m-k) : ℝ) * (f k * g j)) := by
      exact sum_count A B hBA k
        (fun j => ((((U \ A).card).choose (m-k) : ℝ) * (f k * g j)))
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [card_sdiff_of_subset hA]
      ring

/-- A single algorithm covers every pair in a laminar cut family. -/
theorem sampleMean_pair {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hAB : CompatibleCuts A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      pairMoment U A B m f g := by
  unfold pairMoment
  split_ifs with hd hn
  · exact sampleMean_pair_disjoint U A B hA hB hd m f g
  · exact sampleMean_pair_nested U A B hA hn m f g
  · have hAB' : A ⊆ B := by
      rcases hAB with h | h | h
      · exact False.elim (hd h)
      · exact False.elim (hn h)
      · exact h
    simpa only [mul_comm] using sampleMean_pair_nested U B A hB hAB' m g f

end RarefactionCovariance
