import Rarefaction.CovarianceCounting
import Rarefaction.Mean

namespace Rarefaction
open Finset
variable {α ι : Type*} [DecidableEq α]

lemma sampleMean_congr (U : Finset α) (m : ℕ) {F G : Finset α → ℝ}
    (h : ∀ S ∈ U.powersetCard m, F S = G S) : sampleMean U m F = sampleMean U m G := by
  unfold sampleMean
  congr 1
  exact Finset.sum_congr rfl h

lemma sampleMean_sum (U : Finset α) (m : ℕ) (E : Finset ι)
    (F : ι → Finset α → ℝ) :
    sampleMean U m (fun S => ∑ e ∈ E, F e S) = ∑ e ∈ E, sampleMean U m (F e) := by
  unfold sampleMean
  rw [Finset.sum_comm, Finset.sum_div]

lemma sampleMean_const_mul (U : Finset α) (m : ℕ) (c : ℝ) (F : Finset α → ℝ) :
    sampleMean U m (fun S => c * F S) = c * sampleMean U m F := by
  unfold sampleMean
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Joint product moment for two disjoint sides of a tree. -/
theorem joint_disjoint {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g j) := by
  exact sampleMean_three A B C hAB hAC hBC m (fun i j => f i * g j)

/-- Joint product moment for nested sides A and A union B. -/
theorem joint_nested {α : Type*} [DecidableEq α] (A B C : Finset α) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean ((A ∪ B) ∪ C) m
      (fun S => f (S ∩ A).card * g (S ∩ (A ∪ B)).card) =
      threeMean A.card B.card C.card m (fun i j => f i * g (i + j)) := by
  have heq (S : Finset α) : (S ∩ (A ∪ B)).card = (S ∩ A).card + (S ∩ B).card := by
    have hsets : S ∩ (A ∪ B) = (S ∩ A) ∪ (S ∩ B) := by
      ext x
      simp only [mem_inter, mem_union]
      tauto
    rw [hsets, card_union_of_disjoint
      (parts_disjoint hAB inter_subset_right inter_subset_right)]
  calc
    _ = sampleMean ((A ∪ B) ∪ C) m
      (fun S => f (S ∩ A).card * g ((S ∩ A).card + (S ∩ B).card)) := by
      apply sampleMean_congr
      intro S _
      rw [heq]
    _ = _ := sampleMean_three A B C hAB hAC hBC m (fun i j => f i * g (i + j))

lemma disjoint_with_sdiff {U A B : Finset α} (hAB : A ⊆ B) : Disjoint A (U \ B) := by
  apply Finset.disjoint_left.mpr
  intro x hxA hxUB
  exact (mem_sdiff.mp hxUB).2 (hAB hxA)

/-- Every compatible pair is reduced to an explicitly chosen three-cell table. -/
theorem sampleMean_joint_laminar {α : Type*} [DecidableEq α] (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) = jointTable U m A B f g := by
  unfold jointTable
  split_ifs with hAB hBA
  · have h := joint_nested A (B \ A) (U \ B) Finset.disjoint_sdiff
      (disjoint_with_sdiff hAB) (disjoint_with_sdiff sdiff_subset) m f g
    simpa only [union_sdiff_of_subset hAB, union_sdiff_of_subset hB] using h
  · have h := joint_nested B (A \ B) (U \ A) Finset.disjoint_sdiff
      (disjoint_with_sdiff hBA) (disjoint_with_sdiff sdiff_subset) m g f
    rw [union_sdiff_of_subset hBA, union_sdiff_of_subset hA] at h
    calc
      _ = sampleMean U m (fun S => g (S ∩ B).card * f (S ∩ A).card) := by
        apply sampleMean_congr
        intro S _
        exact mul_comm _ _
      _ = _ := h
  · have hd : Disjoint A B := by
      rcases hcomp with h | h | h
      · exact False.elim (hAB h)
      · exact False.elim (hBA h)
      · exact h
    have h := joint_disjoint A B (U \ (A ∪ B)) hd
      (disjoint_with_sdiff subset_union_left) (disjoint_with_sdiff subset_union_right) m f g
    simpa only [union_sdiff_of_subset (union_subset hA hB)] using h

/-- Covariance expansion; combine with the three-cell formulas for tree edges. -/
theorem variance_sum {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι)
    (length : ι → ℝ) (F : ι → Finset α → ℝ) :
    variance U m (fun S => ∑ e ∈ E, length e * F e S) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f * covariance U m (F e) (F f) := by
  have hs : sampleMean U m (fun S => ∑ e ∈ E, length e * F e S) =
      ∑ e ∈ E, length e * sampleMean U m (F e) := by
    rw [sampleMean_sum]
    simp_rw [sampleMean_const_mul]
  have hp : sampleMean U m (fun S =>
        (∑ e ∈ E, length e * F e S) * (∑ f ∈ E, length f * F f S)) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f *
        sampleMean U m (fun S => F e S * F f S) := by
    calc
      _ = sampleMean U m (fun S => ∑ e ∈ E, ∑ f ∈ E,
          (length e * length f) * (F e S * F f S)) := by
        apply sampleMean_congr
        intro S _
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro f _
        ring
      _ = _ := by simp_rw [sampleMean_sum, sampleMean_const_mul]
  unfold variance covariance
  rw [hp, hs, Finset.sum_mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Complete deterministic variance formula for a laminar split family. -/
theorem variance_diversity {α ι : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) (E : Finset ι) (length : ι → ℝ)
    (side : ι → Finset α) (score : ι → ℕ → ℝ)
    (hside : ∀ e ∈ E, side e ⊆ U) (hlam : Laminar E side) :
    variance U m (diversity E side length score) =
      ∑ e ∈ E, ∑ f ∈ E, length e * length f *
        (jointTable U m (side e) (side f) (score e) (score f) -
          hypergeomMean U.card (side e).card m (score e) *
            hypergeomMean U.card (side f).card m (score f)) := by
  unfold diversity
  rw [variance_sum]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  unfold covariance
  rw [sampleMean_joint_laminar U (side e) (side f) (hside e he) (hside f hf) (hlam e he f hf),
    sampleMean_count U (side e) (hside e he), sampleMean_count U (side f) (hside f hf)]

end Rarefaction
