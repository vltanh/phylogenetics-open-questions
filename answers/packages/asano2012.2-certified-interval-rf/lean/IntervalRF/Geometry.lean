module

public import IntervalRF.Defs

@[expose] public section

namespace IntervalRF

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rectangle sum counts the intersection exactly, including differently ordered leaves. -/
theorem overlap_eq_inter_card (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    overlap p q A B = ((cluster p A) ∩ (cluster q B)).card := by
  unfold overlap rectangleCount cluster
  rw [Finset.biUnion_inter]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.inter_biUnion]
    symm
    apply Finset.card_biUnion
    intro J hJ K hK hJK
    exact (hB hJ hK hJK).mono inf_le_right inf_le_right
  · intro I hI J hJ hIJ
    exact (hA hI hJ hIJ).mono inf_le_left inf_le_left

/-- Equality is decided by two cardinality checks against the exact rectangle sum. -/
theorem equality_certificate_iff (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    EqualityCertificate p q A B ↔ cluster p A = cluster q B := by
  rw [EqualityCertificate, overlap_eq_inter_card p q A B hA hB]
  constructor
  · intro h
    have h₁ : cluster p A ∩ cluster q B = cluster p A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (Nat.le_of_eq h.1.symm)
    have h₂ : cluster p A ∩ cluster q B = cluster q B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (Nat.le_of_eq h.2.symm)
    exact h₁.symm.trans h₂
  · intro h
    simp [h]

/-- The certificate makes exactly one query per pair of intervals. -/
theorem rectangle_query_count (A B : Finset Interval) :
    (A ×ˢ B).card = A.card * B.card := Finset.card_product A B

/-- A uniform bound on the interval counts gives a uniform certificate-query bound. -/
theorem rectangle_query_bound (A B : Finset Interval) (s t : ℕ)
    (hA : A.card ≤ s) (hB : B.card ≤ t) :
    (A ×ˢ B).card ≤ s * t := by
  rw [rectangle_query_count]
  exact Nat.mul_le_mul hA hB

end IntervalRF
