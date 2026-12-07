module

public import IntervalMoments.Moments

public section

open scoped BigOperators
open IntervalMoments

namespace IntervalMomentsChallenge

theorem separator_degree (runs : List Run) : (separator runs).natDegree ≤ 2 * runs.length := by
  sorry

theorem separator_sign (runs : List Run) (ordered : Ordered runs) (x : ℤ) :
    (Covered runs x → (separator runs).eval x < 0) ∧
      (¬ Covered runs x → 0 < (separator runs).eval x) := by
  sorry

theorem signature_separates (runs : List Run) (ordered : Ordered runs)
    (A B : Finset ℤ) (represents : ∀ x, x ∈ A ↔ Covered runs x)
    (d : ℕ) (degree : 2 * runs.length ≤ d) :
    signature d A = signature d B ↔ A = B := by
  sorry

theorem reference_bucket_exact (runs : List Run) (ordered : Ordered runs)
    (A : Finset ℤ) (represents : ∀ x, x ∈ A ↔ Covered runs x)
    (d : ℕ) (degree : 2 * runs.length ≤ d) (rows : List (Finset ℤ)) :
    rows.filter (fun B => decide (signature d A = signature d B)) =
      rows.filter (fun B => decide (A = B)) := by
  sorry

theorem prefix_interval (nativeRank : ℕ → ℤ) (j a b : ℕ) (ordered : a ≤ b) :
    prefixSum nativeRank j b - prefixSum nativeRank j a =
      ∑ i ∈ Finset.Ico a b, nativeRank i ^ j := by
  sorry

theorem signature_intersection (A B : List (Finset ℤ)) (d : ℕ)
    (bounded : ∀ a ∈ A, ∃ runs : List Run, Ordered runs ∧ 2 * runs.length ≤ d ∧
      ∀ x, x ∈ a ↔ Covered runs x) :
    (∑ key ∈ A.toFinset.image (signature d), min (countKey d key A) (countKey d key B)) =
      ∑ a ∈ A.toFinset, min (countCluster a A) (countCluster a B) := by
  sorry

end IntervalMomentsChallenge
