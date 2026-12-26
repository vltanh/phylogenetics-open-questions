module

public import NetworkMoments.Histograms

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact raw multiset-RF mean on arbitrary finite taxa and arbitrary multiplicity functions. -/
theorem multiset_RF_mean (c d : Finset α → ℕ) :
    average (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      ((∑ A, c A : ℕ) : ℚ) + ((∑ A, d A : ℕ) : ℚ) -
        2 * firstMoment (featureFamily c) (featureFamily d) := by
  simp_rw [← distance_is_multiset_RF]
  simpa only [card_features] using mean_distance (featureFamily c) (featureFamily d)

/-- Exact raw multiset-RF variance. The parameter is the full permutation group. -/
theorem multiset_RF_variance (c d : Finset α → ℕ) :
    variance (fun e : Equiv.Perm α =>
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)|) =
      4 * (secondMoment (featureFamily c) (featureFamily d) -
        (firstMoment (featureFamily c) (featureFamily d))^2) := by
  simp_rw [← distance_is_multiset_RF]
  exact variance_distance (featureFamily c) (featureFamily d)

end
end NetworkMoments
