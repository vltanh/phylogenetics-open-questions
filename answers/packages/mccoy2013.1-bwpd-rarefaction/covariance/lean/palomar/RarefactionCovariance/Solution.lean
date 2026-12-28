import RarefactionCovariance.Moments

namespace RarefactionCovarianceChallenge
open Finset Rarefaction RarefactionCovariance

theorem sum_split_fiber {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) (F : Finset α → ℝ) :
    (∑ S ∈ (U.powersetCard m).filter (fun S => (S ∩ A).card = k), F S) =
      ∑ a ∈ A.powersetCard k, ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  exact RarefactionCovariance.sum_split_fiber U A hAU m k hk F

theorem sum_split_samples {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard m, F S) =
      ∑ k ∈ range (m+1), ∑ a ∈ A.powersetCard k,
        ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  exact RarefactionCovariance.sum_split_samples U A hAU m F

theorem sampleMean_pair_disjoint {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      disjointMoment U.card A.card B.card m f g := by
  exact RarefactionCovariance.sampleMean_pair_disjoint U A B hA hB hAB m f g

theorem sampleMean_pair_nested {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hBA : B ⊆ A)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      nestedMoment U.card A.card B.card m f g := by
  exact RarefactionCovariance.sampleMean_pair_nested U A B hA hBA m f g

theorem sampleMean_pair {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hAB : CompatibleCuts A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      pairMoment U A B m f g := by
  exact RarefactionCovariance.sampleMean_pair U A B hA hB hAB m f g

theorem expected_product {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleMean U m (fun S => diversity edges A length f S * diversity edges A length g S) =
      ∑ e ∈ edges, ∑ d ∈ edges,
        length e * length d * pairMoment U (A e) (A d) m (f e) (g d) := by
  exact RarefactionCovariance.expected_product U m edges A hA hL length f g

theorem exact_covariance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleCov U m (diversity edges A length f) (diversity edges A length g) =
      covarianceFormula U m edges A length f g := by
  exact RarefactionCovariance.exact_covariance U m edges A hA hL length f g

theorem exact_bwpd_variance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (θ : ℝ) :
    sampleVar U m (bwpd edges A length θ m) =
      covarianceFormula U m edges A length
        (fun _ => balanceWeight θ m) (fun _ => balanceWeight θ m) := by
  exact RarefactionCovariance.exact_bwpd_variance U m edges A hA hL length θ

theorem sampleVar_centered {α : Type*} (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (F : Finset α → ℝ) :
    sampleVar U m F = sampleMean U m (fun S => (F S - sampleMean U m F)^2) := by
  exact RarefactionCovariance.sampleVar_centered U m hm F

theorem rarefaction_chebyshev {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : m ≤ U.card) (F : Finset α → ℝ)
    (t : ℝ) (ht : 0 < t) :
    (((U.powersetCard m).filter
        (fun S => t ≤ |F S - sampleMean U m F|)).card : ℝ) /
        (U.card.choose m : ℝ) ≤ sampleVar U m F / t^2 := by
  exact RarefactionCovariance.rarefaction_chebyshev U m hm F t ht

end RarefactionCovarianceChallenge
