module

public import PartitionRates.Main

public section

open scoped BigOperators Classical
open PartitionRates

namespace PartitionRatesChallenge

noncomputable section

variable {Slot Pattern Parameter Outcome Mode : Type*}

theorem uniform_conditional [Fintype Slot] [Fintype Pattern]
    (p : Pattern → ℝ) (pool : Slot → Pattern) (hpos : 0 < likelihood p pool) :
    normalize (allocations pool) (likelihood p) = poolLaw pool := by
  exact PartitionRates.uniform_conditional p pool hpos

theorem uniform_predictive [Fintype Slot] [Fintype Pattern] [Fintype Parameter]
    (prior : Parameter → ℝ) (p : Parameter → Pattern → ℝ) (pool : Slot → Pattern)
    (hprior : ∀ θ, 0 ≤ prior θ) (hnorm : ∑ θ, prior θ = 1)
    (hpos : ∀ θ, 0 < prior θ → 0 < likelihood (p θ) pool) :
    normalize (allocations pool) (fun y => ∑ θ, prior θ * likelihood (p θ) y) =
      poolLaw pool := by
  exact PartitionRates.uniform_predictive prior p pool hprior hnorm hpos

theorem spectral_mismatch_increases [Fintype Mode] (weight decay : Mode → ℝ)
    (distance : ℝ) (hd : 0 < distance) (hw : ∀ i, 0 < weight i)
    (hdecay : ∀ i, 0 ≤ decay i) (hchange : ∃ i, 0 < decay i) :
    StrictMono (mismatch weight decay distance) := by
  exact PartitionRates.spectral_mismatch_increases weight decay distance hd hw hdecay hchange

theorem exact_level [Fintype Outcome] (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    expected law (reject law score α) = α := by
  exact PartitionRates.exact_level law score α hnonneg hnorm hα0 hα1

theorem conservative_level [Fintype Outcome] (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    expected law (fun y => if above law score (score y) + tied law score (score y) ≤ α
      then 1 else 0) ≤ α := by
  exact PartitionRates.conservative_level law score α hnonneg hnorm hα0 hα1

theorem locally_optimal [Fintype Outcome] (law score competitor : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcomp : ∀ y, 0 ≤ competitor y ∧ competitor y ≤ 1)
    (hsize : expected law competitor = α) :
    let centered := fun y => score y - expected law score
    expected law (fun y => competitor y * centered y) ≤
      expected law (fun y => reject law score α y * centered y) := by
  exact PartitionRates.locally_optimal law score competitor α hnonneg hnorm hα0 hα1 hcomp hsize

theorem finite_prior_log_derivative [Fintype Slot] [Fintype Pattern] [Fintype Parameter]
    (prior : Parameter → ℝ) (p : Parameter → ℝ → Pattern → ℝ)
    (coefficient : Slot → ℝ) (pool sample : Slot → Pattern)
    (hprior : ∀ θ, 0 ≤ prior θ) (hnorm : ∑ θ, prior θ = 1)
    (hpos : ∀ θ x, 0 < p θ 0 x)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun z => p θ z x) 0)
    (hsample : sample ∈ allocations pool) :
    let score := directionalScore coefficient (posteriorScore prior p pool)
    HasDerivAt
      (fun h => Real.log (normalize (allocations pool)
        (alternativeWeight prior p coefficient h) sample))
      (score sample - expected (poolLaw pool) score) 0 := by
  exact PartitionRates.finite_prior_log_derivative prior p coefficient pool sample hprior hnorm hpos hdiff hsample

end

end PartitionRatesChallenge
