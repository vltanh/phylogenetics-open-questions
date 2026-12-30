module

public import BlobQueries.InferenceDefs
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

open MeasureTheory ProbabilityTheory

/-- Indicator frequencies are a special case. The probability model only
requires independent loci for each coordinate on the reference trace. -/
structure Observations {Ω : Type} [MeasurableSpace Ω]
    {M : ℕ} (μ : Measure Ω) (p : QuartetRequest α → ConcordanceFactors)
    (qs : List (QuartetRequest α)) (X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ) :
    Prop where
  indep : ∀ q ∈ qs, ∀ j, iIndepFun (X q j) μ
  meas : ∀ q ∈ qs, ∀ j i, AEMeasurable (X q j i) μ
  bounded : ∀ q ∈ qs, ∀ j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1
  mean : ∀ q ∈ qs, ∀ j i, (∫ ω, X q j i ω ∂μ) = p q j

def risk [Policy α] {Ω : Type} [MeasurableSpace Ω] {M : ℕ} (μ : Measure Ω)
    (F : H → Tree α) (r s : α) (xs : List α)
    (X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ) (τ : ℝ) :=
  μ.real {ω | (evalOracle (fun q => thresholdCF τ (empiricalCF X ω q))
    (estimate r s xs)).value ≠ some (consensus F (r :: s :: xs).toFinset)}

def threshold (M : ℕ) : ℝ := (Real.sqrt (Real.sqrt (M : ℝ)))⁻¹

end BlobQueries.Consensus
