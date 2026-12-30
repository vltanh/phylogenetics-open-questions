module

public import RateMoment.TripodDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory

def admissible (d : ℕ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧
  ∀ k ≤ d, Integrable (fun x : ℝ => x^k) μ

def lawTripod (μ : Measure ℝ) (u : ℝ) : Bool → Bool → Bool → ℝ :=
  fun x y z => ∫ a, pattern u a x y z ∂μ

def lawLaplace (μ : Measure ℝ) (u : ℝ) : ℝ := ∫ x, Real.exp (-u*x) ∂μ

def lawMoment (μ : Measure ℝ) (k : ℕ) : ℝ := ∫ x, x^k ∂μ

def identifiedLaws (d : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ (μ ν : Measure ℝ) (u t : ℝ), admissible d μ → admissible d ν →
    2 < u → 2 < t → (∀ k ≤ d, lawMoment μ k = lawMoment ν k) →
    lawTripod μ u = lawTripod ν t → Integrable h μ → Integrable h ν →
      (∫ x, h x ∂μ) = ∫ x, h x ∂ν

end RateMoment
