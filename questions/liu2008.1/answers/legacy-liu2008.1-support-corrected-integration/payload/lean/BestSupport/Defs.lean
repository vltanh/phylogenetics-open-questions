import Mathlib

noncomputable section

open MeasureTheory Finset
open scoped BigOperators Interval

namespace BestSupport

noncomputable def evidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := ∫ s, L s ∂μ

noncomputable def supportMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, if L s = 0 then (0 : ℝ) else 1 ∂μ

noncomputable def reciprocalMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, (L s / evidence μ L) / L s ∂μ

noncomputable def harmonicTarget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := (reciprocalMoment μ L)⁻¹

noncomputable def harmonicMean (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ range N, (values i)⁻¹) / (N : ℝ))⁻¹

noncomputable def unnormalizedReciprocalSum (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, (values i)⁻¹)⁻¹

noncomputable def pairDensity (r age t : ℝ) : ℝ :=
  if age ≤ t then r * Real.exp (-r * (t - age)) else 0

noncomputable def coalescentDensity {n : ℕ} (r age : ℝ)
    (times : Fin n → ℝ) : ℝ := ∏ i, pairDensity r age (times i)

noncomputable def twoAtomEvidence {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) : ℝ :=
  p * coalescentDensity r a times + (1 - p) * coalescentDensity r b times

noncomputable def twoAtomPosterior {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) (older : Bool) : ℝ :=
  if older then
    (1 - p) * coalescentDensity r b times / twoAtomEvidence p r a b times
  else p * coalescentDensity r a times / twoAtomEvidence p r a b times

noncomputable def powerKernel (K : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  K * x ^ (-(n : ℤ))

noncomputable def cutEvidence (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, powerKernel K n x

noncomputable def cutReciprocalMoment (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, (powerKernel K n x / cutEvidence a K n) / powerKernel K n x

noncomputable def harmonicMass (m : ℕ) : ℝ :=
  ∑ k ∈ range m, 1 / ((k : ℝ) + 1)

noncomputable def geometricDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range m, z ^ k

noncomputable def polynomialMass (m : ℕ) (b : ℝ) : ℝ :=
  ∫ z in 0..b, geometricDensity m z

noncomputable def minimumCDF (m : ℕ) (b : ℝ) : ℝ :=
  polynomialMass m b / harmonicMass m

/-- Integrating out the transformed divergence x from the uncorrected joint density.
Here m + 1 is the number of loci and z is the exponential of minus their minimum age. -/
noncomputable def distortedMinimumDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in z..1,
    (((m : ℝ) + 1) * z ^ m / (1 - z)) * x ^ (-(m : ℤ) - 1)

end BestSupport
