module

public import InheritanceMoments.LawDefs
public import InheritanceMoments.SiteDefs
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

/-- One conditional expectation for a designated hybrid and donor pair at each site.
The entries of x are the ancestral bases at their respective pair ancestors. -/
def pairContrast {k : ℕ} (c : DNA) (s : ℝ) (t : Fin k → ℝ) (x : Fin k → DNA) : ℝ :=
  ∑ y : Fin k → DNA × DNA, ∏ i,
    (substitution (s/2*t i) (x i) (y i).1 * character c (y i).1) *
    (substitution (s/2*t i) (x i) (y i).2 * character c (y i).2)

/-- Coupled samples of the conditional continuations given each full routing.
The waiting times are those of the uninterrupted all-left coalescent.
The lag is the time from the pulse to the pair ancestor. -/
structure Arms (Ω : Type*) [MeasurableSpace Ω] (k : ℕ) where
  law : ProbabilityMeasure Ω
  lag : Flags k → Ω → Fin k → ℝ
  base : Flags k → Ω → Fin k → DNA
  wait : Ω → Fin k → ℝ
  rate : Fin k → ℝ

structure Separated {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (D : Arms Ω k) (s T : ℝ) : Prop where
  measurable : ∀ σ i, Measurable (fun ω => D.lag σ ω i)
  nonneg : ∀ σ ω i, 0 ≤ D.lag σ ω i
  off : ∀ σ, σ ≠ allLeft k → ∀ ω, ∃ i, 3*k*T ≤ D.lag σ ω i
  early : ∀ ω, (∑ i, D.wait ω i) ≤ T → ∀ i, D.lag (allLeft k) ω i ≤ T
  fast : ∀ i, k*s ≤ D.rate i
  independent : MeasurePreserving D.wait (D.law : Measure Ω)
    (Measure.pi (fun i => expMeasure (D.rate i)))

def lagTransform {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (D : Arms Ω k) (s : ℝ) (σ : Flags k) : ℝ :=
  ∫ ω, Real.exp (-s * ∑ i, D.lag σ ω i) ∂(D.law : Measure Ω)

def response {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (D : Arms Ω k) (c : DNA) (s τ : ℝ) (σ : Flags k) : ℝ :=
  ∫ ω, pairContrast c s (fun i => τ + D.lag σ ω i) (D.base σ ω) ∂(D.law : Measure Ω)

def contrast {k : ℕ} (K : Flags k → ℝ) : ℝ :=
  ∑ σ, K σ * (-1 : ℝ) ^ rightFlags σ

def score (μ : Law) (k : ℕ) (C : ∀ j, Flags j → ℝ) (w : ℝ) (K : Flags k → ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, routingAverage μ leftFlags rightFlags (C j)) +
    w * routingAverage μ leftFlags rightFlags K

end

end InheritanceMoments
