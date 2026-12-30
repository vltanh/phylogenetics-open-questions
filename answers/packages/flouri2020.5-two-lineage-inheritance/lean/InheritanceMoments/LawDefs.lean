module

public import InheritanceMoments.ExtendedDefs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

/-- Projection is the identity throughout the support of the beta density. -/
def clampP : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

def betaLaw (α β : ℝ) (ha : 0 < α) (hb : 0 < β) : Law :=
  ProbabilityMeasure.map (⟨betaMeasure α β, isProbabilityMeasureBeta ha hb⟩ : ProbabilityMeasure ℝ)
    clampP

def betaRatio (α β : ℝ) (a b : ℕ) : ℝ := beta (α+a) (β+b) / beta α β

abbrev JointLaw (I : Type*) := ProbabilityMeasure (I → unitInterval)

def independentLaw {I : Type*} [Fintype I] (μ : I → Law) : JointLaw I :=
  ⟨Measure.pi (fun i => (μ i : Measure unitInterval)), inferInstance⟩

def monomial {I : Type*} [Fintype I] (a b : I → ℕ) (p : I → unitInterval) : ℝ :=
  ∏ i, (p i : ℝ) ^ a i * (1 - (p i : ℝ)) ^ b i

def jointMoment {I : Type*} [Fintype I] (μ : JointLaw I) (a b : I → ℕ) : ℝ :=
  ∫ p, monomial a b p ∂(μ : Measure (I → unitInterval))

/-- A sum over complete integrated routes. The coefficient may have either sign. -/
def expansion {I S : Type*} [Fintype I] [Fintype S] (a b : S → I → ℕ)
    (c u : S → ℝ) (p : I → unitInterval) : ℝ :=
  ∑ s, c s * Real.exp (-u s) * monomial (a s) (b s) p

def averaged {I S : Type*} [Fintype I] [Fintype S] (μ : JointLaw I)
    (a b : S → I → ℕ) (c u : S → ℝ) (j : I → ℕ) : ℝ :=
  ∫ p, expansion a b c u p * monomial j 0 p ∂(μ : Measure (I → unitInterval))

abbrev Flags (k : ℕ) := Fin k → Bool

def leftFlags {k : ℕ} (σ : Flags k) := (Finset.univ.filter fun i => σ i = true).card
def rightFlags {k : ℕ} (σ : Flags k) := (Finset.univ.filter fun i => ¬ σ i = true).card
def allLeft (k : ℕ) : Flags k := fun _ => true

def evidence {M L : Type*} [Fintype M] [Fintype L]
    (prior : M → ℝ) (lik : M → L → ℝ) : ℝ :=
  ∑ m, prior m * ∏ i, lik m i

def outside {M L : Type*} [Fintype L] [DecidableEq L]
    (prior : M → ℝ) (lik : M → L → ℝ) (m : M) (i : L) : ℝ :=
  prior m * ∏ l ∈ Finset.univ.erase i, lik m l

end

end InheritanceMoments
