module

public import SequenceQuartets.SignalDefs
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

/-- Squared weights determine the concentration exponent. -/
def scale (w : I → ℝ) : ℝ := ∑ i, (w i)^2

def estimate (w : I → ℝ) (Y : I → Ω → X → X → J → ℝ) (z : Ω) (a b : X) (j : J) : ℝ :=
  ∑ i, w i * Y i z a b j

/-- Only the observations of a given coordinate have to be independent across units. -/
structure Sampling (P : Measure Ω) (w : I → ℝ) (Y : I → Ω → X → X → J → ℝ)
    (F : X → X → J → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  measured : ∀ i a b j, Measurable (fun z => Y i z a b j)
  independent : ∀ a b j, iIndepFun (fun i z => Y i z a b j) P
  range : ∀ i a b j, ∀ᵐ z ∂P, Y i z a b j ∈ Set.Icc 0 1
  mean : ∀ a b j, ∑ i, w i * (∫ z, Y i z a b j ∂P) = F a b j

def risk (X J : Type*) [Fintype X] [Fintype J] (w : I → ℝ) (r : ℝ) : ℝ :=
  2 * (Fintype.card X : ℝ)^2 * Fintype.card J * Real.exp (-2*r^2 / scale w)

def cutoff (X J : Type*) [Fintype X] [Fintype J] (w : I → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (scale w / 2 * Real.log (2 * (Fintype.card X : ℝ)^2 * Fintype.card J / α))

def shrinking (w : I → ℝ) : ℝ := Real.sqrt (Real.sqrt (scale w))

end SequenceQuartets
