module

public import CorrelatedToB.UrnDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical
open MeasureTheory

/-- Finite sums of products of an analytic function of parameters and a continuous function of the latent draw. -/
inductive Expansion {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace K] :
    (W → K → ℝ) → Prop
  | simple {a : W → ℝ} {b : K → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ) (hb : Continuous b) :
      Expansion (fun x t => a x * b t)
  | add {f g : W → K → ℝ} (hf : Expansion f) (hg : Expansion g) :
      Expansion (fun x t => f x t + g x t)

variable {V E X K : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  [MeasurableSpace K]

def mixedDist (N : RootedNetwork V E X) (ν : Measure K) (r : K → V → ℝ)
    (θ : MetricData E) (G : Finset (Finset X)) : ℝ :=
  ∫ k, localDist N θ (r k) G ∂ν

def mixedCF (N : RootedNetwork V E X) (ν : Measure K) (r : K → V → ℝ) : CF E X :=
  fun θ => displayCF (mixedDist N ν r θ) unroot

end CorrelatedToB
