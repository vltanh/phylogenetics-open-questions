module

public import CorrelatedToB.SampleDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

def Excess (p : QuartetTree X → ℝ) (s : QuartetTree X) (g : ℝ) : Prop :=
  (∀ t ∈ s.alternatives, g ≤ p s - p t ∧ p s - p t ≤ 1) ∧
    ∀ t ∈ s.alternatives, ∀ u ∈ s.alternatives, p t = p u

def OrderedGap (p : QuartetTree X → ℝ) (s t u : QuartetTree X) (d : ℝ) : Prop :=
  d ≤ p s - p u ∧ d ≤ p t - p s

def balance (g : ℝ) : ℝ := g / (1 + 2 * g)

def margin (g : ℝ) : ℝ := g ^ 2 / (1 + 2 * g)

end CorrelatedToB
