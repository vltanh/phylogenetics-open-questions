module

public import Tinnik.Consistency.MissingTaxa
public import Allman2023.Networks.InPassing
public import Allman2023.LargeNetworks.Reduction
public import Allman2023.FourTaxa.GenericCF
public import Phylogenetics.NMSC.DisplayedTreeModel

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}

abbrev CF (E X : Type*) [DecidableEq X] := MetricData E → QuartetTree X → ℝ

def displaysCF (N : RootedNetwork V E X) : CF E X :=
  fun θ => displayCF (N.choiceWeight θ) N.displayedSides

/-- Sufficient model properties stated on the original network parameters. -/
structure Family (N : RootedNetwork V E X) (p : CF E X) : Prop where
  analytic : ∀ d : V → E, ∀ s, AnalyticOnNhd ℝ
    (fun x : (E → ℝ) × (E → ℝ) => p (coordMetric N d x.1 x.2) s) Set.univ
  symmetry : ∀ θ, N.IsMetric θ → ∀ s, InducedCutSplit N s →
    ∀ r ∈ s.alternatives, ∀ t ∈ s.alternatives, p θ r = p θ t
  corner : ∀ θ : MetricData E, (∀ e, 0 < θ.length e) → ∀ c s, Displays (N.displayedSides c) s →
    ∀ r ∈ s.alternatives, p (N.choiceMetric θ c) r < p (N.choiceMetric θ c) s

def Slice (N : RootedNetwork V E X) (p : CF E X) (ℓ : E → ℝ) (d : V → E) :=
  {g : E → ℝ | N.IsMetric (coordMetric N d ℓ g) ∧
    ¬ CFDetectable N (p (coordMetric N d ℓ g))}

def blend {I : Type*} [Fintype I] (w : I → ℝ) (p : I → CF E X) : CF E X :=
  fun θ r => ∑ i, w i * p i θ r

/-- Recoverable comparisons on a single quartet. -/
def Tested (N : RootedNetwork V E X) (s r : QuartetTree X) : Prop :=
  r ∈ s.alternatives ∧ (InducedCutSplit N s ∨ ¬IsTreelike N s.taxa)

def reconstruct (p : QuartetTree X → ℝ) (δ : ℝ) (M : TreeBuilder X) :=
  Tinnik.tinnikOf {q | q.card = 4 ∧ Allman2023.IsNonCut p q}
    {s | Allman2023.IsStrictlyCutAt p s} δ M

end CorrelatedToB
