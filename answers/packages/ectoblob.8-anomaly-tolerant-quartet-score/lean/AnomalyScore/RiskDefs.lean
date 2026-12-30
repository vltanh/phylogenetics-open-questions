module

public import AnomalyScore.StartDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section
open scoped Classical

/-- Topologies displayed by the target tree on quartets containing the chosen root. -/
def required (r : X) (T : Finset (Finset X)) :=
  univ.filter (fun s : QuartetTree X => r ∈ s.taxa ∧ Displays T s)

/-- A deviation toward the uniform value, including equality. -/
def crossed (q x : ℝ) : Prop :=
  if q < 1 / 3 then 1 / 3 ≤ x else x ≤ 1 / 3

/-- Separation is needed only on the displayed quartets used for the starting tree. -/
def Gap (r : X) (T : Finset (Finset X)) (p : QuartetTree X → ℝ) (γ : ℝ) : Prop :=
  ∀ s ∈ required r T, ∀ t ∈ s.alternatives, γ ≤ |p s - p t|

def SideError (r : X) (T : Finset (Finset X)) (p x : QuartetTree X → ℝ) : Prop :=
  ∃ s ∈ required r T, ∃ t ∈ s.alternatives, crossed (p t) (x t)

def risk (r : X) (T : Finset (Finset X)) (p : QuartetTree X → ℝ) (m : ℕ) :=
  ∑ s ∈ required r T, ∑ t ∈ s.alternatives, Real.exp (-2 * (m : ℝ) * (1/3 - p t)^2)

end
end AnomalyScore
