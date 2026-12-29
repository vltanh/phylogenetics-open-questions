module

public import Phylogenetics.MSC.History
public import Phylogenetics.Hierarchy.Counts
public import Allman2011.Nonbinary.Triples
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public noncomputable section

namespace CladeLengths

open Phylogenetics Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Run the distinguished population for time t and all others to absorption. -/
def axisKernel (e : Finset X) (t : ℝ) (A : Finset X) :
    Matrix (Finset (Finset X)) (Finset (Finset X)) ℝ :=
  if A = e then kingmanTransition t else kingmanAbsorption

/-- The same forest recursion as `Phylogenetics.forestDist`. -/
def axisForestDist (H : Finset (Finset X)) (e : Finset X) (t : ℝ)
    (A : Finset X) (G : Finset (Finset X)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset X),
    (∏ B : childClusters H A, axisForestDist H e t B (f B)) *
      axisKernel e t A (univ.sup f ∪ sampledForest id A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

/-- Concrete edge lengths approaching the one-edge boundary. -/
def axisLength (e : Finset X) (t u : ℝ) (A : Finset X) : ℝ :=
  if A = e then t else u

/-- Probability of the clade C in the full rooted gene tree. -/
def cladeMass (H : Finset (Finset X)) (len : Finset X → ℝ) (C : Finset X) : ℝ :=
  ∑ G, if C ∈ G then forestDist H len id univ G else 0

def boundaryMass (H : Finset (Finset X)) (e : Finset X) (t : ℝ) (C : Finset X) : ℝ :=
  ∑ G, if C ∈ G then axisForestDist H e t univ G else 0

abbrev Edge (H : Finset (Finset X)) := ↥(model_internal H univ)

def expo (H : Finset (Finset X)) (len : Finset X → ℝ) : Edge H → ℝ :=
  fun i => Real.exp (-len i.val)

def data (H : Finset (Finset X)) (len : Finset X → ℝ) : Edge H → ℝ :=
  fun i => cladeMass H len i.val

def fill (H : Finset (Finset X)) (x : Edge H → ℝ) (b : Finset X) : ℝ :=
  if h : b ∈ model_internal H univ then x ⟨b,h⟩ else Real.exp (-1)

def Extends (H : Finset (Finset X)) (F : (Edge H → ℝ) → Edge H → ℝ) : Prop :=
  ∀ len : Finset X → ℝ, (∀ B ∈ H, B ≠ univ → 0 < len B) →
    F (expo H len) = data H len

def compareData (H : Finset (Finset X)) (σ : SpeciesTree X) : Edge H → ℝ :=
  fun i => cladeMass σ.clusters σ.length i.val

end CladeLengths
