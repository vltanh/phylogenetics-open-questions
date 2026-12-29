module

public import CorrelatedToB.NetworkDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

/-- The moment of degree k is the chance of routing k lineages to the distinguished parent. -/
def urnMoment {P : Type*} [Fintype P] [DecidableEq P] (ρ : ℝ) (γ : P → ℝ) (e : P) :
    Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun k => LinearMap.mul ℝ ℝ (allocationWeight ρ γ (fun _ : Fin k => e))

/-- A one-coordinate substitution, evaluated on polynomials. -/
def Transform (L : Polynomial ℝ →ₗ[ℝ] ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∃ p : Polynomial ℝ, (∀ t : ℝ, p.eval t = f t) ∧ L p = y

/-- Parent probabilities on the binary simplex. -/
def binaryBase {P : Type*} [DecidableEq P] (e : P) (x : ℝ) (u : P) :=
  if u = e then x else 1 - x

def localHistory {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    (N : RootedNetwork V E X) (θ : MetricData E) (ρ : V → ℝ)
    (bot top : E → Finset (Finset X)) : ℝ :=
  (∏ v ∈ univ.erase N.root, allocationFactor N θ (ρ v) (arrivingForest N top v) v bot) *
    ∏ e, kingmanTransition (θ.length e) (bot e) (top e)

def localDist {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    (N : RootedNetwork V E X) (θ : MetricData E) (ρ : V → ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ bot, ∑ top, localHistory N θ ρ bot top * kingmanAbsorption (arrivingForest N top N.root) G

def localCF {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    (N : RootedNetwork V E X) (ρ : V → ℝ) : CF E X :=
  fun θ => displayCF (localDist N θ ρ) unroot

def inRange {V : Type*} (ρ : V → ℝ) :=
  ∀ v, 0 ≤ ρ v ∧ ρ v ≤ 1

def vary {V E X : Type*} (N : RootedNetwork V E X) (θ : MetricData E)
    (v : V) (e : E) (x : ℝ) : MetricData E :=
  ⟨θ.length,fun u => if N.graph.target u = v then binaryBase e x u else θ.inheritance u⟩

end CorrelatedToB
