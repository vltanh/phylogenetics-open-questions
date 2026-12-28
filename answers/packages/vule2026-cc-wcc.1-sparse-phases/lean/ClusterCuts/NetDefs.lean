module

public import ClusterCuts.Defs

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter
open scoped Classical

def graphMass {E : Type} [DecidableEq E] (U : Finset E) (p : E → ℝ) (G : Finset E) : ℝ :=
  (∏ e ∈ G, p e) * (∏ e ∈ U \ G, (1 - p e))

def chance {E : Type} [DecidableEq E] (U : Finset E) (p : E → ℝ) (ev : Finset E → Prop) : ℝ :=
  ∑ G ∈ U.powerset.filter ev, graphMass U p G

def binMass (n : ℕ) (p : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * p^i * (1-p)^(n-i)

def binTail (n : ℕ) (p t : ℝ) : ℝ :=
  ∑ i ∈ (range (n+1)).filter (fun (i : ℕ) => (i : ℝ) ≤ t), binMass n p i

end ClusterCuts
