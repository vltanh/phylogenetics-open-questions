module

public import MixedTopology.Defs

@[expose] public noncomputable section

namespace MixedTopology
open Finset

variable {I J : Type*} [Fintype I]

def evidence (w : I → ℝ) (p : I → J → ℝ) (j : J) := pass w p j

def posterior (w : I → ℝ) (p : I → J → ℝ) (j : J) (i : I) :=
  w i * p i j / evidence w p j

def iid (f : I → ℝ) {s : ℕ} (x : Fin s → I) := ∏ i, f (x i)

/-- Inputs are the nonnegative square roots of the probabilities. -/
def affinity (a b : I → ℝ) := ∑ i, a i * b i

def competitor (a b : I → ℝ) (u v : ℝ) (s : ℕ) :=
  ∑ x : Fin s → I, if u * iid a x ≤ v * iid b x then (iid a x)^2 else 0

end MixedTopology
