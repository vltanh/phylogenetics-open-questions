import Mathlib

open scoped BigOperators

namespace PIPProfileGibbs

/-- Gamma density constant times the integrated power of the insertion rate,
including the Poisson width factorial. The column product is factored out. -/
noncomputable def factorialFactor (beta rate : ℝ) (r n : ℕ) : ℝ :=
  beta ^ (r + 1) * ((n + r).factorial : ℝ) /
    ((r.factorial : ℝ) * (n.factorial : ℝ) * rate ^ (n + r + 1))

/-- Normalizer of a finite fiber under a nonnegative stationary weight function. -/
noncomputable def fiberMass {State Fiber : Type*} [Fintype State] [DecidableEq Fiber]
    (block : State → Fiber) (weight : State → ℝ) (b : Fiber) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => block s = b), weight s

/-- Heat-bath transition between two states of a finite fixed conditional fiber. -/
noncomputable def heatBath {State Fiber : Type*} [Fintype State] [DecidableEq Fiber]
    (block : State → Fiber) (weight : State → ℝ) (s t : State) : ℝ :=
  if block s = block t then weight t / fiberMass block weight (block s) else 0

end PIPProfileGibbs
