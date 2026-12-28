module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace PosteriorOptimality

open scoped BigOperators

/-- A nonnegative symmetric bilinear energy, including reversible Dirichlet forms. -/
structure Energy (V : Type*) [AddCommGroup V] [Module ℝ V] where
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ u v, form u v = form v u
  nonneg : ∀ u, 0 ≤ form u u

def score {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V) : ℝ :=
  2 * f u - E.form u u

/-- A weak Poisson equation. This is a linear equation, not a variance assertion. -/
def Poisson {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V) : Prop :=
  ∀ v, E.form u v = f v

def varianceValue {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (u : V) (stationaryVariance : ℝ) : ℝ :=
  2 * f u - stationaryVariance

noncomputable def flowEnergy {I : Type*} [Fintype I]
    (c : I → I → ℝ) (u : I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, c i j * (u i - u j) ^ 2

def capacity {I : Type*} (p : I → ℝ) (q : I → I → ℝ) (i j : I) : ℝ :=
  min (p i * q i j) (p j * q j i)

def acceptedFlow {X : Type*} (a : X → X → ℝ) (x y : X) : ℝ :=
  min (a x y) (a y x)

def blockFlux {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (i j : I) : ℝ :=
  ∑ x, ∑ y, if model x = i ∧ model y = j then a x y else 0

end PosteriorOptimality
-- END SHARED DEFINITIONS
