import Mathlib

/-! Finite experiments. All densities are relative to the actual mixture under the prior.
Zero-mass observations may be assigned the all-one density. No common-support assumption
is imposed on the conditional laws. -/

noncomputable section
open scoped BigOperators

namespace ErasureBasin

variable {I : Type*} [Fintype I]

def avg {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ := ∑ x, w x * f x

def inner (π u v : I → ℝ) : ℝ := ∑ i, π i * u i * v i

def energy (π u : I → ℝ) : ℝ := avg π (fun i => (u i) ^ 2)

structure Prior (I : Type*) [Fintype I] where
  weight : I → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

def IsDensity (π f : I → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ avg π f = 1

structure Experiment (π : Prior I) (X : Type*) [Fintype X] where
  mass : X → ℝ
  mass_nonneg : ∀ x, 0 ≤ mass x
  mass_total : ∑ x, mass x = 1
  density : X → I → ℝ
  density_valid : ∀ x, IsDensity π.weight (density x)
  density_mean : ∀ i, avg mass (fun x => density x i) = 1

def deviation {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) (x : X) (i : I) : ℝ := E.density x i - 1

def information {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) : ℝ :=
  avg E.mass (fun x => energy π.weight (deviation E x))

def jointPoint (π f g : I → ℝ) : ℝ :=
  let z := inner π f g
  energy π (fun i => f i * g i - z) / z

def crossAvg {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (h : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * h x y

def jointInformation {π : Prior I} {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Experiment π X) (F : Experiment π Y) : ℝ :=
  crossAvg E.mass F.mass (fun x y => jointPoint π.weight (E.density x) (F.density y))

def pairTV {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) (i j : I) : ℝ :=
  avg E.mass (fun x => |E.density x i-E.density x j|) / 2

def tensorConstant (L : ℝ) : ℝ := 7 * L ^ 2

/-! A one-edge contraction certificate is a concrete quadratic inequality for the transition
matrix, not a hypothesis about an unknown nonlinear tree recursion. -/

def act (M : I → I → ℝ) (u : I → ℝ) (i : I) : ℝ :=
  ∑ j, M i j * u j

def EnergyContraction (π : Prior I) (M : I → I → ℝ) (r : ℝ) : Prop :=
  ∀ u : I → ℝ, avg π.weight u = 0 →
    energy π.weight (act M u) ≤ r * energy π.weight u

end ErasureBasin
