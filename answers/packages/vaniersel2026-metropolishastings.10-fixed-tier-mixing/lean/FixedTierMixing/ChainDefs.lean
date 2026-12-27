module

public import FixedTierMixing.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

abbrev Kernel (V : Type*) := V → V → ℝ

variable {V : Type*} [Fintype V]

structure Markov (P : Kernel V) : Prop where
  pos : ∀ x y, 0 ≤ P x y
  rows : ∀ x, ∑ y, P x y = 1

structure Reversible (P : Kernel V) (μ : V → ℝ) : Prop extends Markov P where
  full : ∀ x, 0 < μ x
  balance : ∀ x y, μ x * P x y = μ y * P y x

noncomputable def act (P : Kernel V) (f : V → ℝ) (x : V) := ∑ y, P x y * f y

noncomputable def second (μ f : V → ℝ) : ℝ := ∑ x, μ x * (f x) ^ 2

noncomputable def localEnergy (P : Kernel V) (μ f : V → ℝ) (x : V) : ℝ :=
  ∑ y, μ x * P x y * (f y - f x) ^ 2

/-- The full ordered sum, twice the conventional Dirichlet form. -/
noncomputable def energy (P : Kernel V) (μ f : V → ℝ) : ℝ :=
  ∑ x, localEnergy P μ f x

def Comparison (P : Kernel V) (μ : V → ℝ) (A : ℝ) : Prop :=
  ∀ f : V → ℝ, ∃ c : ℝ, second μ (fun x => f x - c) ≤ A * energy P μ f

noncomputable def distribution [DecidableEq V] (P : Kernel V) : ℕ → V → V → ℝ
  | 0, x, y => if y = x then 1 else 0
  | t+1, x, y => ∑ z, distribution P t x z * P z y

noncomputable def tv [DecidableEq V] (P : Kernel V) (μ : V → ℝ) (t : ℕ) (x : V) : ℝ :=
  (∑ y, |distribution P t x y - μ y|) / 2

noncomputable def flow (Q : Kernel V) (μ : V → ℝ) (x y : V) :=
  min (μ x * Q x y) (μ y * Q y x)

/-- Metropolis acceptance on topology proposal masses. -/
noncomputable def metropolis [DecidableEq V] (Q : Kernel V) (μ : V → ℝ) : Kernel V :=
  fun x y => if x = y then
    1 - ∑ z ∈ univ.erase x, flow Q μ x z / μ x
  else flow Q μ x y / μ x

/-- Counting measure on the state space, without normalization. -/
noncomputable def unitMass (V : Type*) : V → ℝ := fun _ => 1

end FixedTierMixing
