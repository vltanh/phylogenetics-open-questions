module

public import CalibratedDates.Core

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

def likelihood (ρ : ℝ) (a : I → ℕ → ℝ) : ℝ := ∏ i, tilted ρ (a i)

def restricted (ρ : ℝ) (a : I → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ i, partialSum ρ (a i) m

def joint (π ρ : C → ℝ) (a : C → I → ℕ → ℝ) (x : C) := π x * likelihood (ρ x) (a x)

def finiteJoint (π ρ : C → ℝ) (a : C → I → ℕ → ℝ) (m : ℕ) (x : C) :=
  π x * restricted (ρ x) (a x) m

def remainder (I : Type*) [Fintype I] (π ρ : C → ℝ) (m : ℕ) : ℝ :=
  ∑ x, π x * (Fintype.card I * ρ x ^ m)

def posterior (u F : C → ℝ) : ℝ := (∑ x, u x * F x) / ∑ x, u x

def Proposal (q : C → C → ℝ) : Prop := (∀ x y, 0 ≤ q x y) ∧ ∀ x, ∑ y, q x y = 1

def accepted (u : C → ℝ) (q : C → C → ℝ) (x y : C) : ℝ :=
  min (u x*q x y) (u y*q y x) / u x

def move (u : C → ℝ) (q : C → C → ℝ) (x y : C) : ℝ :=
  accepted u q x y + if y = x then 1 - ∑ z, accepted u q x z else 0

end CalibratedDates
