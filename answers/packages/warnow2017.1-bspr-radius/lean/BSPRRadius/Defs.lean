module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BSPRRadius

noncomputable section

/-- Increasing mass for the sibling pair and, separately, for the outside pairs. -/
def primaryMass (k : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) / 2

/-- Additional increasing mass for pairs involving the moved subtree. -/
def secondaryMass (k : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (k / 2)) * (1 - (1 / 2 : ℝ) ^ ((k + 1) / 2)) / 2

def radius (k : ℕ) : ℝ :=
  primaryMass k / (2 * primaryMass k + secondaryMass k)

/-- Increase for the outside pair formed by ports zero and `j`. -/
def outsideIncrease (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- Extra increase for moved-port pairs, expressed as a finite geometric sum. -/
def movedIncrease (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k,
    if k + 1 < 2 * i then
      (1 / 2 : ℝ) ^ (k - i + 2) - (1 / 2 : ℝ) ^ (i + 1)
    else 0

/-- Coordinates are unordered leaf pairs. Each signed mass is the old Pauplin
coefficient minus the new one. Any finite complete pair index can be used. -/
def scoreGain {Pair : Type*} [Fintype Pair] (δ distance : Pair → ℝ) : ℝ :=
  ∑ xy, δ xy * distance xy

def lOne {Pair : Type*} [Fintype Pair] (δ : Pair → ℝ) : ℝ :=
  ∑ xy, |δ xy|

/-- A locally optimal topology admits no strictly improving SPR neighbor. -/
def LocallyOptimal {Tree : Type*} (spr : Tree → Tree → Prop)
    (score : Tree → ℝ) (t : Tree) : Prop :=
  ∀ u, spr t u → score t ≤ score u

/-- Guaranteed cancellation from an interior port in the two opposite moves. -/
def cancellation (k : ℕ) : ℝ := (1/2 : ℝ)^((k+1)/2+3)

/-- Error threshold using both directions of the sibling join, for k ≥ 4. -/
def jointRadius (k : ℕ) : ℝ :=
  primaryMass k / (2 * primaryMass k + secondaryMass k - cancellation k)

/-- Uniform threshold for paths of length at most K, for K ≥ 4. -/
def finiteRadius (K : ℕ) : ℝ := min (radius 3) (jointRadius K)

end
end BSPRRadius
