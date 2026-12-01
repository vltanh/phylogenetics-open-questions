import IndependentSwitching.Defs

/-! Canonical definitions for recovery of switching coordinates from an
unlabelled transition matrix. No project theorems are imported here. -/

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v

def bitTransition (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

def cubeTransition {I : Type u} [Fintype I] (p : I → ℝ)
    (x y : I → Bool) : ℝ := ∏ i, bitTransition (p i) (x i) (y i)

def matrixSquare {S : Type u} [Fintype S] (K : S → S → ℝ) (x y : S) : ℝ :=
  ∑ z, K x z * K z y

def squaredRate (p : ℝ) : ℝ := 2 * p * (1 - p)

def cubeBetween {I : Type u} (x y z : I → Bool) : Prop :=
  ∀ i, x i = y i → z i = x i

def cubeFlip {I : Type u} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !(x j) else x j

def matrixEdge {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  x ≠ y ∧ ∀ z, K x z * K z y = K x x * K x y → z = x ∨ z = y

def edgeRate {S : Type u} (K : S → S → ℝ) (x y : S) : ℝ :=
  K x y / (K x x + K x y)

def boundaryFrozenRates : Bool → ℝ := fun b => if b then 0 else 1
def boundaryFlippingRates : Bool → ℝ := fun _ => 1

def shearBits (x : Bool → Bool) : Bool → Bool :=
  fun b => if b then Bool.xor (x false) (x true) else x false

end IndependentSwitching
