module

public import PairedMarkers.MarkerDefs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

variable {A : Type} [Fintype A]

def Subrate (Q : Matrix A A ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ (∀ x, ∑ y, Q x y ≤ 0)

def Subprob (P : Matrix A A ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y ≤ 1)

def poisson (t : ℝ) (k : ℕ) : ℝ := Real.exp (-t) * (t^k / (k.factorial : ℝ))

def stepMatrix [DecidableEq A] (Q : Matrix A A ℝ) (u : ℝ) : Matrix A A ℝ :=
  1 + u⁻¹ • Q

def processMatrix {S K : Type} [Fintype K] [DecidableEq K] (n : ℕ) (M : Model S K) :
    Matrix (Box K n) (Box K n) ℝ := fun x y => rateMatrix M x y

def propagator {S K : Type} [Fintype K] [DecidableEq K]
    (n : ℕ) (M : Model S K) (t : ℝ) : Matrix (Box K n) (Box K n) ℝ :=
  NormedSpace.exp (t • processMatrix n M)

end PairedMarkers
