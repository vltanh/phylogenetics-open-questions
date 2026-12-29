import Mathlib

set_option autoImplicit false

namespace GapCalibration

open scoped BigOperators

noncomputable def increment {E : Type*} (p d : E → ℝ) (γ : ℝ) (e : E) : ℝ :=
  2 * p e - γ * d e

noncomputable def score {E : Type*} (p d : E → ℝ) (γ : ℝ) (A : Finset E) : ℝ :=
  A.sum (increment p d γ)

def InBox (n m : ℕ) (C : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ C, p.1 < n ∧ p.2 < m

def Increasing (C : List (ℕ × ℕ)) : Prop :=
  C.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2

def IsSparseBest {E : Type*} (valid : Finset E → Prop) (gain : Finset E → ℝ)
    (chosen : Finset E) : Prop :=
  valid chosen ∧
  ∀ A, valid A → (gain A ≤ gain chosen) ∧ (gain A = gain chosen → chosen.card ≤ A.card)

noncomputable def numberStrictlyLower {X : Type*} [Fintype X]
    (value : X → ℝ) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => value j < value x).card

noncomputable def correlatedEmission (a b : Bool) : ℝ :=
  if a = b then 9 / 20 else 1 / 20

noncomputable def splitEmission (a b : Bool) : ℝ :=
  (1 / 2) * (if a = b then 9 / 10 else 1 / 10)

end GapCalibration
