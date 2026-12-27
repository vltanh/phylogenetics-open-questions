module

public import Mathlib

@[expose] public noncomputable section
namespace TypeFourteen

abbrev Inheritance := Fin 3 → ℝ
abbrev Switch := Fin 3 → Bool

def positive (p : Inheritance) : Prop := ∀ i, 0 < p i ∧ p i < 1

def complement (p : Inheritance) : Inheritance := fun i => 1 - p i

def leftMass (p : Inheritance) : ℝ := ∏ i, p i

def rightMass (p : Inheritance) : ℝ := ∏ i, (1 - p i)

def switchMass (p : Inheritance) (s : Switch) : ℝ :=
  ∏ i, if s i then p i else 1 - p i

def mixed (s : Switch) : Prop :=
  (∃ i, s i = true) ∧ ∃ j, s j = false

def quintetAgreesAcrossReversal (p q : Inheritance) : Prop :=
  (∀ s, mixed s → switchMass p s = switchMass (complement q) s) ∧
  leftMass p = leftMass q ∧ rightMass p = rightMass q

def quartetMixedAgrees (p z : Inheritance) : Prop :=
  ∀ i j : Fin 3, i ≠ j → p i * (1 - p j) = z i * (1 - z j)

end TypeFourteen
