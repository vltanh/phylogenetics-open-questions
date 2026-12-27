import Mathlib

open scoped Classical

noncomputable section

open scoped BigOperators Classical

namespace SameSite

def bernoulliMass (p : ℝ) (changed : Bool) : ℝ := if changed then p else 1 - p

abbrev Indicators (k : ℕ) (E : Type*) := Fin k × E → Bool

def mass {E : Type*} [Fintype E] {k : ℕ} (p : E → ℝ) (x : Indicators k E) : ℝ :=
  ∏ i : Fin k × E, bernoulliMass (p i.2) (x i)

def risk {E : Type*} [Fintype E] {k : ℕ} (p : E → ℝ) (a : Indicators k E → ℝ) : ℝ :=
  ∑ x : Indicators k E, mass p x * a x

def IsProbability {E : Type*} (p : E → ℝ) : Prop := ∀ e, 0 ≤ p e ∧ p e ≤ 1

def FullSupport {E : Type*} (q : E → ℝ) : Prop := ∀ e, 0 < q e ∧ q e < 1

def IsRisk {E : Type*} {k : ℕ} (a : Indicators k E → ℝ) : Prop := ∀ x, 0 ≤ a x ∧ a x ≤ 1

def factor (p q : ℝ) : ℝ := 1 + (p - q)^2 / (q * (1 - q))

def logMoment {E : Type*} [Fintype E] (p q : E → ℝ) : ℝ :=
  ∑ e : E, Real.log (factor (p e) (q e))

def changeRate (r : ℕ) (d : ℝ) : ℝ :=
  ((r : ℝ) - 1) / (r : ℝ) * (1 - Real.exp (-(r : ℝ) * d))

def rangeBound {E : Type*} (f g : ℝ) (d : E → ℝ) : Prop := ∀ e, f ≤ d e ∧ d e ≤ g

def radiusSq (r : ℕ) (C f g : ℝ) : ℝ :=
  changeRate r f * (1 - changeRate r g) /
    (2 * C * ((r : ℝ) - 1)^2 * Real.exp (-(2 * (r : ℝ) * f)))

def selectedPerfect {k m : ℕ} (x : Indicators k (Fin m)) : ℝ :=
  if ∃ c : Fin m, ∀ t : Fin k, x (t, c) = true then 1 else 0

end SameSite
