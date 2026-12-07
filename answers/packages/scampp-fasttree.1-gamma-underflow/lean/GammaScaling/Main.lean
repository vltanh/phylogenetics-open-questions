module

public import Mathlib

open scoped BigOperators

namespace GammaScaling

public noncomputable section

abbrev StateVector (a : ℕ) := Fin a → ℝ
abbrev Transition (a : ℕ) := Fin a → Fin a → ℝ

/-- The propositions encode the strict threshold tests for the two maximum rules. -/
@[expose] def stockPull {k : ℕ} (bexp : ℝ → ℤ) (m : Fin k → ℝ) (threshold : ℤ) : Prop :=
  ∀ r, bexp (m r) < threshold

@[expose] def survivingPull {k : ℕ} (bexp : ℝ → ℤ) (m : Fin k → ℝ) (threshold : ℤ) : Prop :=
  (∃ r, 0 < m r) ∧ ∀ r, 0 < m r → bexp (m r) < threshold

@[expose] def evolve {a : ℕ} (p : Transition a) (v : StateVector a) (x : Fin a) : ℝ :=
  ∑ y, p x y * v y

@[expose] def decode (value : ℝ) (exponent : ℤ) : ℝ := value * (2 : ℝ) ^ exponent

@[expose] def centeredMix {k : ℕ} (w ell : Fin k → ℝ) (live : Finset (Fin k)) (h : ℝ) : ℝ :=
  Real.log (∑ r ∈ live, w r * Real.exp (ell r - h)) + h

@[expose] def exactMix {k : ℕ} (w ell : Fin k → ℝ) (live : Finset (Fin k)) : ℝ :=
  Real.log (∑ r ∈ live, w r * Real.exp (ell r))

end

end GammaScaling
