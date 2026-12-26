module
public import VariableCovarion.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public noncomputable section

open Finset Matrix VariableCovarion
open scoped BigOperators

namespace VariableCovarionChallenge

variable {H A : Type} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]

theorem hidden_generator_projection (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) :
    jointGenerator s d r * forgetSymbol = (forgetSymbol : Matrix (H × A) H ℝ) * s := by
  exact VariableCovarion.hidden_generator_projection s d r hr

theorem hidden_power_projection (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) (n : ℕ) :
    jointGenerator s d r ^ n * forgetSymbol =
      (forgetSymbol : Matrix (H × A) H ℝ) * s ^ n := by
  exact VariableCovarion.hidden_power_projection s d r hr n

theorem membership_change (active : Finset H) (inactive : H) (renewal h : H → ℝ)
    (f g : ℝ) (hinactive : inactive ∉ active) (hrenew : probabilityRow renewal)
    (hsupported : ∀ i, i ∉ active → renewal i = 0) (hh : probabilityRow h) :
    eligibility active (vecMul h (membershipPulse active inactive renewal f g)) =
      (1-g) * eligibility active h + f * (1-eligibility active h) := by
  exact VariableCovarion.membership_change active inactive renewal h f g hinactive hrenew hsupported hh

theorem redraw_generator (speed : ℝ) (rho : H → ℝ) (hs : 0 ≤ speed)
    (hrho : probabilityRow rho) : generator (redraw speed rho) := by
  exact VariableCovarion.redraw_generator speed rho hs hrho

omit [DecidableEq H] in
theorem arrival_calibration (u : ℝ) (h₀ h₁ : H → ℝ)
    (hu : u < 1) (h₀row : probabilityRow h₀) (h₁row : probabilityRow h₁)
    (reach : ∀ i, u * h₀ i ≤ h₁ i) :
    let target := fun i => (h₁ i - u * h₀ i) / (1 - u)
    probabilityRow target ∧ (∀ i, u * h₀ i + (1 - u) * target i = h₁ i) := by
  exact VariableCovarion.arrival_calibration u h₀ h₁ hu h₀row h₁row reach

theorem hidden_exponential_projection (tau : ℝ) (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) :
    NormedSpace.exp (tau • jointGenerator s d r) * forgetSymbol =
      (forgetSymbol : Matrix (H × A) H ℝ) * NormedSpace.exp (tau • s) := by
  exact VariableCovarion.hidden_exponential_projection tau s d r hr

end VariableCovarionChallenge
