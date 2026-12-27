module

public import TerminalGapTilt.Core

@[expose] public section

open scoped BigOperators

namespace TerminalGapTilt

private theorem deriv_term (a : ℝ) (k p : ℕ) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => a * Real.exp r ^ k * (k : ℝ) ^ p)
      (a * Real.exp τ ^ k * (k : ℝ) ^ (p + 1)) τ := by
  have hlin := (hasDerivAt_id τ).const_mul (k : ℝ)
  have hexp := (Real.hasDerivAt_exp ((k : ℝ) * τ)).comp τ hlin
  have h := (hexp.const_mul a).mul_const ((k : ℝ) ^ p)
  convert h using 1
  · funext r
    simp [Real.exp_natCast_mul]
  · rw [Real.exp_natCast_mul, pow_succ]
    ring

private theorem moment_zero {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (n m : ℕ) :
    endpointWeightedMoment H eta n m 0 = endpointMass H eta n m := by
  simp [endpointWeightedMoment, endpointMass]

private theorem deriv_weighted_moment {S : Type} [Fintype S] (H : HMM S) (τ : ℝ)
    (n m power : ℕ) :
    HasDerivAt (fun r => endpointWeightedMoment H (Real.exp r) n m power)
      (endpointWeightedMoment H (Real.exp τ) n m (power + 1)) τ := by
  unfold endpointWeightedMoment
  apply HasDerivAt.fun_sum
  intro l _
  apply HasDerivAt.fun_sum
  intro f _
  split
  · exact deriv_term (wordWeight H (List.ofFn f)) (terminalRuns (List.ofFn f)) power τ
  · exact hasDerivAt_const τ 0

/-- The derivative of the fixed-length tilted mean with respect to log tilt is its variance. -/
theorem terminal_expectation_derivative {S : Type} [Fintype S] (H : HMM S)
    (tau : ℝ) (n m : Nat) (positive : 0 < endpointMass H (Real.exp tau) n m) :
    HasDerivAt (fun r => endpointMoment H (Real.exp r) n m 1)
      (endpointMoment H (Real.exp tau) n m 2 - (endpointMoment H (Real.exp tau) n m 1) ^ 2) tau := by
  have hd := deriv_weighted_moment H tau n m 0
  simp only [moment_zero, zero_add] at hd
  have h := (deriv_weighted_moment H tau n m 1).div hd positive.ne'
  convert h using 1
  · rfl
  · simp only [endpointMoment]
    field_simp [positive.ne']

end TerminalGapTilt
