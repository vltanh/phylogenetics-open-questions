import TerminalGapTilt.Core

open scoped BigOperators

namespace TerminalGapTilt

theorem terminal_transpose (w : Word) :
    terminalRuns (w.map Move.transpose) = terminalRuns w := by
  sorry

theorem geometric_normalizer {S : Type} [Fintype S] (H : HMM S) (eta C rho : ℝ)
    (base : proper H) (tail : geometricTail H C rho)
    (hC : 0 ≤ C) (hRho : 0 < rho ∧ rho < 1) (hEta : 1 ≤ eta ∧ eta * rho < 1) :
    Summable (totalAt H eta) ∧ 0 < normalizer H eta := by
  sorry

theorem odds_multiplier {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (a b : Word) (etaPositive : 0 < eta) (normal : 0 < normalizer H eta)
    (ha : 0 < wordWeight H a) (hb : 0 < wordWeight H b) :
    normalizedWord H eta a * wordWeight H b * eta ^ terminalRuns b =
      normalizedWord H eta b * wordWeight H a * eta ^ terminalRuns a := by
  sorry

theorem terminal_expectation_derivative {S : Type} [Fintype S] (H : HMM S)
    (tau : ℝ) (n m : Nat) (positive : 0 < endpointMass H (Real.exp tau) n m) :
    HasDerivAt (fun r => endpointMoment H (Real.exp r) n m 1)
      (endpointMoment H (Real.exp tau) n m 2 - (endpointMoment H (Real.exp tau) n m 1) ^ 2) tau := by
  sorry

theorem decorated_word_weight {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (w : Word) :
    wordWeight (decorated H eta) w = tiltWeight H eta w := by
  sorry

theorem endpoint_forward {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (n m : Nat) :
    endpointDP (decorated H eta) n m = endpointMass H eta n m := by
  sorry

theorem exact_tilt_range (H : HMM Move) (eta c b : ℝ)
    (base : proper H) (emit : H.emit = id)
    (positiveInitial : ∀ i, 0 < H.initial i) (positiveStop : ∀ i, 0 < H.final i)
    (hc : H.step .firstOnly .firstOnly = c ∧ H.step .secondOnly .secondOnly = c)
    (hb : H.step .firstOnly .secondOnly = b ∧ H.step .secondOnly .firstOnly = b)
    (positiveSwitch : 0 < b) (hEta : 0 < eta) :
    Summable (totalAt H eta) ↔ c + eta * b < 1 := by
  sorry

theorem single_endpoint_coefficients {S : Type} [Fintype S] (H : HMM S)
    (eta : ℝ) (valid : validHMM H) (positive : 0 < eta)
    (finiteMass : Summable (totalAt H eta)) (Zpositive : 0 < normalizer H eta) :
    ∃ f, coefficientEquations (trim (decorated H eta)) f ∧
      ∀ n, endpointMarginal H eta n =
        ((if n = 0 then H.empty else 0) +
         ∑ j : S × Phase, if (H.emit j.1).first = 0 then
           (trim (decorated H eta)).initial j * f n j
         else if 0 < n then (trim (decorated H eta)).initial j * f (n - 1) j else 0) /
        normalizer H eta := by
  sorry

theorem rooted_law_normalizes {V S : Type} [Fintype V] [Fintype S] (T : RootedTree V)
    (H : HMM S) (eta : ℝ) (valid : validHMM H) (sym : symmetric H) (positive : 0 < eta)
    (finiteMass : Summable (totalAt H eta)) (Zpositive : 0 < normalizer H eta) :
    (∑' input : (V → Nat) × (V → Word), rootedMass T H eta input.1 input.2) = 1 := by
  sorry

theorem rooted_mass_independent {V S : Type} [Fintype V] [Fintype S]
    (T U : RootedTree V) (H : HMM S) (eta : ℝ) (lengths : V → Nat) (A : V → V → Word)
    (sameEdges : ∀ v w, adjacent T v w ↔ adjacent U v w)
    (transpose : ∀ v w, (A v w).map Move.transpose = A w v) (sym : symmetric H) :
    rootedMass T H eta lengths (orientWords T A) =
      rootedMass U H eta lengths (orientWords U A) := by
  sorry

end TerminalGapTilt
