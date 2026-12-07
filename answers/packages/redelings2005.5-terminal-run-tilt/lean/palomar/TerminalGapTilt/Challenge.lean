module

public import TerminalGapTilt.Core

@[expose] public section

open scoped BigOperators

namespace TerminalGapTilt

theorem terminal_transpose (w : Word) :
    terminalRuns (w.map Move.transpose) = terminalRuns w := by
  sorry

theorem terminalRuns_le_length (w : Word) : terminalRuns w ≤ w.length := by
  sorry

theorem endpoints_transpose (w : Word) :
    endpoints (w.map Move.transpose) = (endpoints w).swap := by
  sorry

theorem geometric_normalizer {S : Type} [Fintype S] (H : HMM S) (eta C rho : ℝ)
    (base : proper H) (tail : geometricTail H C rho)
    (_hC : 0 ≤ C) (hRho : 0 < rho ∧ rho < 1) (hEta : 1 ≤ eta ∧ eta * rho < 1) :
    Summable (totalAt H eta) ∧ 0 < normalizer H eta := by
  sorry

theorem odds_multiplier {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (a b : Word) (etaPositive : 0 < eta) (normal : 0 < normalizer H eta)
    (ha : 0 < wordWeight H a) (hb : 0 < wordWeight H b) :
    (normalizedWord H eta a / normalizedWord H eta b) / (wordWeight H a / wordWeight H b) =
      eta ^ terminalRuns a / eta ^ terminalRuns b := by
  sorry

theorem normalized_word_total {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (hs : Summable (totalAt H eta)) (hz : 0 < normalizer H eta) :
    HasSum (fun n : ℕ => ∑ w : Fin n → Move, normalizedWord H eta (List.ofFn w)) 1 := by
  sorry

theorem normalized_word_transpose {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (sym : symmetric H) (w : Word) :
    normalizedWord H eta (w.map Move.transpose) = normalizedWord H eta w := by
  sorry

theorem endpoint_mass_transpose {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (sym : symmetric H) (n m : ℕ) :
    endpointMass H eta n m = endpointMass H eta m n := by
  sorry

theorem terminal_expectation_derivative {S : Type} [Fintype S] (H : HMM S)
    (tau : ℝ) (n m : Nat) (positive : 0 < endpointMass H (Real.exp tau) n m) :
    HasDerivAt (fun r => endpointMoment H (Real.exp r) n m 1)
      (endpointMoment H (Real.exp tau) n m 2 - (endpointMoment H (Real.exp tau) n m 1) ^ 2) tau := by
  sorry

theorem unique_accepting_phases (w : Word) :
    ∃! path : List (Move × Phase),
      path.map Prod.fst = w ∧ AcceptingSuffix .leading path := by
  sorry

theorem rooted_mass_adjacent_move {V S : Type} [Fintype V] [Fintype S]
    (T U : RootedTree V) (H : HMM S) (eta : ℝ) (lengths : V → ℕ) (A : V → V → Word)
    (forward : T.parent U.root = some T.root) (back : U.parent T.root = some U.root)
    (others : ∀ v, v ≠ T.root → v ≠ U.root → T.parent v = U.parent v)
    (tr : ∀ v w, (A v w).map Move.transpose = A w v) (sym : symmetric H) :
    rootedMass T H eta lengths (orientWords T A) =
      rootedMass U H eta lengths (orientWords U A) := by
  sorry

end TerminalGapTilt
