module

public import GlobalGlocalOdds.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GlobalGlocalOdds

theorem finite_path_factorization {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w) = oddsFromPaths mode n w := by
  sorry

theorem global_single_window (mode : ScoreMode) (n : ℕ) (w : Word (coreLength n)) :
    glocalScore mode n w = globalScore mode n w := by
  sorry

theorem forward_scan_bounds {L : ℕ} (n : ℕ) (hL : coreLength n ≤ L) (w : Word L) :
    let M := placementCount n L
    let peak := finiteMax (Finset.range M) (fun i => windowScore .forward n i w)
    peak - Real.log (M : ℝ) ≤ glocalScore .forward n w ∧ glocalScore .forward n w ≤ peak := by
  sorry

theorem emission_normalization :
    (∑ a : Letter, background a) = 1 ∧ ∀ route, (∑ a : Letter, emission route a) = 1 := by
  sorry

theorem unit_tilt_masses :
    tiltedMass .forward 1 = 1 ∧ tiltedMass .viterbi 1 = 7 / 8 := by
  sorry

theorem nonunit_logarithmic_rates (a : ℝ) (ha : 0 < a) :
    (a < increment .forward 0 → a ≤ rate .forward a ∧
      (rate .forward a = a ↔ a = tiltedMean .forward 1)) ∧
    (a < increment .viterbi 0 → a < rate .viterbi a) := by
  sorry

theorem global_normal_limit (m : ScoreMode) :
    TendstoInDistribution (standardizedGlobal m) Filter.atTop (fun x : ℝ => x)
      (fun _ => nullStream) (gaussianReal 0 1) := by
  sorry

theorem raw_length_offset {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w + rawOffset n L) = rawProfileOdds mode n w := by
  sorry

theorem null_prefix_probability (L : ℕ) (event : Word L → Prop) :
    (nullStream {s | event (prefixWord L s)}).toReal = nullProb event := by
  sorry

end GlobalGlocalOdds
