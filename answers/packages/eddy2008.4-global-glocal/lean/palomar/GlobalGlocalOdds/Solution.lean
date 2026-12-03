import GlobalGlocalOdds.Defs

set_option autoImplicit false

namespace GlobalGlocalOddsChallenge

open GlobalGlocalOdds

open Filter MeasureTheory
open scoped BigOperators

theorem finite_path_factorization {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w) = oddsFromPaths mode n w := by
  sorry

theorem global_normal_limit (mode : ScoreMode) (x : ℝ) :
    Tendsto (fun n => nullProb (fun w : Word (coreLength n) =>
      globalScore mode n w ≤ (n : ℝ) * nullMean mode +
        nullSD mode * Real.sqrt (n : ℝ) * x))
      atTop (𝓝 (normalCDF x)) := by
  sorry

theorem fixed_core_collapse (n : ℕ) (law : Measure (ℕ → Letter))
    (hlaw : backgroundStream law) :
    ∀ᵐ stream ∂law,
      Tendsto (fun L => glocalScore .forward n (prefixWord L stream)) atTop (𝓝 0) ∧
      Tendsto (fun L => adjustedScore .viterbi n (prefixWord L stream))
        atTop (𝓝 ((n : ℝ) * increment .viterbi 0)) := by
  sorry

theorem glocal_scan_limit (mode : ScoreMode) (ρ : ℝ) (hρ : 1 < ρ)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hratio : Tendsto (fun n => (L n : ℝ) / (2 * (n : ℝ))) atTop (𝓝 ρ))
    (law : Measure BrownianPair) (hlaw : standardBrownianPair law)
    (x : ℝ) (hx : ContinuousAt (scanCDF law ρ) x) :
    Tendsto (fun n => nullProb (fun w : Word (L n) =>
      adjustedScore mode n w ≤ (n : ℝ) * nullMean mode +
        nullSD mode * Real.sqrt (n : ℝ) * x))
      atTop (𝓝 (scanCDF law ρ x)) := by
  sorry

theorem global_tail_shift (mode : ScoreMode) (a s t : ℝ)
    (hs : 0 < s) (ha : tiltedMean mode s = a)
    (hrange : nullMean mode < a ∧ a < increment mode 0) :
    Tendsto (fun n =>
      nullProb (fun w : Word (coreLength n) => a * n + t ≤ globalScore mode n w) /
      nullProb (fun w : Word (coreLength n) => a * n ≤ globalScore mode n w))
      atTop (𝓝 (Real.exp (-s * t))) := by
  sorry

theorem glocal_subexponential_rate (mode : ScoreMode) (a : ℝ)
    (ha : nullMean mode < a ∧ a < increment mode 0)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hlog : Tendsto (fun n => Real.log (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (nullProb (fun w : Word (L n) =>
      a * n ≤ glocalScore mode n w)) / n) atTop (𝓝 (rate mode a)) := by
  sorry

theorem nonunit_logarithmic_rates (a : ℝ) (ha : 0 < a) :
    (a < increment .forward 0 → a ≤ rate .forward a ∧
      (rate .forward a = a ↔ a = tiltedMean .forward 1)) ∧
    (a < increment .viterbi 0 → a < rate .viterbi a) := by
  sorry

theorem exponential_target_limit (mode : ScoreMode) (c : ℝ) (hc : 0 ≤ c)
    (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, coreLength n ≤ L n)
    (hlog : Tendsto (fun n => Real.log (L n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => nullProb (fun w : Word (L n) =>
      |glocalScore mode n w / (n : ℝ) - highLimit mode c| > ε))
      atTop (𝓝 0) := by
  sorry

end GlobalGlocalOddsChallenge
