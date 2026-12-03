import TimedPstd.Model

open MeasureTheory TimedPstd

variable {m k l : ℕ}

namespace TimedPstdChallenge

theorem density_mass (M : PulseModel m k) (hm : 2 ≤ m) :
    (∫⁻ g, ENNReal.ofReal (density M g) ∂ reference m) = 1 := by
  sorry

theorem density_cell_support (M : PulseModel m k) (g h : Genealogy m)
    (hs : sameCell M g h) :
    (0 < density M g ↔ 0 < density M h) := by
  sorry

theorem directedKL_infinite_iff (M : PulseModel m k) (N : PulseModel m l)
    (hm : 2 ≤ m) :
    directedKL (density M) (density N) = ⊤ ↔
      ∃ g, admissible g ∧ offBoundary M g ∧ offBoundary N g ∧
        0 < density M g ∧ density N g = 0 := by
  sorry

theorem last_event_tail (M : PulseModel m k) (hm : 2 ≤ m) (u : ℝ) (hu : 0 ≤ u)
    (T : ℝ) (hT0 : 0 ≤ T) (hT : ∀ t ∈ M.boundary, t ≤ T) :
    (∫⁻ g, (if ∃ i, T + u < g.2 i then ENNReal.ofReal (density M g) else 0)
          ∂ reference m) ≤
      ENNReal.ofReal ((m - 1 : ℕ) *
        Real.exp (-M.rates M.boundary.length M.root * u / (m - 1 : ℕ))) := by
  sorry

theorem mixture_estimators (p q : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp1 : (∫⁻ g, ENNReal.ofReal (p g) ∂ reference m) = 1)
    (hq1 : (∫⁻ g, ENNReal.ofReal (q g) ∂ reference m) = 1) :
    let r := fun g => p g / (p g + q g)
    (∫ g, mixture p q g * hScore (r g) ∂ reference m) = hellingerSq p q ∧
    (∫ g, mixture p q g * jsScore (r g) ∂ reference m) =
      ((directedKL p (mixture p q) + directedKL q (mixture p q)) / 2).toReal := by
  sorry

theorem shifted_exponential_comparison (a b rate : ℝ) (hab : a < b) (hr : 0 < rate) :
    (∫ t : ℝ, (Real.sqrt (shiftedExp a rate t) -
               Real.sqrt (shiftedExp b rate t)) ^ 2 / 2) =
      1 - Real.exp (-rate * (b - a) / 2) ∧
    (∫⁻ t : ℝ, klMass (shiftedExp a rate t) (shiftedExp b rate t)) = ⊤ ∧
    (∫⁻ t : ℝ, klMass (shiftedExp b rate t) (shiftedExp a rate t)) =
      ENNReal.ofReal (rate * (b - a)) := by
  sorry

end TimedPstdChallenge
