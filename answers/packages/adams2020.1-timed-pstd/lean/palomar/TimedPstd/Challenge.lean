import TimedPstd.Model

open MeasureTheory TimedPstd
open scoped ENNReal

variable {m k : ℕ}

namespace TimedPstdChallenge

theorem density_cell_support (M : PulseModel m k) (g h : Genealogy m)
    (hs : sameCell M g h) :
    (0 < density M g ↔ 0 < density M h) := by
  sorry

theorem kl_top_of_positive_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) (s : Set α) (hs : MeasurableSet s) (hm : μ s ≠ 0)
    (hp : ∀ x ∈ s, 0 < p x) (hq : ∀ x ∈ s, q x = 0) :
    (∫⁻ x, klMass (p x) (q x) ∂μ) = ⊤ := by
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

theorem hScore_range (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ hScore r ∧ hScore r ≤ 1 := by
  sorry

theorem jsScore_range (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ jsScore r ∧ jsScore r ≤ Real.log 2 := by
  sorry

theorem shifted_exponential_normalized (a rate : ℝ) (hr : 0 < rate) :
    (∫ t : ℝ, shiftedExp a rate t) = 1 := by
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
