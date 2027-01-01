module

public import NNISPRGap.Columns

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem report_zero (x : Row) : report5 x 0 = 0 := by
  sorry

theorem report_pulse (x : Row) (e : Branch) (t : Letter) :
    report5 x (pulse e t) = pattern (columns x e) t := by
  sorry

theorem pulse_flips (e : Branch) {t : Letter} (h : t ≠ 0) : flips (pulse e t) = {e} := by
  sorry

theorem single_pulse {z : Branch → Letter} {e : Branch} (h : flips z = {e}) :
    z e ≠ 0 ∧ z = pulse e (z e) := by
  sorry

theorem few_flips {z : Branch → Letter} (h : (flips z).card < 2) :
    z = 0 ∨ ∃ e t, t ≠ 0 ∧ z = pulse e t := by
  sorry


end NNISPRGap
