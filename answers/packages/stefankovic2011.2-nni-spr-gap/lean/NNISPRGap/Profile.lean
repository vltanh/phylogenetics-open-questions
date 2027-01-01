module

public import NNISPRGap.Fit
public import NNISPRGap.Product

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem likelihood_continuous {E X : Type} [Fintype E] {N : ℕ}
    (f : Report E X) (d : Fin N → X) : Continuous (likelihood f d) := by
  sorry

theorem likelihood_range {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {a : E → ℝ} (ha : legal a) :
    likelihood f d a ∈ Set.Icc (0:ℝ) 1 := by
  sorry

theorem profile_max {E X : Type} [Fintype E] {N : ℕ}
    (f : Report E X) (d : Fin N → X) :
    (∃ a, legal a ∧ likelihood f d a = peak f d) ∧
      ∀ a, legal a → likelihood f d a ≤ peak f d := by
  sorry

theorem compare_fit {E X : Type} [Fintype E] {N : ℕ} {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (d : Fin N → X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ (Fintype.card E * N) * likelihood f d a ≤ likelihood f d b := by
  sorry


end NNISPRGap
