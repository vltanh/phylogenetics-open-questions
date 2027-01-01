module

public import NNISPRGap.Construction
public import NNISPRGap.LocalGain
public import NNISPRGap.Budget

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem log_range {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    (∀ x, 0 < w x) ∧ ∀ x, potential w (G.lift mode) x ≤ 256*(n:ℝ)^2*gap q N := by
  sorry

theorem log_gain {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x))
    {x y : Ω} (he : edit G.D q (G.F x) (G.F y)) :
    Real.log (w x) + gap q N ≤ Real.log (w y) := by
  sorry


end NNISPRGap
