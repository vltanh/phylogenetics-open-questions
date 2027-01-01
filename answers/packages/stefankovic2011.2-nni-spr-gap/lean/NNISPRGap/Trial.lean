module

public import NNISPRGap.Frequencies
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem trial_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    Real.exp (-128 * (n:ℝ)^2 * gap q N) ≤ peak f d := by
  sorry


end NNISPRGap
