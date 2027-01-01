module

public import NNISPRGap.Optimizer
public import NNISPRGap.Balance
public import NNISPRGap.Transfer

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem edit_profile {E X R : Type} [Fintype E] [Fintype X] [Fintype R] {D : Classes X R}
    {n N : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (hr : Fintype.card R ≤ 2*n)
    (hN : 0 < N) {d : Fin N → X} (hd : good D q d)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g) (he : edit D q f g) :
    Real.exp (2*gap q N) * peak f d ≤ peak g d := by
  sorry


end NNISPRGap
