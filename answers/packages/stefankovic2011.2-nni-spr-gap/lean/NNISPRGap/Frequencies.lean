module

public import NNISPRGap.Observations
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem varied_count {X R : Type} [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d) :
    tally (fun x => x ≠ D.o) d ≤ 4*(n:ℝ)*N*q.s := by
  sorry


end NNISPRGap
