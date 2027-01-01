module

public import NNISPRGap.Deviation
public import NNISPRGap.Population

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem good_sample {X R : Type} [Fintype X] [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hN : abundant q N)
    {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => ¬ good D q d) ≤ failureBound q N := by
  sorry


end NNISPRGap
