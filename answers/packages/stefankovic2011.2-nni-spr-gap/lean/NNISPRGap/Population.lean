module

public import NNISPRGap.Signals

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem mixture_centered {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (S U : Component E D) (hw : ∀ i, D.w i = (intensity S i + intensity U i)/2) :
    centered D q (mixture S U q.s) := by
  sorry


end NNISPRGap
