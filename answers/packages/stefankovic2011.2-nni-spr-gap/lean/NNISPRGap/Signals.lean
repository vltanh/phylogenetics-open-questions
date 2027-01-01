module

public import NNISPRGap.Generator
public import NNISPRGap.Agreement

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem component_signals {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (S : Component E D) :
    (∀ i, |chance (site S.f (edgeLaw S q.s)) (D.A i) - q.s * intensity S i| ≤ 3*q.H^2) ∧
    chance (site S.f (edgeLaw S q.s)) (other D) ≤ q.H^2 := by
  sorry


end NNISPRGap
