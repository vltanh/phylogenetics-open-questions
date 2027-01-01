module

public import NNISPRGap.Edits
public import NNISPRGap.Frequencies

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem score_sum {X R : Type} {D : Classes X R} {n N : ℕ}
    (q : Scale n) {d : Fin N → X} (hd : good D q d) (C : Plan D) :
    48/100*((N:ℝ)*q.s) ≤ ∑ i ∈ C.active, tally (D.A i) d * credit C i := by
  sorry

theorem charge_sum {X R : Type} [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d)
    (C : Plan D) :
    2*gap q N + 4*(N:ℝ)*q.s ≤ ∑ j, charge C q (d j) := by
  sorry


end NNISPRGap
