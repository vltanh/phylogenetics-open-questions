module

public import NNISPRGap.Trial

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem optimizer_bound {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f)
    {a : E → ℝ} (ha : legal a) (h : likelihood f d a = peak f d) (i : E) :
    a i ≤ q.T := by
  sorry

theorem floored_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    ∃ a : E → ℝ, shortFit q a ∧ (∀ i, a i ≤ q.T) ∧
      Real.exp (-4*(N:ℝ)*q.s) * peak f d ≤ likelihood f d a := by
  sorry


end NNISPRGap
