module

public import NNISPRGap.Budget
public import NNISPRGap.Volume

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem profile_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (peak f d) := by
  sorry

theorem uniform_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (h : q.s = Real.exp (-q.L)) (hm : Fintype.card E ≤ 2*n) (hN : abundant q N)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (integrated f d (uniformJC E)) := by
  sorry


end NNISPRGap
