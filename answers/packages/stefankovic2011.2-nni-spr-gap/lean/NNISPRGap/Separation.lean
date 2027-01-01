module

public import NNISPRGap.Lift
public import NNISPRGap.Comparisons
public import NNISPRGap.Trap
public import NNISPRGap.Fast

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem mixing_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ}
    (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    separated G w (gap q N) := by
  sorry


end NNISPRGap
