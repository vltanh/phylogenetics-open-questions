module

public import NNISPRGap.Construction

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem metropolis_stationary {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {w : Distribution Ω} {Q : Kernel Ω} (hw : ∀ x, 0 < w x) (hQ : stochastic Q)
    (hs : ∀ x y, Q x y = Q y x) :
    stochastic (metropolis w Q) ∧ stationary (metropolis w Q) (normalized w) := by
  sorry


end NNISPRGap
