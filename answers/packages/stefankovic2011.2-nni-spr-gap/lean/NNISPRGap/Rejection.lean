module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

/-- **Theorem B** (`ext:metropolis`). Stochasticity and stationarity after Metropolis acceptance or rejection. -/
theorem metropolis_stationary {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {w : Distribution Ω} {Q : Kernel Ω} (hw : ∀ x, 0 < w x) (hQ : stochastic Q)
    (hs : ∀ x y, Q x y = Q y x) :
    stochastic (metropolis w Q) ∧ stationary (metropolis w Q) (normalized w) := by
  have hrow : stochastic (metropolis w Q) := by
    intro x
    constructor
    · intro y
      have ha : 0 ≤ accept w x y := le_min zero_le_one (div_nonneg (hw y).le (hw x).le)
      refine add_nonneg (mul_nonneg ((hQ x).1 y) ha) (ite_nonneg ?_ le_rfl)
      exact Finset.sum_nonneg fun z _ ↦
        mul_nonneg ((hQ x).1 z) (sub_nonneg.mpr (min_le_left _ _))
    · unfold metropolis
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Eq.trans ?_ (hQ x).2
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
  have hflow (x y : Ω) : w x * accept w x y = min (w x) (w y) := by
    rw [accept, mul_min_of_nonneg _ _ (hw x).le, mul_one, mul_div_cancel₀ _ (hw x).ne']
  have balance (x y : Ω) :
      normalized w x * metropolis w Q x y = normalized w y * metropolis w Q y x := by
    by_cases h : x = y
    · subst y
      rfl
    simp only [normalized, metropolis, ite_eq_right h, ite_eq_right (Ne.symm h), add_zero,
      div_mul_eq_mul_div]
    rw [mul_left_comm (w x), mul_left_comm (w y), hflow, hflow, hs x y, min_comm]
  refine ⟨hrow, fun y ↦ ?_⟩
  simp_rw [balance _ y]
  rw [← Finset.mul_sum, (hrow y).2, mul_one]

end NNISPRGap
