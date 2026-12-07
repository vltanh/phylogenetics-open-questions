module
public import ModeLoss.Results
public section

namespace ModeLossChallenge
open ModeLoss
open scoped BigOperators

theorem randomDomination {Y : Type*} [Fintype Y] [Nonempty Y]
    (h ell : Y → ℝ) (c : ℝ) (hc : 0 < c) :
    (∑ y, max 0 (c + h y - ell y)) ≤ c ↔
    ∃ q : Y → ℝ, Probability q ∧ ∀ y, h y + c * (1 - q y) ≤ ell y :=
  ModeLoss.randomDomination h ell c hc

theorem preserves_of_blockBudget {Y U : Type*} [Fintype Y] [DecidableEq Y]
    (L : Sum Y U → Y → ℝ) (hBudget : BlockBudget L) : Preserves L :=
  ModeLoss.preserves_of_blockBudget L hBudget

end ModeLossChallenge
