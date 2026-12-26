module
public import RankedBalance.Main
public noncomputable section

namespace RankedBalanceChallenge
open RankedBalance

theorem cellUpdate (p q : Parents) (hp : valid p) (hq : valid q) (hl : p.length = q.length)
    (t j : ℕ) (ht : 2 ≤ t ∧ t ≤ p.length + 1) (hj : 1 ≤ j ∧ j < t) :
    diff p q t j = diff p q (t - 1) j + increment (rankAt p t) (rankAt q t) j := by
  exact RankedBalance.cellUpdate p q hp hq hl t j ht hj

end RankedBalanceChallenge
