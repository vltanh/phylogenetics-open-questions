import Tams.Defs

namespace TamsChallenge
open Tams

theorem pair_rounding {n : ℕ} (v : View n) (e : Arc n) :
    backward (refine v.rank low) e + backward (refine v.rank high) e ≤ loss v e := by
  sorry

theorem rounding {n : ℕ} (v : View n) (es : List (Arc n)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ 2 * backCount r es ≤ totalLoss v es := by
  sorry

theorem injective_cost {n : ℕ} (v : View n) (hv : Function.Injective v.rank) (es : List (Arc n)) :
    totalLoss v es = 2 * backCount v.rank es := by
  sorry

theorem threshold_equiv {n : ℕ} (es : List (Arc n)) (k : ℕ) :
    (∃ v : View n, totalLoss v es ≤ 2 * k) ↔
      (∃ r : Fin n → ℕ, Function.Injective r ∧ backCount r es ≤ k) := by
  sorry

end TamsChallenge
