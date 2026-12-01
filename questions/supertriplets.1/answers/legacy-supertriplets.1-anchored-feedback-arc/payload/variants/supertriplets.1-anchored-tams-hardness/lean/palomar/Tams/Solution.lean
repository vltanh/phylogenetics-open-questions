import Tams.Main

namespace TamsChallenge
open Tams

theorem pair_rounding {n : ℕ} (v : View n) (e : Arc n) :
    backward (refine v.rank low) e + backward (refine v.rank high) e ≤ loss v e := by
  exact Tams.pair_rounding v e

theorem rounding {n : ℕ} (v : View n) (es : List (Arc n)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ 2 * backCount r es ≤ totalLoss v es := by
  exact Tams.rounding v es

theorem injective_cost {n : ℕ} (v : View n) (hv : Function.Injective v.rank) (es : List (Arc n)) :
    totalLoss v es = 2 * backCount v.rank es := by
  exact Tams.injective_cost v hv es

theorem threshold_equiv {n : ℕ} (es : List (Arc n)) (k : ℕ) :
    (∃ v : View n, totalLoss v es ≤ 2 * k) ↔
      (∃ r : Fin n → ℕ, Function.Injective r ∧ backCount r es ≤ k) := by
  exact Tams.threshold_equiv es k

end TamsChallenge
