module

public import AverageBreakpoint.Defs

public section

namespace AverageBreakpoint

open scoped BigOperators

theorem frequency_bounds {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) (d : ℕ)
    (hcard : ∀ i, (P i).card = M.card) (hd : cost P M ≤ d) :
    (medium P).card * Fintype.card ι ≤ 8 * d ∧
    (light P M).card * Fintype.card ι ≤ 2 * d := by
  sorry

theorem exchange_gain (k w x y z : ℤ) (hh : 5 * k < 6 * w)
    (hx : x ≤ k - w) (hy : y ≤ k - w) (hz : 2 * z ≤ k) :
    x + y + z < w := by
  sorry

theorem table_bound {E : Type*} (B : Finset E) (r ports : ℕ) (components : Finset E → ℕ) :
    tableSlots B r ports components ≤ 2 ^ (10 * r) * ports ^ 3 := by
  sorry

theorem dispersion_bounds {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) (hcard : ∀ i, (P i).card = M.card)
    (hbest : ∀ i, cost P M ≤ cost P (P i)) :
    Fintype.card ι * cost P M ≤ (∑ i, cost P (P i)) ∧
    (∑ i, cost P (P i)) ≤ 2 * (Fintype.card ι * cost P M) := by
  sorry

end AverageBreakpoint
