import Mathlib

namespace ParsimonyCapacity

/-- Rows of a punctured alignment indexed by cherry-class representatives.
For distinct representatives, the swap competitor has score at least base + g.
Equal surviving rows allow a competitor score at most base + 2*t. -/
theorem margin_bound {r q m t g : ℕ} (base : ℕ)
    (rows : Fin r → Fin (m - t) → Fin q)
    (alt : Fin r → Fin r → ℕ)
    (hgap : ∀ i j, i ≠ j → base + g ≤ alt i j)
    (hclose : ∀ i j, rows i = rows j → alt i j ≤ base + 2 * t)
    (ht : 2 * t < g) :
    r ≤ q ^ (m - t) := by
  sorry

/-- The unpunctured, unique-minimizer case. -/
theorem unique_bound {r q m : ℕ} (base : ℕ)
    (rows : Fin r → Fin m → Fin q)
    (alt : Fin r → Fin r → ℕ)
    (hgap : ∀ i j, i ≠ j → base < alt i j)
    (heq : ∀ i j, rows i = rows j → alt i j ≤ base) :
    r ≤ q ^ m := by
  sorry

/-- If a punctured alignment has a unique minimizer, apply the same bound
with its surviving length. -/
theorem erasure_bound {r q m t : ℕ} (base : ℕ)
    (rows : Fin r → Fin (m - t) → Fin q)
    (alt : Fin r → Fin r → ℕ)
    (hgap : ∀ i j, i ≠ j → base < alt i j)
    (heq : ∀ i j, rows i = rows j → alt i j ≤ base) :
    r ≤ q ^ (m - t) := by
  sorry

/-- Substitute the number of leaves minus the number of disjoint cherries.
The second inequality uses the disjointness of cherries for n ≥ 4. -/
theorem leaf_count_bound {n c q m : ℕ}
    (hc : 2 * c ≤ n) (h : n - c ≤ q ^ m) :
    n - c ≤ q ^ m ∧ n ≤ 2 * q ^ m := by
  sorry

end ParsimonyCapacity
