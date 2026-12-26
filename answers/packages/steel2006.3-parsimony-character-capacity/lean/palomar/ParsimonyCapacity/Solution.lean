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
  have hinj : Function.Injective rows := by
    intro i j hij
    by_contra hne
    have h1 := hgap i j hne
    have h2 := hclose i j hij
    omega
  simpa using Fintype.card_le_of_injective rows hinj

/-- The unpunctured, unique-minimizer case. -/
theorem unique_bound {r q m : ℕ} (base : ℕ)
    (rows : Fin r → Fin m → Fin q)
    (alt : Fin r → Fin r → ℕ)
    (hgap : ∀ i j, i ≠ j → base < alt i j)
    (heq : ∀ i j, rows i = rows j → alt i j ≤ base) :
    r ≤ q ^ m := by
  have hinj : Function.Injective rows := by
    intro i j hij
    by_contra hne
    exact (not_lt_of_ge (heq i j hij)) (hgap i j hne)
  simpa using Fintype.card_le_of_injective rows hinj

/-- If a punctured alignment has a unique minimizer, apply the same bound
with its surviving length. -/
theorem erasure_bound {r q m t : ℕ} (base : ℕ)
    (rows : Fin r → Fin (m - t) → Fin q)
    (alt : Fin r → Fin r → ℕ)
    (hgap : ∀ i j, i ≠ j → base < alt i j)
    (heq : ∀ i j, rows i = rows j → alt i j ≤ base) :
    r ≤ q ^ (m - t) := by
  exact unique_bound base rows alt hgap heq

/-- Substitute the number of leaves minus the number of disjoint cherries.
The second inequality uses the disjointness of cherries for n ≥ 4. -/
theorem leaf_count_bound {n c q m : ℕ}
    (hc : 2 * c ≤ n) (h : n - c ≤ q ^ m) :
    n - c ≤ q ^ m ∧ n ≤ 2 * q ^ m := by
  exact ⟨h, by omega⟩

end ParsimonyCapacity
