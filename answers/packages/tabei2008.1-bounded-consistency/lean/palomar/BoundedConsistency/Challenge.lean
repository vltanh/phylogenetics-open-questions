module

public import BoundedConsistency.Defs

public section

open scoped BigOperators

namespace BoundedConsistency

variable {m k n a p : ℕ}

theorem cutoff_row_card {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (_hτ : 0 < τ) (i : Fin m) :
    (rowWidth τ A i : ℝ) * τ ≤ 1 := by
  sorry

theorem cutoff_column_card {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (hτ : 0 < τ) (j : Fin n) :
    (columnWidth τ A j : ℝ) * τ ≤ 1 := by
  sorry

theorem cutoff_preserves_mass {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (_hτ : 0 < τ) : DoublySubstochastic (cut τ A) := by
  sorry

theorem product_preserves_mass {A : Table m k} {B : Table k n}
    (hA : DoublySubstochastic A) (hB : DoublySubstochastic B) :
    DoublySubstochastic (product A B) := by
  sorry

theorem convex_preserves_mass {b : ℕ} (tables : Fin b → Table m n) (coeff : Fin b → ℝ)
    (mass : ∀ r, DoublySubstochastic (tables r)) (nonneg : ∀ r, 0 ≤ coeff r)
    (normal : ∑ r, coeff r = 1) :
    DoublySubstochastic (fun i j => ∑ r, coeff r * tables r i j) := by
  sorry

theorem sparse_join_exact (A : Table m k) (B : Table k n)
    (i : Fin m) (j : Fin n) : joinOn A B i j = product A B i j := by
  sorry

theorem mask_preserves_mass (A : Table m n) {B : Table m n}
    (hB : DoublySubstochastic B) {τ : ℝ} (_hτ : 0 < τ) :
    DoublySubstochastic (maskedCut τ A B) := by
  sorry

theorem mask_cannot_add_support (A B : Table m n) (τ : ℝ)
    (i : Fin m) (j : Fin n) (h : A i j = 0) : maskedCut τ A B i j = 0 := by
  sorry

theorem projection_exact (length : Fin a → ℕ)
    (column : ∀ r, Fin (length r) → Fin p)
    (lookup : ∀ r, Fin p → Option (Fin (length r)))
    (inverse : ∀ r i u, lookup r u = some i ↔ column r i = u)
    (pair : ∀ r, Table (length r) (length r))
    (floor : ℝ) (separation : ℕ) (u v : Fin p) :
    scatter length column pair floor separation u v =
      gather length lookup pair floor separation u v := by
  sorry

end BoundedConsistency
