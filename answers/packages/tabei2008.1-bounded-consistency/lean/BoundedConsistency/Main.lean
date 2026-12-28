module

public import BoundedConsistency.Defs

@[expose] public section

open scoped BigOperators

namespace BoundedConsistency

variable {m k n a p : ℕ}

private theorem mass_of_entrywise {A B : Table m n} (hA : DoublySubstochastic A)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ A i j) : DoublySubstochastic B := by
  refine ⟨fun i j => (hB i j).1, ?_, ?_⟩
  · intro i
    exact (Finset.sum_le_sum (fun j _ => (hB i j).2)).trans (hA.2.1 i)
  · intro j
    exact (Finset.sum_le_sum (fun i _ => (hB i j).2)).trans (hA.2.2 j)

private theorem cutoff_entrywise {A : Table m n} (hA : DoublySubstochastic A)
    (τ : ℝ) (i : Fin m) (j : Fin n) : 0 ≤ cut τ A i j ∧ cut τ A i j ≤ A i j := by
  unfold cut
  split <;> exact ⟨by first | exact hA.1 i j | exact le_rfl,
    by first | exact le_rfl | exact hA.1 i j⟩

theorem cutoff_row_card {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (_hτ : 0 < τ) (i : Fin m) :
    (rowWidth τ A i : ℝ) * τ ≤ 1 := by
  classical
  let kept := Finset.univ.filter (fun j => τ ≤ A i j)
  calc
    (rowWidth τ A i : ℝ) * τ = ∑ j ∈ kept, τ := by
      simp [rowWidth, kept, nsmul_eq_mul]
    _ ≤ ∑ j ∈ kept, A i j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
    _ ≤ ∑ j, A i j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ kept) (fun j _ _ => hA.1 i j)
    _ ≤ 1 := hA.2.1 i

theorem cutoff_column_card {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (hτ : 0 < τ) (j : Fin n) :
    (columnWidth τ A j : ℝ) * τ ≤ 1 := by
  classical
  let T : Table n m := fun j i => A i j
  have hT : DoublySubstochastic T := ⟨fun j i => hA.1 i j, hA.2.2, hA.2.1⟩
  exact cutoff_row_card hT hτ j

theorem cutoff_preserves_mass {A : Table m n} (hA : DoublySubstochastic A)
    {τ : ℝ} (_hτ : 0 < τ) : DoublySubstochastic (cut τ A) := by
  exact mass_of_entrywise hA (cutoff_entrywise hA τ)

theorem product_preserves_mass {A : Table m k} {B : Table k n}
    (hA : DoublySubstochastic A) (hB : DoublySubstochastic B) :
    DoublySubstochastic (product A B) := by
  classical
  refine ⟨fun i j => Finset.sum_nonneg (fun r _ => mul_nonneg (hA.1 i r) (hB.1 r j)), ?_, ?_⟩
  · intro i
    unfold product
    calc
      (∑ j, ∑ r, A i r * B r j) = ∑ r, A i r * ∑ j, B r j := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ r, A i r := Finset.sum_le_sum
        (fun r _ => mul_le_of_le_one_right (hA.1 i r) (hB.2.1 r))
      _ ≤ 1 := hA.2.1 i
  · intro j
    unfold product
    calc
      (∑ i, ∑ r, A i r * B r j) = ∑ r, (∑ i, A i r) * B r j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ ∑ r, B r j := Finset.sum_le_sum
        (fun r _ => mul_le_of_le_one_left (hB.1 r j) (hA.2.2 r))
      _ ≤ 1 := hB.2.2 j

/-- Averaging products and the direct posterior preserves the mass bound. -/
theorem convex_preserves_mass {b : ℕ} (tables : Fin b → Table m n) (coeff : Fin b → ℝ)
    (mass : ∀ r, DoublySubstochastic (tables r)) (nonneg : ∀ r, 0 ≤ coeff r)
    (normal : ∑ r, coeff r = 1) :
    DoublySubstochastic (fun i j => ∑ r, coeff r * tables r i j) := by
  refine ⟨fun i j => Finset.sum_nonneg (fun r _ => mul_nonneg (nonneg r) ((mass r).1 i j)), ?_, ?_⟩
  · intro i
    rw [← normal, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (nonneg r) ((mass r).2.1 i))
  · intro j
    rw [← normal, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (nonneg r) ((mass r).2.2 j))

theorem sparse_join_exact (A : Table m k) (B : Table k n)
    (i : Fin m) (j : Fin n) : joinOn A B i j = product A B i j := by
  classical
  simp only [joinOn, product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases ha : A i r = 0 <;> by_cases hb : B r j = 0 <;> simp [ha, hb]

theorem mask_preserves_mass (A : Table m n) {B : Table m n}
    (hB : DoublySubstochastic B) {τ : ℝ} (_hτ : 0 < τ) :
    DoublySubstochastic (maskedCut τ A B) := by
  apply mass_of_entrywise hB
  intro i j
  unfold maskedCut
  split
  · exact cutoff_entrywise hB τ i j
  · exact ⟨le_rfl, hB.1 i j⟩

theorem mask_cannot_add_support (A B : Table m n) (τ : ℝ)
    (i : Fin m) (j : Fin n) (h : A i j = 0) : maskedCut τ A B i j = 0 := by
  simp [maskedCut, h]

theorem projection_exact (length : Fin a → ℕ)
    (column : ∀ r, Fin (length r) → Fin p)
    (lookup : ∀ r, Fin p → Option (Fin (length r)))
    (inverse : ∀ r i u, lookup r u = some i ↔ column r i = u)
    (pair : ∀ r, Table (length r) (length r))
    (floor : ℝ) (separation : ℕ) (u v : Fin p) :
    scatter length column pair floor separation u v =
      gather length lookup pair floor separation u v := by
  classical
  unfold scatter gather
  congr 1
  split
  · apply Finset.sum_congr rfl
    intro r _
    cases hu : lookup r u with
    | none =>
      have absent (i : Fin (length r)) : column r i ≠ u := by
        intro e
        have h := (inverse r i u).mpr e
        simp [hu] at h
      simp [absent]
    | some b =>
      cases hv : lookup r v with
      | none =>
        have absent (j : Fin (length r)) : column r j ≠ v := by
          intro e
          have h := (inverse r j v).mpr e
          simp [hv] at h
        simp [absent]
      | some c =>
        have preimage_u (i : Fin (length r)) : column r i = u ↔ i = b := by
          rw [← inverse, hu, Option.some.injEq, eq_comm]
        have preimage_v (j : Fin (length r)) : column r j = v ↔ j = c := by
          rw [← inverse, hv, Option.some.injEq, eq_comm]
        have indicator (i j : Fin (length r)) :
            (if i < j ∧ column r i = u ∧ column r j = v then weight floor (pair r i j) else 0) =
              if i = b then if j = c then if i < j then weight floor (pair r i j) else 0 else 0 else 0 := by
          simp only [preimage_u, preimage_v]
          by_cases hi : i = b <;> by_cases hj : j = c <;> simp [hi, hj]
        simp_rw [indicator]
        simp [Finset.sum_ite_eq']
  · rfl

end BoundedConsistency
