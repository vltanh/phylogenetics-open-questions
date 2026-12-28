import QuintetRank.Transport

namespace QuintetRank

open scoped BigOperators Topology

def unorderedIndex : Pair → Fin 10 := fun x =>
  ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]] x.1 x.2

def unorderedRepresentative : Fin 10 → Pair :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1),
    (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

theorem representative_cases (ab : Pair) :
    unorderedRepresentative (unorderedIndex ab) = ab ∨
      unorderedRepresentative (unorderedIndex ab) = (ab.2, ab.1) := by
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

noncomputable def unorderedSelector : Matrix Pair (Fin 10) ℝ :=
  fun ab k => if unorderedIndex ab = k then 1 else 0

/-- The rooted-cherry exchangeability calculation has exactly ten row types. -/
theorem symmetric_pair_rank_le_ten {J : Type*} [Fintype J]
    (A : Matrix Pair J ℝ) (h : ∀ a b j, A (a, b) j = A (b, a) j) :
    A.rank ≤ 10 := by
  let B : Matrix (Fin 10) J ℝ := fun k j => A (unorderedRepresentative k) j
  have hrep (ab : Pair) (j : J) :
      A (unorderedRepresentative (unorderedIndex ab)) j = A ab j := by
    rcases representative_cases ab with hsame | hswap
    · rw [hsame]
    · rw [hswap]
      exact h ab.2 ab.1 j
  have hfactor : unorderedSelector * B = A := by
    ext ab j
    change (∑ k : Fin 10, unorderedSelector ab k * B k j) = A ab j
    simp [unorderedSelector, B, ite_mul, hrep]
  calc
    A.rank = (unorderedSelector * B).rank := by rw [hfactor]
    _ ≤ B.rank := Matrix.rank_mul_le_right _ _
    _ ≤ 10 := by simpa using Matrix.rank_le_card_height B

/-- Separate pendant channels do not destroy the rooted-cherry upper bound. -/
theorem cherry_with_leaf_channels_rank_le_ten {J : Type*} [Fintype J]
    (A : Matrix Pair J ℝ) (L : Matrix Pair Pair ℝ) (R : Matrix J J ℝ)
    (h : ∀ a b j, A (a, b) j = A (b, a) j) : (L * A * R).rank ≤ 10 := by
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (symmetric_pair_rank_le_ten A h))

section Marginalization

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def marginalMatrix (A : Matrix I (J × K) ℝ) : Matrix I J ℝ :=
  fun i j => ∑ k, A i (j, k)

noncomputable def marginalKernel : Matrix (J × K) J ℝ := by
  classical
  exact fun jk j => if jk.1 = j then 1 else 0

theorem marginal_as_product (A : Matrix I (J × K) ℝ) :
    marginalMatrix A = A * marginalKernel := by
  classical
  ext i j
  change (∑ k : K, A i (j, k)) = ∑ jk : J × K, A i jk * marginalKernel jk j
  simp only [marginalKernel, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_comm]
  simp

theorem marginal_rank_le (A : Matrix I (J × K) ℝ) :
    (marginalMatrix A).rank ≤ A.rank := by
  rw [marginal_as_product]
  exact Matrix.rank_mul_le_left _ _

theorem full_rank_lifts_from_marginal (A : Matrix I (J × K) ℝ)
    (h : (marginalMatrix A).rank = Fintype.card I) : A.rank = Fintype.card I := by
  exact le_antisymm (Matrix.rank_le_card_height A) (h ▸ marginal_rank_le A)

end Marginalization

/-- A nonzero selected minor persists on a neighborhood of the witness. -/
theorem nonzero_minor_near {X : Type*} [TopologicalSpace X]
    (A : X → Matrix Pair Triple ℝ) (x₀ : X) (hA : Continuous A)
    (h₀ : A x₀ = reducedFlat) :
    ∀ᶠ x in 𝓝 x₀, ((A x).submatrix selectedRow selectedCol).det ≠ 0 := by
  have hminor : Continuous (fun x => (A x).submatrix selectedRow selectedCol) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (selectedCol j)).comp
      ((continuous_apply (selectedRow i)).comp hA)
  apply hminor.matrix_det.continuousAt.eventually_ne
  rw [h₀]
  exact real_model_minor_det_ne_zero

theorem full_rank_near {X : Type*} [TopologicalSpace X]
    (A : X → Matrix Pair Triple ℝ) (x₀ : X) (hA : Continuous A)
    (h₀ : A x₀ = reducedFlat) : ∀ᶠ x in 𝓝 x₀, (A x).rank = 16 := by
  filter_upwards [nonzero_minor_near A x₀ hA h₀] with x hx
  have hminor := Matrix.rank_of_det_ne_zero hx
  have hle := Matrix.rank_submatrix_le (A x) selectedRow selectedCol
  have hupper := Matrix.rank_le_card_height (A x)
  norm_num [BlockIndex, Pair, Charge] at hminor hupper
  omega

end QuintetRank
