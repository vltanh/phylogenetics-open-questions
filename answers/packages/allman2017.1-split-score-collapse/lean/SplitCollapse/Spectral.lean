import SplitCollapse.Combinatorics

namespace SplitCollapse
open scoped BigOperators Matrix
open Polynomial
noncomputable section

theorem gram_hermitian {R C : Type*} [Fintype C] (F : Matrix R C ℝ) :
    (gram F).IsHermitian := by
  simpa [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self F

theorem squared_spectrum_eigenvalues {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] (F : Matrix R C ℝ) :
    squaredSpectrum F = List.ofFn (gram_hermitian F).eigenvalues₀ := by
  simpa [squaredSpectrum] using
    (gram_hermitian F).sort_roots_charpoly_eq_eigenvalues₀

theorem weighted_matrix_pullback {I R C : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq R] [DecidableEq C] (row : I → R) (col : I → C)
    (hrow : Function.Injective row) (hcol : Function.Injective col) (w : I → ℝ) :
    (weightedMatrix row col w).submatrix row col = Matrix.diagonal w := by
  ext i j
  simp only [Matrix.submatrix_apply, weightedMatrix]
  have hentry : (∑ a, if row a = row i ∧ col a = col j then w a else 0) =
      (if i = j then w i else 0) := by
    simp only [hrow.eq_iff, hcol.eq_iff]
    by_cases hij : i = j
    · subst j
      simp
    · have hz : ∀ a : I, ¬ (a = i ∧ a = j) := by
        intro a ha
        exact hij (ha.1.symm.trans ha.2)
      simp [hij, hz]
  simpa [Matrix.diagonal_apply] using hentry

theorem observed_matrix_reindex {I R C : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq R] [DecidableEq C] (row : I → R) (col : I → C)
    (hrow : Function.Injective row) (hcol : Function.Injective col) (w : I → ℝ) :
    (observedMatrix row col w).submatrix (supportEquiv row hrow)
      (supportEquiv col hcol) = Matrix.diagonal w := by
  exact weighted_matrix_pullback row col hrow hcol w

theorem gram_submatrix_equiv {I J R C : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype C] (F : Matrix R C ℝ) (er : I ≃ R) (ec : J ≃ C) :
    gram (F.submatrix er ec) = (gram F).submatrix er er := by
  simpa [gram, Matrix.transpose_submatrix] using
    (Matrix.submatrix_mul_equiv F Fᵀ er ec er)

theorem score_submatrix_equiv {I J R C : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype C] [DecidableEq I] [DecidableEq R]
    (F : Matrix R C ℝ) (er : I ≃ R) (ec : J ≃ C) (k : ℕ) :
    scoreSq k (F.submatrix er ec) = scoreSq k F := by
  have hc : (gram (F.submatrix er ec)).charpoly = (gram F).charpoly := by
    rw [gram_submatrix_equiv]
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex er.symm (gram F)
  simp only [scoreSq, squaredSpectrum, hc]

theorem diagonal_gram {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) :
    gram (Matrix.diagonal w) = Matrix.diagonal (fun i => w i ^ 2) := by
  simp [gram, Matrix.diagonal_mul_diagonal, pow_two]

theorem diagonal_gram_roots {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) :
    (gram (Matrix.diagonal w)).charpoly.roots =
      (Finset.univ : Finset I).val.map (fun i => w i ^ 2) := by
  rw [diagonal_gram, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [← map_pow]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)

theorem diagonal_score {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (k : ℕ) : scoreSq k (Matrix.diagonal w) = weightedScoreSq k w := by
  simp only [scoreSq, squaredSpectrum, diagonal_gram_roots,
    weightedScoreSq, weightedSpectrum]

theorem observed_score_common {I R C : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (row : I → R) (col : I → C) (hrow : Function.Injective row)
    (hcol : Function.Injective col) (w : I → ℝ) (k : ℕ) :
    scoreSq k (observedMatrix row col w) = weightedScoreSq k w := by
  classical
  rw [← score_submatrix_equiv (observedMatrix row col w)
    (supportEquiv row hrow) (supportEquiv col hcol) k,
    observed_matrix_reindex row col hrow hcol w, diagonal_score]

theorem simultaneous_weighted_scores {I L K : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    (X : I → L → K) (b : ℕ) (h : Separated X b) (w : I → ℝ) (k : ℕ)
    (A : Finset L) (hA : b ≤ A.card) (hB : b ≤ Aᶜ.card) :
    scoreSq k (observedMatrix (sideRows X A) (sideRows X Aᶜ) w) =
      weightedScoreSq k w := by
  classical
  obtain ⟨hr, hc⟩ := simultaneous_sides X b h A hA hB
  exact observed_score_common _ _ hr hc w k

theorem sort_replicate_real (n : ℕ) (x : ℝ) :
    (Multiset.replicate n x).sort (fun a b => a ≥ b) = List.replicate n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.sort_cons, ih]
    · rfl
    · intro y hy
      have hxy : y = x := Multiset.eq_of_mem_replicate hy
      simp [hxy]

theorem unit_weight_score {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) (k : ℕ) :
    weightedScoreSq k (fun _ : I => (1 : ℝ)) =
      1 - ((min k (Fintype.card I) : ℕ) : ℝ) / Fintype.card I := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hI)
  simp [weightedScoreSq, spectrumScoreSq, weightedSpectrum, sort_replicate_real, hn]

theorem bootstrap_persistence {I L K : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    (X : I → L → K) (b : ℕ) (h : Separated X b) (counts : I → ℕ)
    (A B : Finset L) (hA : b ≤ A.card) (hAc : b ≤ Aᶜ.card)
    (hB : b ≤ B.card) (hBc : b ≤ Bᶜ.card) (k : ℕ) :
    scoreSq k (observedMatrix (sideRows X A) (sideRows X Aᶜ) (fun i => counts i)) =
    scoreSq k (observedMatrix (sideRows X B) (sideRows X Bᶜ) (fun i => counts i)) := by
  rw [simultaneous_weighted_scores X b h _ k A hA hAc,
    simultaneous_weighted_scores X b h _ k B hB hBc]

end
end SplitCollapse
