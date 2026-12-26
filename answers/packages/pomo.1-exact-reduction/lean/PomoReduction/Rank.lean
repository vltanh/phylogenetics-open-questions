import PomoReduction.Sampling

namespace PomoReduction

open Finset Matrix

theorem scaled_vandermonde_det {m : ℕ} (x : Fin m → ℝ) (a : ℕ) :
    (scaledVandermonde x a).det =
      (∏ i, x i * (1 - x i) ^ a) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [scaledVandermonde, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_projVandermonde]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  ring

lemma scaled_vandermonde_nonsingular {m : ℕ} (x : Fin m → ℝ) (a : ℕ)
    (h0 : ∀ i, x i ≠ 0) (h1 : ∀ i, 1 - x i ≠ 0)
    (hinj : Function.Injective x) : (scaledVandermonde x a).det ≠ 0 := by
  rw [scaled_vandermonde_det]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact mul_ne_zero (h0 i) (pow_ne_zero a (h1 i))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_Ioi.mp hj).ne' (hinj h))

lemma selected_kernel_eq {r s m : ℕ} (hmr : m ≤ r) (hms : m ≤ s) :
    (edgeKernel r s).submatrix (Fin.castLE hmr) (Fin.castLE hms) =
      scaledVandermonde (fun i => grid r (Fin.castLE hmr i)) (s - m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, edgeKernel, scaledVandermonde,
    Matrix.diagonal_mul, Matrix.projVandermonde_apply]
  have hpow : (Fin.castLE hms j).rev.val + 1 =
      s - m + 1 + j.rev.val := by
    simp only [Fin.val_rev, Fin.val_castLE]
    have hj := j.isLt
    omega
  rw [hpow]
  simp only [Fin.val_castLE, pow_add, pow_one]
  ring

lemma selected_matrix_blocks {q r s m : ℕ} (hmr : m ≤ r) (hms : m ≤ s) :
    selectedMatrix q r s m hmr hms =
      Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0
        ((pureBlock q r s).submatrix (Prod.map (Fin.castLE hmr) id) id)
        (Matrix.blockDiagonal (fun _ : AllelePair q =>
          scaledVandermonde (fun i => grid r (Fin.castLE hmr i)) (s - m + 1))) := by
  have hcore := selected_kernel_eq hmr hms
  ext i j
  rcases i with a | ⟨i, e⟩ <;> rcases j with b | ⟨j, f⟩
  · rfl
  · rfl
  · rfl
  · by_cases he : e = f
    · subst f
      simpa [selectedMatrix, samplingMatrix, indexEmbed,
        Matrix.blockDiagonal_apply] using congrFun (congrFun hcore i) j
    · simp [selectedMatrix, samplingMatrix, indexEmbed,
        Matrix.blockDiagonal_apply, he]

theorem selected_matrix_det {q r s m : ℕ} (hmr : m ≤ r) (hms : m ≤ s) :
    (selectedMatrix q r s m hmr hms).det =
      ((∏ i : Fin m, grid r (Fin.castLE hmr i) *
          (1 - grid r (Fin.castLE hmr i)) ^ (s - m + 1)) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (grid r (Fin.castLE hmr j) - grid r (Fin.castLE hmr i))) ^
        (q.choose 2) := by
  rw [selected_matrix_blocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, Matrix.det_blockDiagonal]
  simp [scaled_vandermonde_det, card_pairs]

theorem selected_matrix_nonsingular {q r s m : ℕ}
    (hmr : m ≤ r) (hms : m ≤ s) :
    (selectedMatrix q r s m hmr hms).det ≠ 0 := by
  rw [selected_matrix_blocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, Matrix.det_blockDiagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  apply scaled_vandermonde_nonsingular
  · intro i
    exact (grid_pos r _).ne'
  · intro i
    exact (sub_pos.mpr (grid_lt_one r _)).ne'
  · intro i j h
    have hij := grid_injective r h
    exact Fin.ext (congrArg (fun x : Fin r => x.val) hij)

theorem selected_matrix_det_pos {q r s m : ℕ}
    (hmr : m ≤ r) (hms : m ≤ s) :
    0 < (selectedMatrix q r s m hmr hms).det := by
  rw [selected_matrix_det]
  apply pow_pos
  apply mul_pos
  · apply Finset.prod_pos
    intro i hi
    exact mul_pos (grid_pos r _) (pow_pos (sub_pos.mpr (grid_lt_one r _)) _)
  · apply Finset.prod_pos
    intro i hi
    apply Finset.prod_pos
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hij' : Fin.castLE hmr i < Fin.castLE hmr j := hij
    exact sub_pos.mpr (grid_strictMono r hij')

/-- Full rectangular rank. In standard parameters `N = r+1`, `k = s+1`,
this is `q + choose q 2 * min (N-1) (k-1)`. -/
theorem sampling_rank (q r s : ℕ) :
    (samplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  apply le_antisymm
  · rcases le_total r s with hrs | hsr
    · simpa [Nat.min_eq_left hrs, card_states, card_pairs] using
        (samplingMatrix q r s).rank_le_card_height
    · simpa [Nat.min_eq_right hsr, card_states, card_pairs] using
        (samplingMatrix q r s).rank_le_card_width
  · have hminor := Matrix.rank_of_det_ne_zero
      (selected_matrix_nonsingular (q := q) (Nat.min_le_left r s) (Nat.min_le_right r s))
    have hle := Matrix.rank_submatrix_le (samplingMatrix q r s)
      (indexEmbed (q := q) (Nat.min_le_left r s))
      (indexEmbed (q := q) (Nat.min_le_right r s))
    change (selectedMatrix q r s (min r s)
      (Nat.min_le_left r s) (Nat.min_le_right r s)).rank ≤ _ at hle
    rw [hminor, card_states] at hle
    exact hle

theorem full_row_rank (q r s : ℕ) (hrs : r ≤ s) :
    (samplingMatrix q r s).rank = Fintype.card (State q r) := by
  rw [sampling_rank, Nat.min_eq_left hrs, card_states]

theorem insufficient_samples (q r s : ℕ) (hq : 2 ≤ q) (hsr : s < r) :
    (samplingMatrix q r s).rank < Fintype.card (State q r) := by
  rw [sampling_rank, Nat.min_eq_right hsr.le, card_states]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hsr (Nat.choose_pos hq)) q

theorem full_rank_iff (q r s : ℕ) (hq : 2 ≤ q) :
    (samplingMatrix q r s).rank = Fintype.card (State q r) ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hn
    have hs := insufficient_samples q r s hq (Nat.lt_of_not_ge hn)
    omega
  · exact full_row_rank q r s

theorem square_sampling_nonsingular (q r : ℕ) :
    (samplingMatrix q r r).det ≠ 0 := by
  have h := selected_matrix_nonsingular (q := q) (r := r) (s := r)
    (m := r) le_rfl le_rfl
  have same : selectedMatrix q r r r le_rfl le_rfl = samplingMatrix q r r := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [same] at h
  exact h

end PomoReduction
