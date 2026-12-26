import QuintetRank.Defs

namespace QuintetRank

set_option maxRecDepth 10000

/-- This is a finite, kernel-reducible rational calculation of the model.
It checks the whole selected minor, not merely the determinants of an assumed
table. No `native_decide`, custom axiom, or imported certificate is used. -/
theorem model_minor_eq_certificate :
    reducedFlatQ.submatrix selectedRow selectedCol = Matrix.blockDiagonal certificateBlocks := by
  decide +kernel

theorem selected_rows_bijective : Function.Bijective selectedRow := by
  decide

theorem selected_columns_injective : Function.Injective selectedCol := by
  decide

theorem certificate_zero_det :
    certificateZero.det = (160296856817 : ℚ) / 7038197350156940083200 := by
  have h1 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h2 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h3 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  norm_num [certificateZero, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.submatrix, Fin.sum_univ_succ, h1, h2, h3]

theorem certificate_one_det :
    certificateOne.det = (27403040569 : ℚ) / 11119547447836518824017920000 := by
  have h1 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h2 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h3 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  norm_num [certificateOne, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.submatrix, Fin.sum_univ_succ, h1, h2, h3]

theorem certificate_blocks_det_ne_zero (h : Fin 4) :
    (certificateBlocks h).det ≠ 0 := by
  by_cases hh : h = 0
  · simp [certificateBlocks, hh, certificate_zero_det]
  · simp [certificateBlocks, hh, certificate_one_det]

theorem model_minor_det_ne_zero :
    (reducedFlatQ.submatrix selectedRow selectedCol).det ≠ 0 := by
  rw [model_minor_eq_certificate, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun h _ => certificate_blocks_det_ne_zero h)

theorem real_model_minor_det_ne_zero :
    (reducedFlat.submatrix selectedRow selectedCol).det ≠ 0 := by
  have hcast :
      ((reducedFlatQ.submatrix selectedRow selectedCol).det : ℝ) ≠ 0 := by
    exact_mod_cast model_minor_det_ne_zero
  simpa only [Rat.cast_det, reducedFlat, Matrix.submatrix_map] using hcast

theorem reduced_flat_rank_sixteen : reducedFlat.rank = 16 := by
  have hminor := Matrix.rank_of_det_ne_zero real_model_minor_det_ne_zero
  have hle := Matrix.rank_submatrix_le reducedFlat selectedRow selectedCol
  have hupper := Matrix.rank_le_card_height reducedFlat
  norm_num [BlockIndex, Pair, Charge] at hminor hupper
  omega

theorem reduced_flat_not_rank_ten : ¬ reducedFlat.rank ≤ 10 := by
  rw [reduced_flat_rank_sixteen]
  omega

end QuintetRank
