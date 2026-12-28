module

public import LogDetBound.MatrixBound
public import LogDetBound.LogDefs

@[expose] public section
namespace LogDetBound

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem replicated_det_pos {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) : 0 < A.det := by
  have hd : 0 < (Matrix.diagonal p).det :=
    (Matrix.posDef_diagonal_iff.mpr hp).det_pos
  have hh := replicated_determinant_bound hp hB.ne' h
  exact pos_of_mul_pos_left (lt_of_lt_of_le (sq_pos_of_pos hB) hh) hd.le

/-- The triangle bound for a replicable sister pair. -/
theorem replicated_logDet_bound {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) :
    logDet p A ≤ 2 * logDet p B := by
  have hd : 0 < (Matrix.diagonal p).det :=
    (Matrix.posDef_diagonal_iff.mpr hp).det_pos
  have ha := replicated_det_pos hp hB h
  have hb := replicated_determinant_bound hp hB.ne' h
  have hl := Real.log_le_log (sq_pos_of_pos hB) hb
  rw [Real.log_pow, Real.log_mul ha.ne' hd.ne'] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold logDet
  rw [Real.log_div ha.ne' hd.ne', Real.log_div hB.ne' hd.ne']
  apply (div_le_iff₀ hc).mpr
  field_simp
  linarith

/-- The dashed extension beyond one half is impossible in the finite-law class. -/
theorem normalized_sister_le_half {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p))
    (hden : 0 < logDet p A + 2 * logDet p B) :
    normalizedSister p A B ≤ 1 / 2 := by
  unfold normalizedSister
  apply (div_le_iff₀ hden).mpr
  have hh := replicated_logDet_bound hp hB h
  linarith

/-- An exact compatibility obstruction. -/
theorem beyond_half_not_replicable {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (hden : 0 < logDet p A + 2 * logDet p B)
    (hlarge : 1 / 2 < normalizedSister p A B) :
    ¬Replicable A B (Matrix.diagonal p) := by
  intro h
  exact (not_lt_of_ge (normalized_sister_le_half hp hB h hden)) hlarge

end
end LogDetBound
