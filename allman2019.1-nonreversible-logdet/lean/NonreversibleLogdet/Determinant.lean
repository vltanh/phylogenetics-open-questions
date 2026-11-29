import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-! Determinant comparison for positive definite matrices. This is the
standard matrix lemma used in the log-det application, not a novelty claim. -/

open Matrix
open scoped BigOperators

namespace NonreversibleLogdet

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_one_add_eq_prod {C : Matrix n n ℝ} (hC : C.IsHermitian) :
    (1 + C).det = ∏ i, (1 + hC.eigenvalues i) := by
  let U := hC.eigenvectorUnitary
  have hs : C = Unitary.conjStarAlgAut ℝ _ U (diagonal hC.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hC.spectral_theorem
  conv_lhs => rw [hs]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ U), ← map_add]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, det_mul, det_conjTranspose]
  have hu : (U : Matrix n n ℝ).det * star (U : Matrix n n ℝ).det = 1 := by
    rw [← det_conjTranspose, ← det_mul]
    simpa only [Unitary.coe_star, star_eq_conjTranspose, det_one] using
      congrArg Matrix.det (Unitary.coe_mul_star_self U)
  have hd : (1 + diagonal hC.eigenvalues).det = ∏ i, (1 + hC.eigenvalues i) := by
    rw [← diagonal_one, diagonal_add, det_diagonal]
    rfl
  rw [hd]
  calc
    _ = ((U : Matrix n n ℝ).det * star (U : Matrix n n ℝ).det) *
        ∏ i, (1 + hC.eigenvalues i) := by ring
    _ = _ := by rw [hu, one_mul]

theorem one_lt_det_one_add {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (hne : C ≠ 0) : 1 < (1 + C).det := by
  rw [det_one_add_eq_prod hC.isHermitian]
  have hex : ∃ i, 0 < hC.isHermitian.eigenvalues i := by
    by_contra h
    push_neg at h
    apply hne
    apply hC.isHermitian.eigenvalues_eq_zero_iff.mp
    funext i
    exact le_antisymm (h i) (hC.eigenvalues_nonneg i)
  obtain ⟨i, hi⟩ := hex
  simpa using Finset.prod_lt_prod₀
    (s := (Finset.univ : Finset n)) (f := fun _ => (1 : ℝ))
    (g := fun i => 1 + hC.isHermitian.eigenvalues i)
    (fun _ _ => zero_lt_one)
    (fun j _ => by linarith [hC.eigenvalues_nonneg j])
    ⟨i, Finset.mem_univ i, by linarith⟩

theorem det_lt_of_posDef_sub_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) (hne : B ≠ A) :
    A.det < B.det := by
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  let R : Matrix n n ℝ := D * Uᴴ
  have hDstar : Dᴴ = D := by simp [D]
  have hDsquare : D * D = diagonal hA.isHermitian.eigenvalues := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  have hRfac : A = Rᴴ * R := by
    dsimp only [R]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hDstar]
    rw [mul_assoc, ← mul_assoc D D, hDsquare]
    simpa only [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq, star_eq_conjTranspose, mul_assoc] using
      hA.isHermitian.spectral_theorem
  have hRdet : R.det ≠ 0 := by
    have h := hA.det_pos
    rw [hRfac, det_mul, det_conjTranspose] at h
    simpa only [star_trivial, mul_self_pos] using h
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det R).mpr
    (isUnit_iff_ne_zero.mpr hRdet)
  have hfac : A = star (u : Matrix n n ℝ) * (u : Matrix n n ℝ) := by
    simpa only [hu, star_eq_conjTranspose] using hRfac
  let S : Matrix n n ℝ := ↑(u⁻¹)
  have hnorm : star S * A * S = 1 := by
    dsimp [S]
    rw [hfac]
    simp only [← mul_assoc, ← star_mul, ← Units.val_mul, Units.mul_inv, Units.val_one,
      star_one, one_mul]
    simp
  let C := star S * (B - A) * S
  have hC : C.PosSemidef := hBA.conjTranspose_mul_mul_same S
  have hCne : C ≠ 0 := by
    intro hzero
    have hz := congrArg (fun X : Matrix n n ℝ =>
      star (u : Matrix n n ℝ) * X * (u : Matrix n n ℝ)) hzero
    dsimp [C, S] at hz
    simp only [mul_zero, zero_mul] at hz
    have hcancel : star (u : Matrix n n ℝ) *
        (star (↑(u⁻¹) : Matrix n n ℝ) * (B - A) *
          (↑(u⁻¹) : Matrix n n ℝ)) * (↑u : Matrix n n ℝ) = B - A := by
      simp only [← mul_assoc, ← star_mul, Units.inv_mul, star_one, one_mul]
      simp
    rw [hcancel] at hz
    exact hne (sub_eq_zero.mp hz)
  have hid : star S * B * S = 1 + C := by
    dsimp [C]
    rw [mul_sub, sub_mul, hnorm]
    abel
  have hdetA : (star S).det * A.det * S.det = 1 := by
    simpa only [det_mul, det_one] using congrArg Matrix.det hnorm
  have hdetB : (star S).det * B.det * S.det = (1 + C).det := by
    simpa only [det_mul] using congrArg Matrix.det hid
  have hspos : 0 < S.det * S.det := by
    have hsne : S.det ≠ 0 := by
      intro h
      simp [h] at hdetA
    exact mul_self_pos.mpr hsne
  have hlt := one_lt_det_one_add hC hCne
  rw [← hdetB, ← hdetA] at hlt
  simp only [star_eq_conjTranspose, det_conjTranspose, star_trivial] at hlt
  nlinarith

end NonreversibleLogdet
