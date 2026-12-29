module

public import LogDetBound.Rigidity
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem factor_positive {A : Mat ι} (h : A.PosSemidef) :
    ∃ C : Mat ι, A = Cᴴ * C := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem whiten {A : Mat ι} (h : A.PosDef) :
    ∃ U : Mat ι, U * A * Uᴴ = 1 ∧ IsUnit U := by
  obtain ⟨C,hc⟩ := factor_positive h.posSemidef
  have hu : IsUnit C := (IsUnit.mul_iff.mp (hc ▸ h.isUnit : IsUnit (Cᴴ * C))).2
  have hv := (Matrix.isUnit_conjTranspose _).mpr hu
  have h1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hv)
  refine ⟨(Cᴴ)⁻¹,?_, Matrix.isUnit_nonsing_inv_iff.mpr hv⟩
  rw [hc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose h1

theorem determinant_order {A B : Mat ι} (ha : A.PosDef) (h : (B - A).PosSemidef) :
    A.det ≤ B.det ∧ (A.det = B.det → A = B) := by
  obtain ⟨U,hu,hv⟩ := whiten ha
  have hK : (U * B * Uᴴ - 1).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul,hu] using h.mul_mul_conjTranspose_same U
  have hx (X : Mat ι) : (U * X * Uᴴ).det * A.det = X.det := by
    have he := congrArg Matrix.det hu
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at he
    rw [Matrix.det_mul,Matrix.det_mul]
    calc
      _ = (U.det * A.det * Uᴴ.det) * X.det := by ring
      _ = _ := by rw [he,one_mul]
  obtain ⟨hn,he⟩ := unit_rigidity hK
  constructor
  · simpa only [one_mul,hx] using mul_le_mul_of_nonneg_right hn ha.det_pos.le
  intro hd
  have hb : (U * B * Uᴴ).det = 1 := by
    apply mul_right_cancel₀ ha.det_pos.ne'
    rw [one_mul,hx,hd]
  apply hv.mul_left_cancel
  apply ((Matrix.isUnit_conjTranspose U).mpr hv).mul_right_cancel
  exact hu.trans (he hb).symm

theorem inverse_order {A B : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (h : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  let _ := ha.isUnit.invertible
  let _ := hb.isUnit.invertible
  let _ := ha.inv.isUnit.invertible
  have h₁ : (fromBlocks B (1 : Mat ι) 1ᴴ A⁻¹).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₂₂ B 1 ha.inv).mpr
    simpa only [Matrix.inv_inv_of_invertible,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one] using h
  simpa only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
    (Matrix.PosDef.fromBlocks₁₁ 1 A⁻¹ hb).mp h₁

theorem shift_identity {A : Mat ι} (ha : A.PosDef) (C : Mat ι) (t : ℝ) :
    (A + t • (Cᴴ * C)).det = A.det * (1 + t • (C * A⁻¹ * Cᴴ)).det := by
  have hu := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit)
  rw [Matrix.mul_assoc C A⁻¹ Cᴴ, ← Matrix.mul_smul C t, Matrix.det_one_add_mul_comm C,
    Matrix.smul_mul, Matrix.mul_assoc A⁻¹, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, ← Matrix.mul_assoc A A⁻¹, hu, Matrix.one_mul]

theorem add_ratio {A B U : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (hab : (B - A).PosSemidef) (hu : U.PosSemidef) :
    A.det * (B + U).det ≤ B.det * (A + U).det := by
  obtain ⟨C,hc⟩ := factor_positive hu
  have hs : (1 + C * B⁻¹ * Cᴴ).PosDef :=
    PosDef.one.add_posSemidef (hb.inv.posSemidef.mul_mul_conjTranspose_same C)
  have hdiff : ((1 + C * A⁻¹ * Cᴴ) - (1 + C * B⁻¹ * Cᴴ)).PosSemidef := by
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (inverse_order ha hb hab).mul_mul_conjTranspose_same C
  have hd := (determinant_order hs hdiff).1
  have he := shift_identity ha C 1
  have he' := shift_identity hb C 1
  simp only [one_smul,← hc] at he he'
  rw [he,he',← mul_assoc,← mul_assoc,mul_comm B.det A.det]
  exact mul_le_mul_of_nonneg_left hd (mul_pos ha.det_pos hb.det_pos).le

omit [Fintype ι] in
theorem chord_product (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (s : Finset ι) :
    (∏ i ∈ s, (1 + t * x i)) ≤ 1 + t * ((∏ i ∈ s, (1 + x i)) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hn ih =>
    rw [Finset.prod_insert hn,Finset.prod_insert hn]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by have := hx a; positivity))
    have hp : 1 ≤ ∏ i ∈ s, (1 + x i) :=
      Finset.one_le_prod₀ fun i _ => by linarith [hx i]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (hx a) ht) (sub_nonneg.mpr ht'))
      (sub_nonneg.mpr hp)
    linarith only [h]

theorem eigen_shift {A : Mat ι} (h : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ∏ i, (1 + t * h.eigenvalues i) := by
  have hs := h.spectral_theorem
  conv_lhs => rw [hs]
  rw [← map_smul,← map_one (Unitary.conjStarAlgAut ℝ (Mat ι) h.eigenvectorUnitary),← map_add,
    Unitary.conjStarAlgAut_apply, Matrix.det_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have he : (1 : Mat ι) + t • diagonal (RCLike.ofReal ∘ h.eigenvalues) =
      diagonal (fun i => 1 + t * h.eigenvalues i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [he,Matrix.det_diagonal]

theorem determinant_chord {A B : Mat ι} (ha : A.PosDef) (h : (B - A).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (A + t • (B - A)).det ≤ (1 - t) * A.det + t * B.det := by
  obtain ⟨C,hc⟩ := factor_positive h
  have hk := ha.inv.posSemidef.mul_mul_conjTranspose_same C
  have he (s : ℝ) : (A + s • (B - A)).det = A.det *
      ∏ i, (1 + s * hk.1.eigenvalues i) := by
    rw [hc,shift_identity ha,eigen_shift hk.1]
  rw [he]
  have hh := he 1
  rw [one_smul,add_sub_cancel] at hh
  simp only [one_mul] at hh
  rw [hh]
  have hl := mul_le_mul_of_nonneg_left
    (chord_product _ hk.eigenvalues_nonneg t ht ht' Finset.univ) ha.det_pos.le
  linarith only [hl]

theorem determinant_blend {A B U : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (hab : (B - A).PosSemidef) (hu : U.PosSemidef) (t : ℝ) (ht : 0 < t) :
    A.det * (t • B + U).det ≤ B.det * (t • A + U).det := by
  have h : (t • B - t • A).PosSemidef := by
    rw [← smul_sub]
    exact hab.smul ht.le
  have hx := add_ratio (ha.smul ht) (hb.smul ht) h hu
  rw [Matrix.det_smul,Matrix.det_smul,mul_assoc,mul_assoc] at hx
  exact (mul_le_mul_iff_right₀ (pow_pos ht _)).mp hx

end

end LogDetBound
