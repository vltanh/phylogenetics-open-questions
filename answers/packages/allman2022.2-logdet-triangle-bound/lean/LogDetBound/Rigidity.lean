module

public import LogDetBound.Main
public import LogDetBound.Routes

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem symmetric_positive (A : Mat ι) (ha : Aᵀ = A)
    (h : ∀ x, x ≠ 0 → 0 < bilinear A x x) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ha) ?_
  intro x hx
  rw [star_trivial]
  exact h x hx

theorem block_schur {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : Aᵀ = A)
    (h : ∀ x y, 0 ≤ blockForm A B (diagonal p) x y) :
    (A - B * (diagonal p)⁻¹ * Bᴴ).PosSemidef := by
  have hd : (diagonal p).PosDef := posDef_diagonal_iff.mpr hp
  let _ := hd.isUnit.invertible
  apply (Matrix.PosDef.fromBlocks₂₂ A B hd).mp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks (isHermitian_iff_isSymm.mpr ha) rfl hd.isHermitian
  intro z
  have hn := h (z ∘ Sum.inl) (z ∘ Sum.inr)
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr z).symm
  conv_rhs => rw [star_trivial, Matrix.fromBlocks_mulVec, hz]
  simpa only [blockForm, bilinear, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sumElim_dotProduct_sumElim, dotProduct_add,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.dotProduct_transpose_mulVec,
    two_mul, add_assoc, add_comm, add_left_comm] using hn

theorem block_equality {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (he : A = B * (diagonal p)⁻¹ * Bᴴ)
    (hstrict : ∀ x y, x + y ≠ 0 → 0 < blockForm A B (diagonal p) x y) :
    A = diagonal p := by
  let D := diagonal p
  have hd : D.PosDef := posDef_diagonal_iff.mpr hp
  have hinv := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hd.isUnit)
  have heq (x : ι → ℝ) : Bᵀ *ᵥ x = D *ᵥ x := by
    let y := D⁻¹ *ᵥ Bᵀ *ᵥ x
    have hy : D *ᵥ y = Bᵀ *ᵥ x := by
      unfold y
      rw [mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hA : A *ᵥ x = B *ᵥ y := by
      rw [he, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← mulVec_mulVec, ← mulVec_mulVec]
    have hz : blockForm A B D x (-y) = 0 := by
      simp only [blockForm, bilinear, hA, mulVec_neg, hy, dotProduct_neg,
        Matrix.dotProduct_transpose_mulVec]
      ring
    have hx : x + -y = 0 := by
      by_contra h
      exact (hstrict x _ h).ne' hz
    have hxy : x = y := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hx)
    exact hy.symm.trans (congrArg D.mulVec hxy.symm)
  have hb : Bᵀ = D := Matrix.ext_of_mulVec_single (fun _ => heq _)
  have hb' : B = D := by simpa [D] using congrArg Matrix.transpose hb
  change A = D
  rw [he, hb', Matrix.conjTranspose_eq_transpose_of_trivial,
    show Dᵀ = D by simp [D]]
  exact congrArg (fun X => X * D) hinv |>.trans (Matrix.one_mul D)

theorem strict_block_bound {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : Aᵀ = A)
    (hne : A ≠ diagonal p) (hb : B.det ≠ 0)
    (h : ∀ x y, 0 ≤ blockForm A B (diagonal p) x y)
    (hstrict : ∀ x y, x + y ≠ 0 → 0 < blockForm A B (diagonal p) x y) :
    B.det ^ 2 < A.det * (diagonal p).det := by
  obtain ⟨h₁,h₂⟩ := schur_rigidity hp hb (block_schur hp ha h)
  exact lt_of_le_of_ne h₁ (fun he => hne (block_equality hp (h₂ he) hstrict))

theorem strict_ceiling {A : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : A.PosDef)
    (hne : A ≠ diagonal p) (h : ∀ x, bilinear A x x ≤ bilinear (diagonal p) x x) :
    A.det < (diagonal p).det := by
  have hs : Aᵀ = A := isHermitian_iff_isSymm.mp ha.isHermitian
  have hq (x y : ι → ℝ) : bilinear A (x + y) (x + y) ≤ blockForm A A (diagonal p) x y := by
    have he := quadratic_expand _ hs x y 1
    rw [one_smul] at he
    unfold blockForm
    linarith only [he,h y]
  have ht (x y : ι → ℝ) (hz : x + y ≠ 0) : 0 < blockForm A A (diagonal p) x y := by
    apply lt_of_lt_of_le _ (hq x y)
    simpa only [star_trivial,bilinear] using ha.dotProduct_mulVec_pos hz
  have hn (x y : ι → ℝ) : 0 ≤ blockForm A A (diagonal p) x y := by
    by_cases hz : x + y = 0
    · apply le_trans _ (hq x y)
      simp [hz,bilinear]
    exact (ht x y hz).le
  have hb := strict_block_bound hp hs hne ha.det_pos.ne' hn ht
  rw [pow_two] at hb
  exact (mul_lt_mul_iff_right₀ ha.det_pos).mp hb

theorem distance_interval [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (ha : 0 < A.det) (hb : 0 < B.det)
    (hc : A.det < (diagonal p).det) (ht : B.det^2 < A.det * (diagonal p).det) :
    0 < logDet p A ∧ logDet p A < 2 * logDet p B := by
  have hd : 0 < (diagonal p).det := (posDef_diagonal_iff.mpr hp).det_pos
  have hl := Real.log_lt_log (sq_pos_of_pos hb) ht
  rw [Real.log_pow, Real.log_mul ha.ne' hd.ne'] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold logDet
  rw [Real.log_div ha.ne' hd.ne', Real.log_div hb.ne' hd.ne']
  constructor
  · exact div_pos (neg_pos.mpr (sub_neg.mpr (Real.log_lt_log ha hc))) hk
  · rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hk).mpr (by linarith)

theorem normalize_interval [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (ha : 0 < logDet p A) (hb : logDet p A < 2 * logDet p B) :
    0 < normalizedSister p A B ∧ normalizedSister p A B < 1 / 2 := by
  have hd : 0 < logDet p A + 2 * logDet p B := by linarith
  unfold normalizedSister
  exact ⟨div_pos ha hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

end

end LogDetBound
