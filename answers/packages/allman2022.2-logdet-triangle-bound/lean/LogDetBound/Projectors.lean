module

public import LogDetBound.BasisDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mean_norm : unitVector ι ⬝ᵥ unitVector ι = (Fintype.card ι : ℝ) := by
  simp [unitVector,dotProduct]

theorem contrast_norm (i j : ι) (h : i ≠ j) : contrast i j ⬝ᵥ contrast i j = 2 := by
  simp [contrast,dotProduct_sub,h,Ne.symm h]
  norm_num

theorem contrast_zero (i j : ι) : unitVector ι ⬝ᵥ contrast i j = 0 := by
  simp [contrast,unitVector,dotProduct_sub]

theorem projector_rank (v : ι → ℝ) (c : ℝ) (h : c*(v ⬝ᵥ v) = 1) :
    (c • vecMulVec v v) * (c • vecMulVec v v) = c • vecMulVec v v ∧
    (c • vecMulVec v v).trace = 1 ∧
    ∀ t : ℝ, (1 + t • (c • vecMulVec v v)).det = 1+t := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,smul_eq_mul]
    linear_combination (v i * v j) * h
  · rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
    exact h
  intro t
  have he : t • (c • vecMulVec v v) =
      replicateCol Unit ((t*c) • v) * replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply,vecMulVec_apply]
    ring
  rw [he,det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    smul_eq_mul, mul_assoc,h,mul_one]

theorem mean_projector [Nonempty ι] :
    meanProj ι * meanProj ι = meanProj ι ∧ (meanProj ι).trace = 1 ∧
    ∀ t : ℝ, (1 + t • meanProj ι).det = 1+t := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact projector_rank (unitVector ι) (Fintype.card ι : ℝ)⁻¹
    (by rw [mean_norm,inv_mul_cancel₀ hp.ne'])

theorem fast_projector (i j : ι) (h : i ≠ j) :
    fastProj i j * fastProj i j = fastProj i j ∧ (fastProj i j).trace = 1 ∧
    ∀ t : ℝ, (1 + t • fastProj i j).det = 1+t :=
  projector_rank (contrast i j) (1/2) (by rw [contrast_norm i j h];norm_num)

theorem orthogonal_pair (i j : ι) :
    meanProj ι * fastProj i j = 0 ∧ fastProj i j * meanProj ι = 0 := by
  have h := contrast_zero i j
  have h' := (dotProduct_comm _ _).trans h
  simp only [meanProj,fastProj,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
    h,h',zero_smul,vecMulVec_zero,smul_zero,and_self]

theorem kernel_det (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (x y : ℝ) (hy : 0 < y) : (kernel i j x y).det = x * y ^ m := by
  have : Nonempty ι := ⟨i⟩
  have he : kernel i j x y =
      y • ((1 + (1/y-1) • meanProj ι) * (1 + (x/y-1) • fastProj i j)) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,(orthogonal_pair i j).1,smul_zero,smul_zero,add_zero]
    unfold kernel slowProj
    ext a b
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [he,Matrix.det_smul,Matrix.det_mul,(mean_projector (ι := ι)).2.2,
    (fast_projector i j h).2.2,hk,pow_add]
  field_simp
  ring

theorem kernel_sum (i j : ι) : kernel i j 1 1 = 1 := by
  rw [kernel,slowProj,one_smul,one_smul]
  abel

theorem generator_action (i j : ι) (h : i ≠ j) (e : ℝ) :
    generator i j e * meanProj ι = 0 ∧
    generator i j e * fastProj i j = (-1 : ℝ) • fastProj i j ∧
    generator i j e * slowProj i j = (-e) • slowProj i j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨h₁,h₂⟩ := orthogonal_pair i j
  have hj := (mean_projector (ι := ι)).1
  have hr := (fast_projector i j h).1
  have hx : generator i j e * meanProj ι = 0 := by
    simp only [generator,slowProj,Matrix.sub_mul,Matrix.neg_mul,Matrix.smul_mul,
      Matrix.one_mul,hj,h₂,sub_self,neg_zero,smul_zero]
  have hy : generator i j e * fastProj i j = (-1 : ℝ) • fastProj i j := by
    simp only [generator,slowProj,Matrix.sub_mul,Matrix.neg_mul,Matrix.smul_mul,
      Matrix.one_mul,hr,h₁,sub_zero,sub_self,smul_zero,neg_smul,one_smul]
  refine ⟨hx,hy,?_⟩
  conv_lhs => rhs; rw [slowProj]
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,hx,hy,neg_smul,one_smul,
    sub_zero,generator,neg_smul]
  abel

theorem generator_trace (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) : (generator i j e).trace = -scale m e := by
  have : Nonempty ι := ⟨i⟩
  rw [generator,slowProj,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,hk,(mean_projector (ι := ι)).2.1,
    (fast_projector i j h).2.1,smul_eq_mul]
  unfold scale
  push_cast
  ring

theorem generator_row (i j : ι) (e : ℝ) :
    generator i j e *ᵥ unitVector ι = 0 := by
  have hp : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hm : meanProj ι *ᵥ unitVector ι = unitVector ι := by
    rw [meanProj,smul_mulVec,vecMulVec_mulVec,mean_norm]
    ext k
    simp [unitVector,hp.ne']
  have hf : fastProj i j *ᵥ unitVector ι = 0 := by
    rw [fastProj,smul_mulVec,vecMulVec_mulVec,dotProduct_comm,contrast_zero]
    simp
  simp [generator,slowProj,sub_mulVec,neg_mulVec,smul_mulVec,hm,hf]

theorem generator_symmetry (i j : ι) (e : ℝ) : (generator i j e)ᵀ = generator i j e := by
  simp [generator,slowProj,fastProj,meanProj]

theorem generator_positive (i j : ι) (h : i ≠ j) (e : ℝ) (he : 0 < e) (he' : e ≤ 1)
    (a b : ι) (hab : a ≠ b) : 0 < generator i j e a b := by
  have : Nonempty ι := ⟨i⟩
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : 0 < meanProj ι a b := by
    simp only [meanProj,Matrix.smul_apply,vecMulVec_apply,unitVector,smul_eq_mul]
    positivity
  have hf : fastProj i j a b ≤ 0 := by
    simp only [fastProj,Matrix.smul_apply,vecMulVec_apply,contrast,Pi.sub_apply,
      Pi.single_apply,smul_eq_mul]
    split_ifs <;> first | (exfalso;grind) | norm_num
  simp only [generator,slowProj,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,hab,↓reduceIte]
  nlinarith only [mul_pos he hm,mul_nonneg (sub_nonneg.mpr he') (neg_nonneg.mpr hf)]

theorem rate_witness (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1) :
    ∃ R : Rate ι, R.π = uniform ι ∧ R.Q = (scale m e)⁻¹ • generator i j e ∧
      R.Q.trace = -1 ∧ (diagonal R.π * R.Q)ᵀ = diagonal R.π * R.Q := by
  have : Nonempty ι := ⟨i⟩
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : 0 < scale m e := by unfold scale;positivity
  let Q := (scale m e)⁻¹ • generator i j e
  have h₁ : Q *ᵥ unitVector ι = 0 := by
    simp only [Q,smul_mulVec,generator_row,smul_zero]
  have h₂ : Qᵀ = Q := by simp only [Q,transpose_smul,generator_symmetry]
  have h₃ : uniform ι ᵥ* Q = 0 := by
    rw [← mulVec_transpose,h₂,uniform,mulVec_smul,h₁,smul_zero]
  have ho (a b : ι) (hab : a ≠ b) : 0 < Q a b :=
    mul_pos (inv_pos.mpr hs) (generator_positive i j h e he he' a b hab)
  have hu (a : ι) : 0 < uniform ι a := mul_pos (inv_pos.mpr hp) one_pos
  have ht : ∑ a, uniform ι a = 1 := by simp [uniform,unitVector,hp.ne']
  refine ⟨⟨uniform ι,Q,hu,ht,ho,h₁,h₃⟩,rfl,rfl,?_,?_⟩
  · change Q.trace = -1
    unfold Q
    rw [Matrix.trace_smul,generator_trace m hk i j h,smul_eq_mul]
    field_simp
  change (diagonal (uniform ι) * Q)ᵀ = diagonal (uniform ι) * Q
  rw [transpose_mul,diagonal_transpose,h₂]
  ext a b
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul,uniform,unitVector,mul_comm]

end

end LogDetBound
