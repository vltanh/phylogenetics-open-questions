module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators

namespace DecoderFibres

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def synth (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E :=
  ∑ i, (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (v i)

omit [FiniteDimensional ℝ E] in
theorem synth_apply (v : ι → E) (a : ι → ℝ) : synth v a = ∑ i, a i • v i := by
  simp [synth, LinearMap.sum_apply]

/-- Equality of all inner products extends to an orthogonal map on the whole
space, including when the listed vectors span a proper subspace. -/
theorem gram_rigidity (v w : ι → E) :
    Matrix.gram ℝ v = Matrix.gram ℝ w ↔ ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i := by
  classical
  constructor
  · intro gram
    let A := synth v
    let B := synth w
    have norms (a : ι → ℝ) : ‖A a‖ = ‖B a‖ := by
      have e := Matrix.star_dotProduct_gram_mulVec v a a
      rw [gram,Matrix.star_dotProduct_gram_mulVec,real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at e
      change ‖synth v a‖ = ‖synth w a‖
      simp only [synth_apply]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e.symm
    obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    have section_eq (y : LinearMap.range A) : A (S y) = y.val :=
      congrArg Subtype.val (LinearMap.congr_fun hS y)
    let L : LinearMap.range A →ₗᵢ[ℝ] E := {
      toLinearMap := B.comp S
      norm_map' := fun y => by
        change ‖B (S y)‖ = ‖y.val‖
        rw [← norms,section_eq] }
    have on (a : ι → ℝ) : L (A.rangeRestrict a) = B a := by
      have hzero : A (S (A.rangeRestrict a) - a) = 0 := by rw [map_sub,section_eq]; simp
      have bn := norms (S (A.rangeRestrict a) - a)
      rw [hzero,norm_zero,eq_comm,norm_eq_zero,map_sub,sub_eq_zero] at bn
      exact bn
    let U := LinearIsometryEquiv.ofSurjective L.extend
      (LinearMap.injective_iff_surjective.mp L.extend.injective)
    refine ⟨U,fun i => ?_⟩
    let a : ι → ℝ := Pi.single i 1
    have av : A a = v i := by simp [A,a,synth_apply,Pi.single_apply,ite_smul]
    have aw : B a = w i := by simp [B,a,synth_apply,Pi.single_apply,ite_smul]
    rw [← av,← aw]
    change L.extend (A.rangeRestrict a).val = _
    rw [L.extend_apply,on]
  · rintro ⟨U,hu⟩
    ext i j
    rw [Matrix.gram_apply,Matrix.gram_apply,← hu,← hu,U.inner_map_map]

def lorentz (s t : ℝ) (v w : E) := s*t - inner ℝ v w

noncomputable def centered (G : Matrix ι ι ℝ) (o : ι) : Matrix ι ι ℝ :=
  fun i j => G i o * G j o - G i j

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Anchored hyperboloid coordinates give an ordinary Euclidean Gramian. -/
theorem centered_eq_gram (t : ι → ℝ) (v : ι → E) (o : ι) (ho : t o = 1) (vo : v o = 0) :
    centered (fun i j => lorentz (t i) (t j) (v i) (v j)) o = Matrix.gram ℝ v := by
  ext i j
  simp [centered,lorentz,ho,vo,Matrix.gram_apply]

theorem anchored_rigidity (t s : ι → ℝ) (v w : ι → E) (o : ι)
    (ho : t o = 1) (hs : s o = 1) (vo : v o = 0) (wo : w o = 0) :
    (∀ i j, lorentz (t i) (t j) (v i) (v j) = lorentz (s i) (s j) (w i) (w j)) ↔
      t = s ∧ ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i := by
  constructor
  · intro h
    have ts : t = s := funext fun i => by simpa [lorentz,ho,hs,vo,wo] using h i o
    refine ⟨ts,(gram_rigidity v w).mp ?_⟩
    ext i j
    have hij := h i j
    rw [ts] at hij
    simpa [lorentz,Matrix.gram_apply] using hij
  · rintro ⟨rfl,U,hU⟩ i j
    simp [lorentz,← hU,U.inner_map_map]

/-- An integer logarithmic halfspace is exactly a monomial comparison. -/
theorem monomial_comparison (a b : ι → ℕ) (x : ι → ℝ) (positive : ∀ i, 0 < x i) :
    (∑ i, (a i : ℝ) * Real.log (x i)) ≤ ∑ i, (b i : ℝ) * Real.log (x i) ↔
      ∏ i, x i ^ a i ≤ ∏ i, x i ^ b i := by
  rw [← Real.log_le_log_iff (Finset.prod_pos (fun i _ => pow_pos (positive i) _))
    (Finset.prod_pos (fun i _ => pow_pos (positive i) _))]
  simp only [Real.log_prod (fun i _ => pow_ne_zero _ (positive i).ne'), Real.log_pow]

end DecoderFibres
