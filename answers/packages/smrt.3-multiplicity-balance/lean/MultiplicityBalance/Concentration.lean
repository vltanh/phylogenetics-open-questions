import MultiplicityBalance.Pooling
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false

noncomputable section

namespace MultiplicityBalance

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω L : Type*} [MeasurableSpace Ω] [Fintype L]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each X l is a whole-locus cross-minus-sister mismatch contrast.
No independence among sampled individuals or sites within that locus is used. -/
theorem locus_contrast_subgaussian (X : L → Ω → ℝ) (w : L → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ l, AEMeasurable (X l) μ)
    (hb : ∀ l, ∀ᵐ ω ∂μ, X l ω ∈ Set.Icc (-1 : ℝ) 1) :
    HasSubgaussianMGF
      (fun ω => ∑ l, w l * ((∫ x, X l x ∂μ) - X l ω))
      (∑ l, (⟨w l ^ 2, sq_nonneg (w l)⟩ : ℝ≥0)) μ := by
  classical
  have hunit (l : L) : HasSubgaussianMGF
      (fun ω => (∫ x, X l x ∂μ) - X l ω) (1 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (a := (-1 : ℝ)) (b := 1) (hm l) (hb l)
    have hc : ((‖(1 : ℝ) - -1‖₊ / 2)^2 : ℝ≥0) = 1 := by norm_num
    rw [hc] at h
    have heq : -(fun ω => X l ω - ∫ x, X l x ∂μ) =
        (fun ω => (∫ x, X l x ∂μ) - X l ω) := by
      funext ω
      change -(X l ω - ∫ x, X l x ∂μ) = (∫ x, X l x ∂μ) - X l ω
      ring
    rw [← heq]
    exact h.neg
  have hind : iIndepFun
      (fun l ω => w l * ((∫ x, X l x ∂μ) - X l ω)) μ := by
    simpa only [Function.comp_def] using
      hi.comp (fun l y => w l * ((∫ x, X l x ∂μ) - y)) (fun _ => by fun_prop)
  apply HasSubgaussianMGF.sum_of_iIndepFun hind
  intro l _
  have hl := (hunit l).const_mul (w l)
  let c : ℝ≥0 := NNReal.mk (w l ^ 2) (sq_nonneg (w l))
  change HasSubgaussianMGF _ c μ
  change HasSubgaussianMGF _ (c * (1 : ℝ≥0)) μ at hl
  rw [mul_one] at hl
  exact hl

theorem repaired_triple_error_bound (X : L → Ω → ℝ) (w : L → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ l, AEMeasurable (X l) μ)
    (hb : ∀ l, ∀ᵐ ω ∂μ, X l ω ∈ Set.Icc (-1 : ℝ) 1)
    {G : ℝ} (hG : 0 ≤ G) (hmean : G ≤ ∑ l, w l * (∫ x, X l x ∂μ)) :
    μ.real {ω | (∑ l, w l * X l ω) ≤ 0} ≤
      Real.exp (-G^2 / (2 * ∑ l, w l^2)) := by
  classical
  have h := (locus_contrast_subgaussian X w hi hm hb).measure_ge_le hG
  have hcover : {ω | (∑ l, w l * X l ω) ≤ 0} ⊆
      {ω | G ≤ ∑ l, w l * ((∫ x, X l x ∂μ) - X l ω)} := by
    intro ω hω
    change ∑ l, w l * X l ω ≤ 0 at hω
    change G ≤ ∑ l, w l * ((∫ x, X l x ∂μ) - X l ω)
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hparam :
      (((∑ l, NNReal.mk (w l ^ 2) (sq_nonneg (w l))) : ℝ≥0) : ℝ) =
        ∑ l, w l ^ 2 := by
    exact NNReal.coe_sum _ _
  change _ ≤ Real.exp (-G ^ 2 /
    (2 * (((∑ l, NNReal.mk (w l ^ 2) (sq_nonneg (w l))) : ℝ≥0) : ℝ))) at h
  rw [hparam] at h
  exact (measureReal_mono hcover).trans h

theorem simultaneous_repaired_error_bound {J : Type*} [Fintype J]
    (X : J → L → Ω → ℝ) (w : J → L → ℝ) (G : J → ℝ)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j l, AEMeasurable (X j l) μ)
    (hb : ∀ j l, ∀ᵐ ω ∂μ, X j l ω ∈ Set.Icc (-1 : ℝ) 1)
    (hG : ∀ j, 0 ≤ G j) (hmean : ∀ j, G j ≤ ∑ l, w j l * (∫ x, X j l x ∂μ)) :
    μ.real {ω | ∃ j, (∑ l, w j l * X j l ω) ≤ 0} ≤
      ∑ j, Real.exp (-(G j)^2 / (2 * ∑ l, (w j l)^2)) := by
  classical
  have he : {ω | ∃ j, (∑ l, w j l * X j l ω) ≤ 0} =
      ⋃ j, {ω | (∑ l, w j l * X j l ω) ≤ 0} := by ext ω; simp
  rw [he]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun j _ => repaired_triple_error_bound
      (X j) (w j) (hi j) (hm j) (hb j) (hG j) (hmean j)))

end MultiplicityBalance
