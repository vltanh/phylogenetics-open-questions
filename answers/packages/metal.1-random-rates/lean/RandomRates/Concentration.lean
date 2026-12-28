import RandomRates.Sampling
import Mathlib.Probability.Moments.SubGaussian

/-!
Weighted Hoeffding bounds for independent loci. Dependence among the sites
within one locus is allowed: X i is the entire locus's mismatch fraction.
These declarations use Mathlib's proved bounded-variable Hoeffding lemma,
independent-sum closure, and Chernoff bound, rather than assuming a tail bound.
-/

namespace RandomRates

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted_centered_subgaussian (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF
      (fun ω => ∑ i, a i * (X i ω - ∫ x, X i x ∂μ))
      (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 / 4)) μ := by
  classical
  have hunit (i : ι) : HasSubgaussianMGF
      (fun ω => X i ω - ∫ x, X i x ∂μ) (1 / 4 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
      (hm i) (hb i)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by norm_num
    rw [hc] at h
    exact h
  have hind : iIndepFun
      (fun i ω => a i * (X i ω - ∫ x, X i x ∂μ)) μ := by
    simpa only [Function.comp_def] using
      hi.comp (fun i y => a i * (y - ∫ x, X i x ∂μ))
        (fun _ => by fun_prop)
  exact HasSubgaussianMGF.sum_of_iIndepFun hind
    (s := Finset.univ) (fun i _ => (hunit i).const_mul (a i))

theorem weighted_hoeffding (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤ |∑ i, a i * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) := by
  classical
  let Y : Ω → ℝ := fun ω => ∑ i, a i * (X i ω - ∫ x, X i x ∂μ)
  let c : ℝ≥0 := ∑ i, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 / 4)
  have hY : HasSubgaussianMGF Y c μ :=
    weighted_centered_subgaussian X a hi hm hb
  have hc : (c : ℝ) = (∑ i, a i ^ 2) / 4 := by
    simp [c, div_eq_mul_inv, Finset.sum_mul]
  have hexp : -eps ^ 2 / (2 * (c : ℝ)) =
      -2 * eps ^ 2 / (∑ i, a i ^ 2) := by
    rw [hc]
    field_simp [ne_of_gt ha]
    <;> ring
  have hplus := hY.measure_ge_le heps
  have hminus := hY.neg.measure_ge_le heps
  rw [hexp] at hplus hminus
  have hcover : {ω | eps ≤ |Y ω|} ⊆
      {ω | eps ≤ Y ω} ∪ {ω | eps ≤ (-Y) ω} := by
    intro ω hω
    by_cases hy : 0 ≤ Y ω
    · exact Or.inl (by simpa [abs_of_nonneg hy] using hω)
    · exact Or.inr (by simpa [abs_of_neg (lt_of_not_ge hy)] using hω)
  calc
    μ.real {ω | eps ≤ |∑ i, a i * (X i ω - ∫ x, X i x ∂μ)|} =
        μ.real {ω | eps ≤ |Y ω|} := rfl
    _ ≤ μ.real ({ω | eps ≤ Y ω} ∪ {ω | eps ≤ (-Y) ω}) :=
      measureReal_mono hcover
    _ ≤ μ.real {ω | eps ≤ Y ω} + μ.real {ω | eps ≤ (-Y) ω} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) := by linarith

theorem normalized_weight_squares (w : ι → ℝ) :
    (∑ i, (w i / (∑ j, w j)) ^ 2) =
      (∑ i, w i ^ 2) / (∑ i, w i) ^ 2 := by
  simp_rw [div_pow]
  exact (Finset.sum_div _ _ _).symm

theorem weighted_hoeffding_effective_loci (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : (∑ i, w i) ≠ 0) (hw2 : 0 < ∑ i, w i ^ 2)
    {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤
      |∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 * ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2))) := by
  have hn : 0 < ∑ i, (w i / (∑ j, w j)) ^ 2 := by
    rw [normalized_weight_squares]
    exact div_pos hw2 (sq_pos_of_ne_zero hw)
  have h := weighted_hoeffding X (fun i => w i / (∑ j, w j)) hi hm hb hn heps
  rw [normalized_weight_squares] at h
  have he : -2 * eps ^ 2 / ((∑ i, w i ^ 2) / (∑ i, w i) ^ 2) =
      -2 * eps ^ 2 * ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2)) := by
    field_simp [hw, ne_of_gt hw2]
    <;> ring
  rwa [he] at h

/-- No independence between different taxon pairs is required. -/
theorem weighted_hoeffding_union {κ : Type*} [Fintype κ]
    (X : κ → ι → Ω → ℝ) (a : ι → ℝ)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | ∃ j, eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|} ≤
      (Fintype.card κ : ℝ) *
        (2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2))) := by
  classical
  let E : κ → Set Ω := fun j =>
    {ω | eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|}
  have heq : {ω | ∃ j, eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|} =
      ⋃ j, E j := by
    ext ω
    simp [E]
  rw [heq]
  calc
    μ.real (⋃ j, E j) ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : κ, 2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) :=
      Finset.sum_le_sum (fun j _ => weighted_hoeffding (X j) a (hi j) (hm j) (hb j) ha heps)
    _ = _ := by simp

/-- The JC69 correction q = 1 - 4p/3 gives the constant 9/8. -/
theorem metal_correlation_hoeffding (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : (∑ i, w i) ≠ 0) (hw2 : 0 < ∑ i, w i ^ 2)
    {eta : ℝ} (heta : 0 ≤ eta) :
    μ.real {ω | eta ≤
      |(1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ))|} ≤
      2 * Real.exp (-(9 / 8 : ℝ) * eta ^ 2 *
        ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2))) := by
  classical
  have hdiff (ω : Ω) :
      (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ)) =
      -(4 / 3 : ℝ) *
        (∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have heq : {ω | eta ≤
      |(1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ))|} =
      {ω | 3 * eta / 4 ≤
        |∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hdiff, abs_mul]
    norm_num
    constructor <;> intro h <;> linarith
  rw [heq]
  have h := weighted_hoeffding_effective_loci X w hi hm hb hw hw2
    (eps := 3 * eta / 4) (by positivity)
  have he : -2 * (3 * eta / 4) ^ 2 = -(9 / 8 : ℝ) * eta ^ 2 := by ring
  rwa [he] at h

end
end RandomRates
