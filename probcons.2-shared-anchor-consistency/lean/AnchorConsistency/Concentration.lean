import Mathlib

/-!
# Shared-sample concentration from bounded independent variables

Uniformity is expressed by the exact expectation identity for every observable
on the finite sampling population.  This is a marginal-law condition, not a
concentration assumption.  Independence and boundedness are used to derive the
Hoeffding bound through Mathlib's sub-Gaussian moment-generating-function API.

Source-reviewed draft against pinned Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8;
not compiled or kernel checked.
-/

namespace AnchorConsistency

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

def empiricalMean {Ω S : Type*} {k : ℕ}
    (Z : Fin k → Ω → S) (g : S → ℝ) (ω : Ω) : ℝ :=
  (∑ i, g (Z i ω)) / k

def populationMean {S : Type*} [Fintype S] (g : S → ℝ) : ℝ :=
  (∑ s, g s) / Fintype.card S

/-- The marginal law of each anchor is uniform on the finite population.
Using every real observable is equivalent to using singleton indicators. -/
def UniformExpectations {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {k : ℕ} (Z : Fin k → Ω → S) (μ : Measure Ω) : Prop :=
  ∀ (i : Fin k) (f : S → ℝ),
    (∫ ω, f (Z i ω) ∂μ) = populationMean f

theorem uniform_sample_two_sided
    {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (Z : Fin k → Ω → S) (hZ : ∀ i, Measurable (Z i))
    (hIndependent : iIndepFun Z μ) (hUniform : UniformExpectations Z μ)
    (g : S → ℝ) (hg : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |empiricalMean Z g ω - populationMean g|} ≤
      2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let X : Fin k → Ω → ℝ :=
    fun i ω => g (Z i ω) - populationMean g
  have hXi : iIndepFun X μ := by
    exact hIndependent.comp (fun _ s => g s - populationMean g)
      (fun _ => measurable_of_countable _)
  have hsub : ∀ i : Fin k, HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) μ := by
    intro i
    have hm : AEMeasurable (fun ω => g (Z i ω)) μ :=
      ((measurable_of_countable g).comp (hZ i)).aemeasurable
    have hb : ∀ᵐ ω ∂μ, g (Z i ω) ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (fun ω => hg (Z i ω))
    have hparam : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by norm_num
    have hc : (∫ ω, g (Z i ω) ∂μ) = populationMean g := hUniform i g
    have h := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1) hm hb
    simpa only [X, hparam, hc] using h
  have hs : HasSubgaussianMGF (fun ω => ∑ i : Fin k, X i ω)
      ((k : ℝ≥0) * (1 / 4)) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun hXi
      (s := Finset.univ) (c := fun _ : Fin k => (1 / 4 : ℝ≥0))
      (fun i _ => hsub i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using h
  have hsum (ω : Ω) : (∑ i : Fin k, X i ω) =
      (k : ℝ) * (empiricalMean Z g ω - populationMean g) := by
    simp only [X, empiricalMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hkR]
    <;> ring
  have hexp : -((k : ℝ) * ε) ^ 2 /
      (2 * (((k : ℝ≥0) * (1 / 4) : ℝ≥0) : ℝ)) =
      -2 * (k : ℝ) * ε ^ 2 := by
    push_cast
    field_simp [ne_of_gt hkR]
    <;> ring
  have hpos := hs.measure_ge_le (mul_nonneg hkR.le hε)
  have hneg := hs.neg.measure_ge_le (mul_nonneg hkR.le hε)
  rw [hexp] at hpos hneg
  have hcontain :
      {ω | ε ≤ |empiricalMean Z g ω - populationMean g|} ⊆
      {ω | (k : ℝ) * ε ≤ ∑ i : Fin k, X i ω} ∪
      {ω | (k : ℝ) * ε ≤ -(∑ i : Fin k, X i ω)} := by
    intro ω hω
    change ε ≤ |empiricalMean Z g ω - populationMean g| at hω
    by_cases hd : 0 ≤ empiricalMean Z g ω - populationMean g
    · left
      change (k : ℝ) * ε ≤ ∑ i : Fin k, X i ω
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg hd] using hω) hkR.le
    · right
      change (k : ℝ) * ε ≤ -(∑ i : Fin k, X i ω)
      rw [hsum, ← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [abs_of_neg (lt_of_not_ge hd)] using hω) hkR.le
  calc
    _ ≤ μ.real ({ω | (k : ℝ) * ε ≤ ∑ i : Fin k, X i ω} ∪
        {ω | (k : ℝ) * ε ≤ -(∑ i : Fin k, X i ω)}) := measureReal_mono hcontain
    _ ≤ μ.real {ω | (k : ℝ) * ε ≤ ∑ i : Fin k, X i ω} +
        μ.real {ω | (k : ℝ) * ε ≤ -(∑ i : Fin k, X i ω)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (k : ℝ) * ε ^ 2) +
        Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
      exact add_le_add hpos (by simpa only [Pi.neg_apply] using hneg)
    _ = _ := by ring

/-- One shared iid anchor sample controls every finite score entry simultaneously.
No independence between different entries is required. -/
theorem shared_anchor_concentration
    {Ω S J : Type*} [MeasurableSpace Ω] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (Z : Fin k → Ω → S) (hZ : ∀ i, Measurable (Z i))
    (hIndependent : iIndepFun Z μ) (hUniform : UniformExpectations Z μ)
    (g : J → S → ℝ) (hg : ∀ j s, g j s ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ j, ε ≤ |empiricalMean Z (g j) ω - populationMean (g j)|} ≤
      2 * (Fintype.card J : ℝ) * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  classical
  have hevent : {ω | ∃ j, ε ≤ |empiricalMean Z (g j) ω - populationMean (g j)|} =
      ⋃ j, {ω | ε ≤ |empiricalMean Z (g j) ω - populationMean (g j)|} := by
    ext ω
    simp
  rw [hevent]
  calc
    _ ≤ ∑ j : J,
        μ.real {ω | ε ≤ |empiricalMean Z (g j) ω - populationMean (g j)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : J, 2 * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact uniform_sample_two_sided Z hZ hIndependent hUniform (g j) (hg j) hk hε
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end

end AnchorConsistency
