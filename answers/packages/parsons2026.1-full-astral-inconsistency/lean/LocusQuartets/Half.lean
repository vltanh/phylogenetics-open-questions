module

public import LocusQuartets.Moments

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal

theorem gaussian_half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Ioi 0) = 1/2 ∧ (gaussianReal 0 v).real (Iio 0) = 1/2 := by
  let μ := gaussianReal 0 v
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have he : μ.real (Ioi 0) = μ.real (Iio 0) := by
    have h : μ.map (fun x => -x) = μ := by simp [μ,gaussianReal_map_neg]
    calc
      _ = (μ.map (fun x => -x)).real (Ioi 0) := by rw [h]
      _ = _ := by simp [Measure.real,Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -x))
          measurableSet_Ioi, show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp]
  have hc : μ.real (Iic 0) = 1 - μ.real (Ioi 0) := by
    simpa using (measureReal_compl (μ := μ) (measurableSet_Ioi (a := (0:ℝ))))
  have hd : μ.real (Iic 0) = μ.real (Iio 0) := by
    rw [show Iic (0:ℝ) = Iio 0 ∪ {0} by ext; simp [le_iff_lt_or_eq],
      measureReal_union (by simp) (measurableSet_singleton _)]
    simp [Measure.real]
  change μ.real _ = _ ∧ μ.real _ = _
  constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

theorem central_event (hX : MemLp (X 0) 2 μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : Var[X 0; μ].toNNReal ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hf : frontier A = {0}) (ha : ∀ x y : ℝ, 0 < x → (x*y ∈ A ↔ y ∈ A)) :
    Tendsto (fun n => μ.real {ω | sampleMean X ω n ∈ A}) atTop
      (𝓝 ((gaussianReal 0 Var[X 0; μ].toNNReal).real A)) := by
  let ν := gaussianReal 0 Var[X 0; μ].toNNReal
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal hv
  have ht := tendstoInDistribution_inv_sqrt_mul_sum_sub (HasLaw.id (μ:=ν)) hX hi hd
  have hb : (ν.map id) (frontier A) = 0 := by rw [Measure.map_id,hf,measure_singleton]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E:=A) hb
  have hl := (ENNReal.tendsto_toReal (measure_ne_top (ν.map id) A)).comp h
  change Tendsto (fun n : ℕ => (μ.map (fun ω => (Real.sqrt (n:ℝ))⁻¹ *
      ((∑ k ∈ Finset.range n, X k ω) - (n:ℝ) * ∫ x, X 0 x ∂μ)) A).toReal)
        atTop (𝓝 (((ν.map id) A).toReal)) at hl
  rw [Measure.map_id] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) hA]
  congr 2
  ext ω
  simp only [mem_preimage,hz,mul_zero,sub_zero,ha _ _ (by positivity :
    0 < (Real.sqrt (n:ℝ))⁻¹),mem_ofPred_eq,sampleMean,div_eq_inv_mul,
    ha _ _ (inv_pos.mpr hn')]

/-- A centered, nondegenerate score difference has both signs with
limiting probability one half. No nonlattice assumption is necessary. -/
theorem balanced_sign (hX : MemLp (X 0) 2 μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hne : ¬(∀ᵐ ω ∂μ, X 0 ω = 0)) :
    Tendsto (fun n => μ.real {ω | 0 < sampleMean X ω n}) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => μ.real {ω | sampleMean X ω n < 0}) atTop (𝓝 (1/2)) := by
  have hv : Var[X 0; μ].toNNReal ≠ 0 := by
    apply ne_of_gt
    apply Real.toNNReal_pos.mpr
    refine lt_of_le_of_ne (variance_nonneg _ _) (fun h => hne ?_)
    simpa only [hz] using ae_eq_integral_of_variance_eq_zero hX h.symm
  obtain ⟨h₁,h₂⟩ := gaussian_half hv
  constructor
  · rw [← h₁]
    exact central_event hX hi hd hz hv measurableSet_Ioi frontier_Ioi
      (fun x y hx => by simp [hx])
  · rw [← h₂]
    exact central_event hX hi hd hz hv measurableSet_Iio frontier_Iio
      (fun x y hx => by
        change x*y < 0 ↔ y < 0
        simpa using (show x*y < x*0 ↔ y < 0 from mul_lt_mul_iff_right₀ hx))

end LocusQuartets
