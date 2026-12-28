module

public import AggregateSplits.Residual

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

omit [DecidableEq E]

def ratio (τ x : ℝ) := Real.exp (τ*x - τ^2/2)

def likelihood (μ z : E → ℝ) := ∏ i, ratio (μ i) (z i)

@[fun_prop] theorem ratio_measurable (τ : ℝ) : Measurable (ratio τ) := by
  unfold ratio
  fun_prop

@[fun_prop] theorem likelihood_measurable (μ : E → ℝ) : Measurable (likelihood μ) := by
  unfold likelihood
  fun_prop

theorem ratio_positive (τ x : ℝ) : 0 < ratio τ x := Real.exp_pos _

theorem ratio_mass (τ : ℝ) (A : Set ℝ) (hm : MeasurableSet A) :
    (∫ x in A, ratio τ x ∂stdNormal) = ∫ x in A, gaussianPDFReal τ 1 x := by
  rw [← integral_indicator hm, stdNormal, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    simp only [gaussianPDFReal_def, smul_eq_mul, ratio, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]

theorem gaussian_mgf (τ t : ℝ) :
    (∫ x, Real.exp (t*x) ∂gaussianReal τ 1) = Real.exp (τ*t + t^2/2) := by
  change mgf id _ t = _
  rw [mgf_id_gaussianReal]
  simp

theorem ratio_mean (τ : ℝ) : (∫ x, ratio τ x ∂stdNormal) = 1 := by
  simp only [ratio, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, stdNormal,
    gaussian_mgf, zero_mul, zero_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem ratio_second (τ : ℝ) : (∫ x, (ratio τ x)^2 ∂stdNormal) = Real.exp (τ^2) := by
  have h (x : ℝ) : (ratio τ x)^2 = Real.exp ((2*τ)*x) * Real.exp (-(τ^2)) := by
    rw [ratio, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_mul_const, stdNormal, gaussian_mgf, ← Real.exp_add]
  congr 1
  ring

theorem likelihood_mean (μ : E → ℝ) : (∫ z, likelihood μ z ∂gaussianScores E) = 1 := by
  unfold likelihood
  rw [gaussianScores, integral_fintype_prod_eq_prod (fun i => ratio (μ i))]
  simp [ratio_mean]

theorem likelihood_second (μ : E → ℝ) :
    (∫ z, (likelihood μ z)^2 ∂gaussianScores E) = Real.exp (∑ i, (μ i)^2) := by
  simp_rw [likelihood, ← prod_pow]
  rw [gaussianScores, integral_fintype_prod_eq_prod (fun i x => (ratio (μ i) x)^2), Real.exp_sum]
  simp [ratio_second]

theorem likelihood_Lp (μ : E → ℝ) : MemLp (likelihood μ) 2 (gaussianScores E) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  by_contra h
  exact (Real.exp_pos _).ne' ((likelihood_second μ).symm.trans (integral_undef h))

theorem shifted_law (μ : E → ℝ) :
    (gaussianScores E).map (fun z i => z i + μ i) =
      (gaussianScores E).withDensity (fun z => ENNReal.ofReal (likelihood μ z)) := by
  have hm : (gaussianScores E).map (fun z i => z i + μ i) =
      Measure.pi (fun i => gaussianReal (μ i) 1) := by
    rw [gaussianScores, Measure.pi_map_pi (f := fun i x => x + μ i) (fun i => by fun_prop)]
    simp [stdNormal, gaussianReal_map_add_const]
  rw [hm]
  apply Measure.pi_eq
  intro A hA
  have h : (Set.univ.pi A).indicator (likelihood μ) =
      fun z => ∏ i, (A i).indicator (ratio (μ i)) (z i) := by
    ext z
    by_cases hz : z ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem hz]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi (ratio (μ i)))).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← ofReal_integral_eq_lintegral_ofReal ((likelihood_Lp μ).integrable (by norm_num)).integrableOn
      (ae_of_all _ fun z => (prod_nonneg fun i _ => (ratio_positive (μ i) (z i)).le)),
    ← integral_indicator (MeasurableSet.univ_pi hA), h, gaussianScores,
    integral_fintype_prod_eq_prod (fun i => (A i).indicator (ratio (μ i)))]
  simp_rw [integral_indicator (hA _), ratio_mass _ _ (hA _), gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem shift_integral (μ : E → ℝ) (g : (E → ℝ) → ℝ) (hg : Measurable g) :
    (∫ z, g (fun i => z i + μ i) ∂gaussianScores E) =
      ∫ z, likelihood μ z * g z ∂gaussianScores E := by
  rw [← integral_map (show Measurable (fun (z : E → ℝ) i => z i + μ i) by fun_prop).aemeasurable hg.aestronglyMeasurable, shifted_law,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (show 0 ≤ likelihood μ z from
    prod_nonneg fun _ _ => (ratio_positive _ _).le)]

end AggregateSplits
