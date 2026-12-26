module

public import DiscoErrors.Model

@[expose] public section

namespace DiscoErrors

open MeasureTheory ProbabilityTheory

theorem rawVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (square : ∀ i, MemLp (D i) 2 μ)
    (indep : iIndepFun D μ) (V δ : ℝ) (margin : 0 < δ)
    (means : ∀ i, δ ≤ ∫ z, D i z ∂μ)
    (second : ∀ i, (∫ z, D i z ^ 2 ∂μ) ≤ V) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤ V / ((m : ℝ) * δ ^ 2) := by
  let S := fun z => ∑ i, D i z
  have hs : MemLp S 2 μ := memLp_finsetSum _ (fun i _ => square i)
  have hmean : (m : ℝ) * δ ≤ ∫ z, S z ∂μ := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => (square i).integrable (by norm_num))]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => means i)
  have hv : Var[S; μ] ≤ (m : ℝ) * V := by
    rw [show S = ∑ i, D i by ext z; simp [S], IndepFun.variance_sum (fun i _ => square i)
      (fun _ _ _ _ h => indep.indepFun h)]
    have h (i : Fin m) : Var[D i; μ] ≤ V :=
      (variance_le_expectation_sq (square i).aestronglyMeasurable).trans (second i)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have ht : 0 < (m : ℝ) * δ := by positivity
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hs ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at he
  refine (measureReal_mono ?_).trans (he.trans ?_)
  · intro z hz
    change S z ≤ 0 at hz
    change (m : ℝ) * δ ≤ |S z - ∫ x, S x ∂μ|
    exact le_trans (by linarith only [hmean, hz]) (neg_le_abs _)
  · exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)

end DiscoErrors
