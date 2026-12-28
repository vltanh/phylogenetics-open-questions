module

public import StarStickiness.StrongLaw
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem limit_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : ℕ → Ω → ℝ)
    (hd : TendstoInDistribution S atTop id (fun _ => μ) ν)
    (hp : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ S n ω) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  let g : ℝ → ℝ := fun x => min x 0
  have hg : Continuous g := continuous_id.min continuous_const
  have h := hd.continuous_comp hg
  have h0 : TendstoInDistribution (fun n => g ∘ S n) atTop (fun _ : Ω => (0 : ℝ)) (fun _ => μ) μ := by
    apply tendstoInDistribution_of_ae_tendsto h.forall_aemeasurable aemeasurable_const
    filter_upwards [hp] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    exact (min_eq_right hn).symm
  have he := tendstoInDistribution_unique _ h h0
  have hz : ∀ᵐ x ∂(ν.map (g ∘ id)), x = 0 := by
    rw [he,Measure.map_const]
    simp
  filter_upwards [ae_of_ae_map h.aemeasurable_limit hz] with x hx
  exact min_eq_right_iff.mp hx

theorem iid_centered (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (h2 : MemLp (Y 0) 2 μ) (hmean : (∫ ω, Y 0 ω ∂μ) = 0)
    (hp : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ range n, Y i ω) :
    ∀ᵐ ω ∂μ, Y 0 ω = 0 := by
  let ν := gaussianReal 0 (variance (Y 0) μ).toNNReal
  have hν : HasLaw id ν ν := HasLaw.id
  have hd := tendstoInDistribution_inv_sqrt_mul_sum_sub hν h2 hind hid
  have hp' : ∀ᵐ x ∂ν, 0 ≤ x := by
    apply limit_nonneg μ ν _ hd
    filter_upwards [hp] with ω hω
    filter_upwards [hω] with n hn
    rw [hmean,mul_zero,sub_zero]
    exact mul_nonneg (by positivity) hn
  have hn : ∀ᵐ x ∂(ν.map fun x => -x), 0 ≤ x := by
    unfold ν
    rw [gaussianReal_map_neg,neg_zero]
    exact hp'
  have hz : id =ᵐ[ν] (fun _ => (0 : ℝ)) := by
    filter_upwards [hp',ae_of_ae_map measurable_neg.aemeasurable hn] with x h h'
    exact (neg_nonneg.mp h').antisymm h
  have hv : variance (Y 0) μ = 0 := by
    have hv' := variance_congr hz
    unfold ν at hv'
    rw [variance_id_gaussianReal,Real.coe_toNNReal _ (variance_nonneg _ _)] at hv'
    rw [hv',variance_eq_integral aemeasurable_const]
    simp
  simpa only [hmean] using ae_eq_integral_of_variance_eq_zero h2 hv

end StarStickinessDraft
