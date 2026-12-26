module

public import HybridCutoff.RateBase

@[expose] public noncomputable section

open HybridCutoff Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

namespace HybridCutoffProof

variable {d : ℕ}

/-- `thm:ratios` Local characteristic functions and integrable times. -/
lemma rate_ratio_integrable {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω → ℝ) (R' : Ω' → ℝ) (T : Pair d → Ω → ℝ) (T' : Pair d → Ω' → ℝ)
    (m m' : Pair d → ℝ)
    (hR : Measurable R) (hR' : Measurable R')
    (hposR : ∀ᵐ ω ∂μ, 0 < R ω) (hposR' : ∀ᵐ ω ∂ν, 0 < R' ω)
    (hT : ∀ e, Measurable (T e)) (hT' : ∀ e, Measurable (T' e))
    (hclock : ∀ e, IndepFun R (T e) μ) (hclock' : ∀ e, IndepFun R' (T' e) ν)
    (hm : ∀ e, 0 < m e ∧ LowerEndpoint μ (T e) (m e) ∧ Integrable (T e) μ)
    (hm' : ∀ e, 0 < m' e ∧ LowerEndpoint ν (T' e) (m' e) ∧ Integrable (T' e) ν)
    (hobs : ∀ e, ∀ᶠ t in 𝓝 0, observedLogCF μ R (T e) t = observedLogCF ν R' (T' e) t) :
    ∀ e f, m e / m f = m' e / m' f := by
  let φ := charFun (μ.map (Real.log ∘ R))
  let ψ := charFun (ν.map (Real.log ∘ R'))
  let M := fun e => complexMGF (Real.log ∘ T e) μ
  let N := fun e => complexMGF (Real.log ∘ T' e) ν
  have obs (e : Pair d) : ∀ᶠ t : ℝ in 𝓝 0, φ t * M e (t * Complex.I) =
      ψ t * N e (t * Complex.I) := by
    filter_upwards [hobs e] with t h
    have hp := (endpoint_ae (hm e).2.1).mono fun _ h => (hm e).1.trans_le h
    have hq := (endpoint_ae (hm' e).2.1).mono fun _ h => (hm' e).1.trans_le h
    rw [observed_cf (hT e) hR hp hposR (hclock e),observed_cf (hT' e) hR' hq hposR' (hclock' e)] at h
    exact h
  have hn : ∀ᶠ t : ℝ in 𝓝 0, φ t ≠ 0 :=
    (continuous_charFun (μ := μ.map (Real.log ∘ R))).continuousAt.eventually_ne (by simp)
  intro e f
  have heq : ∀ᶠ t : ℝ in 𝓝 0, M e (t * Complex.I) * N f (t * Complex.I) =
      N e (t * Complex.I) * M f (t * Complex.I) := by
    filter_upwards [obs e,obs f,hn] with t he hf ht
    apply mul_left_cancel₀ ht
    rw [← mul_assoc,he,mul_comm (N e _) (M f _),← mul_assoc (φ t),hf]
    ring
  have hM (i : Pair d) := analytic_log (hT i) (hm i).1 (hm i).2.1 (hm i).2.2
  have hN (i : Pair d) := analytic_log (hT' i) (hm' i).1 (hm' i).2.1 (hm' i).2.2
  have hall := continue_cross ((hM e).mul (hN f)) ((hN e).mul (hM f)) heq
  have hl (i : Pair d) := log_endpoint (hT i) (hm i).1 (hm i).2.1
  have hl' (i : Pair d) := log_endpoint (hT' i) (hm' i).1 (hm' i).2.1
  have ha : Real.log (m e) + Real.log (m' f) = Real.log (m' e) + Real.log (m f) := by
    refine endpoint_from_product (hl e) (hl f) (hl' e) (hl' f) ?_
    intro t
    have aux := hall t
    simp only [complexMGF_mul_I (show AEMeasurable (Real.log ∘ T e) μ from (hT e).log.aemeasurable),
      complexMGF_mul_I (show AEMeasurable (Real.log ∘ T f) μ from (hT f).log.aemeasurable),
      complexMGF_mul_I (show AEMeasurable (Real.log ∘ T' e) ν from (hT' e).log.aemeasurable),
      complexMGF_mul_I (show AEMeasurable (Real.log ∘ T' f) ν from (hT' f).log.aemeasurable)] at aux
    exact aux
  apply Real.log_injOn_pos (div_pos (hm e).1 (hm f).1) (div_pos (hm' e).1 (hm' f).1)
  rw [Real.log_div (hm e).1.ne' (hm f).1.ne',Real.log_div (hm' e).1.ne' (hm' f).1.ne']
  linarith

/-- `thm:ratios` Rate cancellation for times with an exponential moment. -/
lemma rate_ratio_identifiability {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω → ℝ) (R' : Ω' → ℝ) (T : Pair d → Ω → ℝ) (T' : Pair d → Ω' → ℝ)
    (m m' : Pair d → ℝ)
    (hR : Measurable R) (hR' : Measurable R')
    (hposR : ∀ᵐ ω ∂μ, 0 < R ω) (hposR' : ∀ᵐ ω ∂ν, 0 < R' ω)
    (hT : ∀ e, Measurable (T e)) (hT' : ∀ e, Measurable (T' e))
    (hclock : ∀ e, IndepFun R (T e) μ) (hclock' : ∀ e, IndepFun R' (T' e) ν)
    (hm : ∀ e, 0 < m e ∧ LowerEndpoint μ (T e) (m e) ∧ HasExpMoment μ (T e))
    (hm' : ∀ e, 0 < m' e ∧ LowerEndpoint ν (T' e) (m' e) ∧ HasExpMoment ν (T' e))
    (hobs : ∀ e t, observedLogCF μ R (T e) t = observedLogCF ν R' (T' e) t) :
    ∀ e f, m e / m f = m' e / m' f := by
  exact rate_ratio_integrable μ ν R R' T T' m m' hR hR' hposR hposR' hT hT' hclock hclock'
    (fun e => ⟨(hm e).1,(hm e).2.1,finite_mean (hT e) (hm e).1 (hm e).2.1 (hm e).2.2⟩)
    (fun e => ⟨(hm' e).1,(hm' e).2.1,finite_mean (hT' e) (hm' e).1 (hm' e).2.1 (hm' e).2.2⟩)
    (fun e => .of_forall (hobs e))

end HybridCutoffProof
