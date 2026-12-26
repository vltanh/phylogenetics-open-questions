module

public import DiscoErrors.Model

@[expose] public section

namespace DiscoErrors

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private lemma split_margin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (D C B : Ω → ℝ)
    (intD : Integrable D μ) (intC : Integrable C μ) (intB : Integrable B μ)
    (good : ∀ z ∉ E, C z ≤ D z) (bad : ∀ z ∈ E, -(B z) ≤ D z) :
    integralOn μ Eᶜ C - integralOn μ E B ≤ ∫ z, D z ∂μ := by
  unfold integralOn
  rw [sub_eq_add_neg, add_comm, ← integral_neg, ← integral_add_compl measE intD]
  exact add_le_add
    (setIntegral_mono_on intB.neg.integrableOn intD.integrableOn measE bad)
    (setIntegral_mono_on intC.integrableOn intD.integrableOn measE.compl good)

/-- Theorem 1, raw population margin under copy-bounded errors. -/
theorem rawMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (D C B : Ω → ℝ)
    (intD : Integrable D μ) (intC : Integrable C μ) (intB : Integrable B μ)
    (good : ∀ z ∉ E, D z = C z) (bad : ∀ z ∈ E, -(B z) ≤ D z) :
    integralOn μ Eᶜ C - integralOn μ E B ≤ ∫ z, D z ∂μ := by
  exact split_margin μ E measE D C B intD intC intB (fun z h => (good z h).symm.le) bad

lemma rawTail_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (D i))
    (indep : iIndepFun (fun i z => D i z) μ)
    (b δ : ℝ) (cap : 0 < b) (margin : 0 < δ)
    (bounded : ∀ i, ∀ᵐ z ∂μ, |D i z| ≤ b) (means : ∀ i, δ ≤ ∫ z, D i z ∂μ) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤
      Real.exp (-((m : ℝ)*δ^2)/(2*b^2)) := by
  let Z (i : Fin m) (z : Ω) := D i z - ∫ a, D i a ∂μ
  have iz : iIndepFun Z μ := indep.comp (γ := fun _ => ℝ)
    (fun i x => x - ∫ a, D i a ∂μ) (fun _ => measurable_id.sub_const _)
  let c (_ : Fin m) : ℝ≥0 := (‖b - -b‖₊ / 2) ^ 2
  have subG : ∀ i ∈ Finset.univ, HasSubgaussianMGF (Z i) (c i) μ := by
    intro i _
    exact hasSubgaussianMGF_of_mem_Icc (a := -b) (b := b) (meas i).aemeasurable
      ((bounded i).mono fun _ hz => abs_le.mp hz)
  have h := HasSubgaussianMGF.sum_of_iIndepFun iz subG
  have ht : 0 ≤ (m:ℝ)*δ := by positivity
  refine (measureReal_mono ?_).trans ((h.neg.measure_ge_le ht).trans_eq ?_)
  · intro z hz
    have floor : (m:ℝ)*δ ≤ ∑ i, ∫ a, D i a ∂μ := by
      calc
        _ = ∑ _i : Fin m, δ := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => means i
    change (∑ i, D i z) ≤ 0 at hz
    change (m:ℝ)*δ ≤ -(∑ i, (D i z - ∫ a, D i a ∂μ))
    rw [Finset.sum_sub_distrib]
    linarith only [floor, hz]
  · have hc : ((∑ i, c i : ℝ≥0) : ℝ) = (m:ℝ)*b^2 := by
      simp [c, abs_of_pos (add_pos cap cap), show (b + b) / 2 = b by ring]
    rw [hc]
    congr 1
    field_simp

/-- Theorem 1, one rival's sample probability with bounded independent loci. -/
theorem rawTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (D i))
    (indep : iIndepFun (fun i z => D i z) μ)
    (b δ : ℝ) (cap : 0 < b) (margin : 0 < δ)
    (bounded : ∀ i z, |D i z| ≤ b) (means : ∀ i, δ ≤ ∫ z, D i z ∂μ) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤
      Real.exp (-((m : ℝ)*δ^2)/(2*b^2)) := by
  exact rawTail_ae μ m positiveM D meas indep b δ cap margin
    (fun i => ae_of_all μ (bounded i)) means

/-- Theorem 4, a loss-free population envelope survives sufficiently
small positive contamination with the coupled copy-count budget. -/
theorem smallLossMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Set Ω) (measM : MeasurableSet M)
    (D B : Ω → ℝ) (intD : Integrable D μ) (intB : Integrable B μ)
    (sound : ∀ z ∉ M, 1 ≤ D z) (loss : ∀ z ∈ M, -(B z) ≤ D z)
    («λ» u H : ℝ) (n : ℕ)
    (bound : integralOn μ M (fun z => 1+B z) ≤ 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H)) :
    1 - 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H) ≤ ∫ z, D z ∂μ := by
  have h₁ : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have h := split_margin μ M measM D (fun _ => 1) B intD h₁ intB sound loss
  unfold integralOn at h bound
  rw [integral_add h₁.integrableOn intB.integrableOn] at bound
  have heq := integral_add_compl measM h₁
  rw [integral_const (μ := μ), probReal_univ, one_smul] at heq
  linarith only [h, bound, heq]

/-- Internode averages are stable under bounded numerator and denominator
changes whenever the observed denominator stays positive. -/
theorem internodeTransfer (K K' S S' R β : ℝ)
    (positive : β < K) (nonnegative : 0 ≤ R)
    (dmin : 0 ≤ S/K) (dmax : S/K ≤ R)
    (den : |K'-K| ≤ β) (centered : |(S'-S)-(S/K)*(K'-K)| ≤ 2*R*β) :
    |S'/K' - S/K| ≤ 2*R*β/(K-β) := by
  have hR : 0 ≤ 2*R := by
    rw [two_mul]
    exact add_nonneg nonnegative (dmin.trans dmax)
  have hb : 0 ≤ β := (abs_nonneg _).trans den
  have hk : 0 < K - β := sub_pos.mpr positive
  have lo : K - β ≤ K' := by linarith only [(abs_le.mp den).1]
  have hk' : 0 < K' := lt_of_lt_of_le hk lo
  have hp : 0 < K := lt_of_le_of_lt hb positive
  rw [div_sub' hk'.ne', abs_div, abs_of_pos hk']
  rw [show S' - K' * (S / K) = (S' - S) - (S / K)*(K'-K) by field_simp; ring]
  exact (div_le_div_of_nonneg_right centered hk'.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hR hb) hk lo)

end DiscoErrors
