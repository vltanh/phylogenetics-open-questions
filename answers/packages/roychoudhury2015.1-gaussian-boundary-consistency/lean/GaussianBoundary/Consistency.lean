module

public import GaussianBoundary.Matrix

@[expose] public section

noncomputable section
open scoped Topology BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open Filter Matrix

namespace GaussianBoundary

variable {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]

theorem excess_at_truth_tendsto {S : ℕ → Matrix I I ℝ} {m : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hC₀ : C₀.PosDef) (u₀ : I → ℝ)
    (hS : Tendsto S atTop (𝓝 C₀)) (hm : Tendsto m atTop (𝓝 u₀)) :
    Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀) atTop (𝓝 0) := by
  have hc := isUnit_iff_ne_zero.mpr hC₀.det_pos.ne'
  have ht : Tendsto (fun n => (S n * C₀⁻¹).trace) atTop (𝓝 ((C₀ * C₀⁻¹).trace)) :=
    ((continuous_id.matrix_mul continuous_const).matrix_trace.tendsto C₀).comp hS
  have hl : Tendsto (fun n => Real.log (S n).det) atTop (𝓝 (Real.log C₀.det)) :=
    (Real.continuousAt_log hC₀.det_pos.ne').tendsto.comp
    (continuous_id.matrix_det.tendsto C₀ |>.comp hS)
  have hqc : Continuous (fun v : I → ℝ => quadratic C₀⁻¹ (v - u₀)) := by
    unfold quadratic
    exact (continuous_id.sub continuous_const).dotProduct
      (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))
  have hq : Tendsto (fun n => quadratic C₀⁻¹ (m n - u₀)) atTop
      (𝓝 (quadratic C₀⁻¹ (u₀ - u₀))) := (hqc.tendsto u₀).comp hm
  have hh : Tendsto (fun n => Real.log C₀.det + (S n * C₀⁻¹).trace +
      quadratic C₀⁻¹ (m n - u₀) - (Real.log (S n).det + Fintype.card I)) atTop
      (𝓝 (Real.log C₀.det + (C₀ * C₀⁻¹).trace + quadratic C₀⁻¹ (u₀ - u₀) -
        (Real.log C₀.det + Fintype.card I))) :=
    (((tendsto_const_nhds (x := Real.log C₀.det)).add ht).add hq).sub
      (hl.add (tendsto_const_nhds (x := (Fintype.card I : ℝ))))
  simpa [gaussianExcess, gaussianLoss, quadratic, Matrix.mul_nonsing_inv _ hc] using hh

theorem inverse_tendsto {A : ℕ → Matrix I I ℝ} {A₀ : Matrix I I ℝ}
    (hA₀ : A₀.PosDef) (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => (A n)⁻¹) atTop (𝓝 A₀⁻¹) := by
  apply (continuousAt_matrix_inv A₀ ?_).tendsto.comp hA
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hA₀.det_pos.ne'

theorem sqrt_tendsto {S : ℕ → Matrix I I ℝ} {S₀ : Matrix I I ℝ}
    (hS : ∀ n, (S n).PosDef) (hS₀ : S₀.PosDef) (hlim : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n => CFC.sqrt (S n)) atTop (𝓝 (CFC.sqrt S₀)) := by
  have hsqrt : Tendsto CFC.sqrt (𝓝[{a : Matrix I I ℝ | 0 ≤ a}] S₀)
      (𝓝 (CFC.sqrt S₀)) := CFC.continuousOn_sqrt S₀ hS₀.posSemidef.nonneg
  exact hsqrt.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall (fun n => (hS n).posSemidef.nonneg)⟩)

theorem whitened_tendsto {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hd : Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀ + η n) atTop (𝓝 0)) :
    Tendsto (fun n => whitenedPrecision (S n) (C n)) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hb : Tendsto (fun n => (Fintype.card I : ℝ) *
      spectralRadiusBound (gaussianExcess (S n) (m n) C₀ u₀ + η n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (spectral_bound_tendsto hd)
  have habs := squeeze_zero
    (fun n => abs_nonneg (whitenedPrecision (S n) (C n) i j - (1 : Matrix I I ℝ) i j))
    (fun n => likelihood_entry_certificate (hS n) (hC n) hC₀ (m n) (u n) u₀ (hfit n) i j) hb
  have hz := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa using hz.add_const ((1 : Matrix I I ℝ) i j)

theorem covariance_consistency {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hSlim : Tendsto S atTop (𝓝 C₀)) (hmlim : Tendsto m atTop (𝓝 u₀))
    (hη : Tendsto η atTop (𝓝 0)) : Tendsto C atTop (𝓝 C₀) := by
  have hd : Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀ + η n) atTop (𝓝 0) := by
    simpa using (excess_at_truth_tendsto hC₀ u₀ hSlim hmlim).add hη
  have hb := whitened_tendsto hS hC hC₀ u₀ hfit hd
  have hbi : Tendsto (fun n => (whitenedPrecision (S n) (C n))⁻¹) atTop
      (𝓝 (1 : Matrix I I ℝ)) := by
    simpa using inverse_tendsto Matrix.PosDef.one hb
  have hw := sqrt_tendsto hS hC₀ hSlim
  have hh := (hw.mul hbi).mul hw
  simpa only [covariance_reconstruction (hS _) (hC _), mul_one, ← sq,
    CFC.sq_sqrt C₀ hC₀.posSemidef.nonneg] using hh

theorem mean_consistency {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hSlim : Tendsto S atTop (𝓝 C₀)) (hmlim : Tendsto m atTop (𝓝 u₀))
    (hη : Tendsto η atTop (𝓝 0)) : Tendsto u atTop (𝓝 u₀) := by
  have hd : Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀ + η n) atTop (𝓝 0) := by
    simpa using (excess_at_truth_tendsto hC₀ u₀ hSlim hmlim).add hη
  have hc := covariance_consistency hS hC hC₀ u₀ hfit hSlim hmlim hη
  apply tendsto_pi_nhds.2
  intro i
  have hcii := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc i) i
  have hprod : Tendsto (fun n => C n i i *
      (gaussianExcess (S n) (m n) C₀ u₀ + η n)) atTop (𝓝 0) := by
    simpa using hcii.mul hd
  have hsqrt : Tendsto (fun n => Real.sqrt (C n i i *
      (gaussianExcess (S n) (m n) C₀ u₀ + η n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hprod
  have habs : Tendsto (fun n => |m n i - u n i|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hsqrt
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (mean_coordinate_bound (hC n) (m n - u n) i).trans
      (mul_le_mul_of_nonneg_left
        (likelihood_certificate (hS n) (hC n) hC₀ (m n) (u n) u₀ (hfit n)).2
        (hC n).diag_pos.le)
  have hz := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hm := tendsto_pi_nhds.1 hmlim i
  simpa using hm.sub hz

/-- The probabilistic wrapper makes the empirical-moment interface explicit. -/
theorem ae_moment_consistency {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (S C : Ω → ℕ → Matrix I I ℝ) (m u : Ω → ℕ → I → ℝ)
    {C₀ : Matrix I I ℝ} (hC₀ : C₀.PosDef) (u₀ : I → ℝ) (η : Ω → ℕ → ℝ)
    (hS : ∀ᵐ ω ∂P, ∀ n, (S ω n).PosDef) (hC : ∀ᵐ ω ∂P, ∀ n, (C ω n).PosDef)
    (hfit : ∀ᵐ ω ∂P, ∀ n, gaussianLoss (S ω n) (m ω n) (C ω n) (u ω n) ≤
      gaussianLoss (S ω n) (m ω n) C₀ u₀ + η ω n)
    (hSlim : ∀ᵐ ω ∂P, Tendsto (S ω) atTop (𝓝 C₀))
    (hmlim : ∀ᵐ ω ∂P, Tendsto (m ω) atTop (𝓝 u₀))
    (hη : ∀ᵐ ω ∂P, Tendsto (η ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (C ω) atTop (𝓝 C₀) ∧ Tendsto (u ω) atTop (𝓝 u₀) := by
  filter_upwards [hS, hC, hfit, hSlim, hmlim, hη] with ω hS hC hfit hSlim hmlim hη
  exact ⟨covariance_consistency hS hC hC₀ u₀ hfit hSlim hmlim hη,
    mean_consistency hS hC hC₀ u₀ hfit hSlim hmlim hη⟩

end GaussianBoundary
