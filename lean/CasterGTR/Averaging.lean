module

public import CasterGTR.Limit
public import CasterGTR.Factors
public import Wastral.Basic.Probability.ExponentialIntegrals

/-! # Averaging a spectral component over the coalescent -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral Finset
open Real (exp exp_pos)

namespace CasterGTR.History

private theorem trial_fubini {F : Trial → ℝ} (hf : Integrable F trial) :
    (∫ a, F a ∂trial) =
      (3:ℝ)⁻¹ * ∑ q : Fin 3, ∫ u, ∫ v, ∫ ω, F (u,v,q,ω)
        ∂sourcesLaw ∂expMeasure 1 ∂expMeasure 3 := by
  let p := expMeasure 3
  let s := expMeasure 1
  let d : Measure (Fin 3) := uniformOn Set.univ
  let e : ((ℝ × ℝ) × Fin 3) × Sources ≃ᵐ Trial :=
    MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (((p.prod s).prod d).prod sourcesLaw) trial :=
    (measurePreserving_prodAssoc p s late).comp
      (measurePreserving_prodAssoc (p.prod s) d sourcesLaw)
  have h : Integrable (fun x => F (e x)) (((p.prod s).prod d).prod sourcesLaw) :=
    (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hz : (∫ a, F a ∂trial) =
      ∫ q, ∫ u, ∫ v, ∫ ω, F (u,v,q,ω) ∂sourcesLaw ∂s ∂p ∂d := by
    rw [← he.integral_comp' F, integral_prod _ h, integral_prod_symm _ h.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [h.integral_prod_left.prod_left_ae] with q hq
    exact integral_prod _ hq
  rw [hz]
  simp only [p, s, d, integral_uniformOn_univ, Fintype.card_fin, Nat.cast_ofNat]

variable {ι : Type*} (f : ι → ℝ) (m : Modes ι) (k : Fin 3 → ℝ) (h : ι)
  (o : Leaves) (v : Leaves → ℝ) (r τ T : ℝ)

theorem int_component (hf : ∀ i, 0 ≤ f i) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) :
    Integrable (fun a => component f m k h (boundary o (tips o v τ T) r T a)) trial := by
  have hm : Measurable (component f m k h) := by
    have hk : Measurable k := measurable_of_finite _
    unfold component pendant
    fun_prop
  refine Integrable.of_bound (hm.comp (measurable_boundary o _ _ _)).aestronglyMeasurable
    (∑ q, |k q|) ?_
  filter_upwards [boundary_valid o v r τ T hv hr hτ hT] with a ha
  let g := boundary o (tips o v τ T) r T a
  change ‖component f m k h g‖ ≤ _
  have hp : pendant f m g.2.1 ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (sum_nonpos fun i _ => ?_)
    exact neg_nonpos.mpr (mul_nonneg (hf _) (ha.1 i))
  have hi : exp (-f h * g.2.2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf _)) ha.2.le)
  rw [Real.norm_eq_abs, component, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_pos (show 0 < pendant f m g.2.1 from exp_pos _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (exp_pos _).le) hp).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hi).trans
      (single_le_sum (f := fun q => |k q|) (fun _ _ => abs_nonneg _) (mem_univ _)))

def rootFactor (f : ι → ℝ) (m : Modes ι) (o : Leaves) (r : ℝ) :=
  ∫ ω, eTwo f m o r ω ∂sourcesLaw

/-- The last pair waits at rate one. Paper `lem:clocksum`. -/
theorem rootFactor_eq (hf : ∀ i, 0 ≤ f i) (hr : 0 < r) :
    rootFactor f m o r = 1 / (1 + 2 * (r * f (m o))) := by
  have h := sourcesLaw_clock 2 0
  simp only [Fin.val_zero, zero_add, coalescenceRate_two] at h
  have hm : Measurable fun t : ℝ => exp (-(2 * (r * f (m o)) * t)) := by fun_prop
  have ha := integral_map (measurable_clock 2 0).aemeasurable hm.aestronglyMeasurable
    (μ := sourcesLaw)
  rw [h, integral_exp_neg_mul_expMeasure one_pos (by have := hf (m o); positivity)] at ha
  refine Eq.trans ?_ ha.symm
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  unfold eTwo
  congr 1
  ring

theorem rootFactor_pos (hf : ∀ i, 0 ≤ f i) (hr : 0 < r) :
    0 < rootFactor f m o r := by
  rw [rootFactor_eq f m o r hf hr]
  have := hf (m o)
  positivity

def clockTerm (q : Fin 3) :=
  clockMean (r*ingRate f m o) (r*midRate f m o (q,h)) (r*f (m o)) T
    (∫ ω, eFour f m k h o r ω ∂sourcesLaw) (∫ ω, eThree f m k h o r q ω ∂sourcesLaw)
    (k q * rootFactor f m o r)

private theorem clockTerm_eq (s : Leaves → ℝ) (q : Fin 3) :
    (∫ u, ∫ z, ∫ ω, component f m k h (boundary o s r T (u,z,q,ω))
      ∂sourcesLaw ∂expMeasure 1 ∂expMeasure 3) =
      pendant f m s * clockTerm f m k h o r T q := by
  unfold clockTerm clockMean rootFactor
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u < T
  · simp only [boundary_component, term, hu, ↓reduceIte]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z < T-u <;>
      simp only [hz, ↓reduceIte, integral_const_mul, integral_mul_const]
  · simp only [boundary_component, term, hu, ↓reduceIte, integral_const_mul,
      integral_mul_const, integral_const, probReal_univ, one_smul]

/-- Paper `lem:clocksum`. -/
theorem average_component (hf : ∀ i, 0 ≤ f i) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) :
    (∫ a, component f m k h (boundary o (tips o v τ T) r T a) ∂trial) =
      (3:ℝ)⁻¹ * (pendant f m (tips o v τ T) * ∑ q, clockTerm f m k h o r T q) := by
  rw [trial_fubini (int_component f m k h o v r τ T hf hv hr hτ hT)]
  simp only [clockTerm_eq, mul_sum]

end CasterGTR.History
