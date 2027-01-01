module

public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A necessary margin for independent repeated comparisons

If the mean contrast is nonpositive, a strict win implies a nonnegative
centered sum. The central limit theorem bounds the limiting chance of this
event by one half unless the score is constant, when a strict win is impossible.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace CasterGTR

private theorem gaussian_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ici 0) ≤ 1 / 2 := by
  let μ := gaussianReal 0 v
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have hneg : μ.map (-id) = μ := by
    simpa only [neg_zero] using (gaussianReal_neg (HasLaw.id (μ := μ))).map_eq
  have hsym : μ (Set.Ici 0) = μ (Set.Iio 0) := by
    rw [← measure_congr Ioi_ae_eq_Ici]
    nth_rw 1 [← hneg]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    simp [Set.preimage, Set.Iio]
  have h := measure_add_measure_compl (μ := μ) (s := Set.Ici 0) measurableSet_Ici
  rw [Set.compl_Ici, ← hsym, measure_univ] at h
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
  exact h.le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- Even strict wins with limiting upper probability above one half
require positive expectation under independent draws of a common law. -/
theorem limsup_wins_le_half (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hmean : ∫ ω, X 0 ω ∂P ≤ 0) :
    limsup (fun n => P {ω | 0 < ∑ i ∈ range n, X i ω}) atTop ≤ 1 / 2 := by
  by_cases hv : Var[X 0; P] = 0
  · have hc (i : ℕ) : ∀ᵐ ω ∂P, X i ω ≤ 0 := by
      have hi := ae_eq_integral_of_variance_eq_zero ((hid i).memLp_iff.mpr hX)
        (by rwa [(hid i).variance_eq])
      rw [(hid i).integral_eq] at hi
      filter_upwards [hi] with ω hω
      exact hω.trans_le hmean
    have hz (n : ℕ) : P {ω | 0 < ∑ i ∈ range n, X i ω} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [ae_all_iff.mpr hc] with ω hω
      exact not_lt.mpr (sum_nonpos fun i _ => hω i)
    simp [hz]
  let μ := gaussianReal 0 Var[X 0; P].toNNReal
  let s := fun (n : ℕ) ω => (√n)⁻¹ * (∑ i ∈ range n, X i ω - n * (∫ ω, X 0 ω ∂P))
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := μ)) hX hindep hid
  have hlim : limsup (fun n => (P.map (s n)) (Set.Ici 0)) atTop ≤ μ (Set.Ici 0) := by
    simpa only [Measure.map_id] using!
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hclt.tendsto (isClosed_Ici (a := 0))
  refine le_trans (limsup_le_limsup ?_) (hlim.trans (gaussian_half ?_))
  · refine Eventually.of_forall fun n => ?_
    rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Ici]
    apply measure_mono
    intro ω hω
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hmean).trans
        (le_of_lt hω)))
  · exact (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv))).ne'

/-- Consistency in probability of a strict score comparison forces
a strict population gap. -/
theorem mean_pos_of_wins (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hwin : Tendsto (fun n => P {ω | 0 < ∑ i ∈ range n, X i ω}) atTop (𝓝 1)) :
    0 < ∫ ω, X 0 ω ∂P := by
  by_contra! hmean
  have h := limsup_wins_le_half hX hindep hid hmean
  rw [hwin.limsup_eq, ENNReal.le_div_iff_mul_le (by simp) (by simp)] at h
  norm_num at h

end CasterGTR
