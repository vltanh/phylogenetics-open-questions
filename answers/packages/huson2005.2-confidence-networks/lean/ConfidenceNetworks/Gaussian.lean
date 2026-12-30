module

public import ConfidenceNetworks.Defs
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

def entries (L : StrongDual ℝ (Fin p → ℝ)) (j : Fin p) : ℝ :=
  L (Pi.single j 1)

theorem linear_entries (L : StrongDual ℝ (Fin p → ℝ)) (x : Fin p → ℝ) :
    L x = ∑ j, entries L j * x j := by
  calc
    L x = ∑ j, L (Pi.single j (x j)) := by rw [← map_sum, univ_sum_single]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      have e : (Pi.single j (x j) : Fin p → ℝ) = x j • Pi.single j (1 : ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul, mul_comm]
      rfl

variable {μ : Measure Ω} {Z : Ω → Readings n p}
    {s : Covariance p}
    (h : PrecisionGaussian μ Z (fun _ => 0) s (fun _ => 1))

include h

theorem one_row_cf (b : Fin n) (g : Fin p → ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((∑ j, g j * Z ω b j : ℝ) : ℂ)) ∂μ) =
      Complex.exp ((-covarianceForm s g / 2 : ℝ) : ℂ) := by
  have h1 := h.2.2.2.2.2 (fun i => if i = b then g else 0)
  have eq (i : Fin n) : covarianceForm s (if i = b then g else 0) =
      if i = b then covarianceForm s g else 0 := by split <;> simp [covarianceForm]
  simpa only [eq, div_one, sub_zero, ite_apply, Pi.zero_apply, ite_mul, zero_mul,
    ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] using h1

theorem row_dual (b : Fin n) (L : StrongDual ℝ (Fin p → ℝ)) :
    charFunDual (μ.map fun ω => Z ω b) L =
      Complex.exp ((-covarianceForm s (entries L) / 2 : ℝ) : ℂ) := by
  have m : Measurable (fun ω => Z ω b) := measurable_pi_iff.mp h.1 b
  rw [charFunDual_apply, integral_map m.aemeasurable (by fun_prop), ← one_row_cf h b]
  simp only [linear_entries L, mul_comm]

variable [IsProbabilityMeasure μ]

theorem rows_identical (b d : Fin n) :
    (μ.map fun ω => Z ω b) = (μ.map fun ω => Z ω d) := by
  exact Measure.ext_of_charFunDual (funext fun L => (row_dual h b L).trans (row_dual h d L).symm)

theorem rows_independent : iIndepFun (fun b ω => Z ω b) μ := by
  apply (iIndepFun_iff_charFunDual_pi fun b => (measurable_pi_iff.mp h.1 b).aemeasurable).mpr
  intro L
  let G (i : Fin n) := L.comp (ContinuousLinearMap.single ℝ (fun _ => Fin p → ℝ) i)
  let g (i : Fin n) := entries (G i)
  have el (x : Readings n p) : L x = ∑ i, ∑ j, g i j * x i j := by
    calc
      L x = ∑ i, L (Pi.single i (x i)) := by rw [← map_sum, univ_sum_single]
      _ = _ := sum_congr rfl fun i _ => linear_entries (G i) (x i)
  have h1 := h.2.2.2.2.2 g
  have h2 : (∫ ω, Complex.exp (((∑ i, ∑ j, g i j * Z ω i j : ℝ) : ℂ) * Complex.I) ∂μ) =
      ∏ i, Complex.exp ((-covarianceForm s (g i) / 2 : ℝ) : ℂ) := by
    rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← sum_div, sum_neg_distrib]
    simpa only [sub_zero, div_one, mul_comm] using h1
  rw [charFunDual_apply, integral_map h.1.aemeasurable (by fun_prop)]
  simp only [el, row_dual h]
  exact h2

theorem scalar_normal (b : Fin n) (j : Fin p) :
    μ.map (fun ω => Z ω b j / Real.sqrt (s j j)) = gaussianReal 0 1 := by
  have m : Measurable (fun ω => Z ω b j / Real.sqrt (s j j)) :=
    ((measurable_pi_iff.mp (measurable_pi_iff.mp h.1 b) j)).div_const _
  have hdiag := h.2.2.2.2.1 j
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map m.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 := one_row_cf h b (Pi.single j (t / Real.sqrt (s j j)))
  have ec : covarianceForm s (Pi.single j (t / Real.sqrt (s j j))) = t^2 := by
    simp [covarianceForm, Pi.single_apply, ite_mul, mul_ite]
    field_simp
    rw [Real.sq_sqrt hdiag.le]
  rw [ec] at h1
  simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
  rw [show -((t : ℂ)^2 / 2) = ((-t^2 / 2 : ℝ) : ℂ) by push_cast; ring, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  push_cast
  ring_nf

end ConfidenceNetworks
