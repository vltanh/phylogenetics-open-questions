module
public import CamusCollapse.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical
open MeasureTheory ProbabilityTheory

theorem oneTrial (f Z : Vector) (a g : ℝ) (hf : distribution f)
    (hb : ∀ i, a ≤ Z i ∧ Z i ≤ a + 2) (hg : 0 ≤ g) (hm : g ≤ ∑ i, f i * Z i) :
    ∑ i, f i * Real.exp (-g * Z i) ≤ Real.exp (-(g^2)/2) := by
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (f i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf.1 i), hf.2, ENNReal.ofReal_one])
  have law (X : Vector) : ∫ i, X i ∂P.toMeasure = ∑ i, f i * X i := by
    rw [P.integral_eq_sum]
    exact sum_congr rfl fun i _ => by
      simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hf.1 i), smul_eq_mul]
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (a := a) (b := a + 2)
    (measurable_of_finite Z).aemeasurable (Eventually.of_forall hb)).mgf_le (-g)
  rw [mgf, law, law] at bound
  norm_num [show a + 2 - a = 2 by ring] at bound
  simp only [← neg_mul] at bound
  let m := ∑ i, f i * Z i
  calc
    _ = Real.exp (-g*m) * ∑ i, f i * Real.exp (-g*(Z i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ (f i), ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (-g*m) * Real.exp (g^2/2) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold m
      linarith only [mul_le_mul_of_nonneg_left hm hg]

end CamusCollapse
