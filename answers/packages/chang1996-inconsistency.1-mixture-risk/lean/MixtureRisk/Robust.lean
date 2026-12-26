module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem transport (p P Q W : I → ℝ) (ε g c : ℝ)
    (hp : law p) (hP : law P) (mass : ∀ i, (1-ε)*p i ≤ P i)
    (le : ε ≤ 1) (lo : 0 < c) (lW : ∀ i, c ≤ W i)
    (rangeQ : ∀ i, Q i ∈ Set.Ioc (0:ℝ) 1)
    (gap : score p Q + g ≤ score p W)
    (cost : 0 < (1-ε)*g + ε*Real.log c) :
    score P Q < score P W := by
  have total : ∑ i, (P i - (1-ε)*p i) = ε := by
    rw [sum_sub_distrib, ← mul_sum, hp.2, hP.2]
    ring
  have extra : ε * Real.log c ≤
      score P W - score P Q - (1-ε)*(score p W - score p Q) := by
    calc
      _ = ∑ i, (P i - (1-ε)*p i) * Real.log c := by rw [← sum_mul, total]
      _ ≤ _ := by
        unfold score mean
        simp only [← sum_sub_distrib, mul_sum]
        refine sum_le_sum fun i _ => ?_
        have bound : Real.log c ≤ Real.log (W i) - Real.log (Q i) := by
          linarith only [Real.log_le_log lo (lW i), Real.log_nonpos (rangeQ i).1.le (rangeQ i).2]
        linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr (mass i))]
  linarith only [extra, cost, mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr le)]

theorem eventual_mass (p : I → ℝ) (P : I → ℝ) (f : ℕ → I → ℝ)
    (ε : ℝ) (le : ε ≤ 1) (nn : ∀ n i, 0 ≤ f n i)
    (margin : ∀ i, 0 < p i → (1-ε)*p i < P i)
    (limit : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (P i))) :
    ∀ᶠ n in Filter.atTop, ∀ i, (1-ε)*p i ≤ f n i := by
  refine Filter.eventually_all.mpr fun i => ?_
  rcases lt_or_ge 0 (p i) with hi | hi
  · exact ((limit i).eventually (lt_mem_nhds (margin i hi))).mono fun _ h => le_of_lt h
  · exact Filter.Eventually.of_forall fun n =>
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) hi).trans (nn n i)

end MixtureRisk
