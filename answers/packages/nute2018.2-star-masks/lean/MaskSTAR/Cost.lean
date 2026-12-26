module
public import MaskSTAR.Coverage
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem burden (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (w : Finset α → Finset α → ℝ) (z : w U ∅ = 0) (pos : 0 < P U)
    (eq : ∀ B ⊆ U, response U P w B = target 1 B)
    (L : ℝ) (bd : ∀ B ⊆ U, B ≠ ∅ → |w U B| ≤ L) :
    1 ≤ P U * ((2^(U.card) - 1 : ℝ) * L) := by
  have e := complete U hu P w 1 eq
  have h := congrArg abs e
  rw [abs_mul, abs_of_pos pos, abs_neg, abs_one] at h
  calc
    1 = P U * |alt U (w U)| := h.symm
    _ ≤ P U * ((2^(U.card) - 1 : ℝ) * L) := by
      apply mul_le_mul_of_nonneg_left _ pos.le
      unfold alt
      calc
        _ ≤ ∑ B ∈ U.powerset, |(-1:ℝ)^B.card * w U B| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ U.powerset, (L - if B = ∅ then L else 0) := by
          apply sum_le_sum
          intro B hb
          by_cases b : B = ∅
          · simp [b,z]
          simpa [b, abs_mul, abs_pow] using bd B (mem_powerset.mp hb) b
        _ = _ := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_powerset]
          simp [sub_mul]

theorem budgetSharp (U : Finset α) (t : ℝ)
    (w : Finset α → ℝ) (zero : w ∅ = 0)
    (rest : ∀ B ⊆ U, B ≠ ∅ → w B = -(-1:ℝ)^B.card*t) :
    alt U w = -(2^U.card-1)*t := by
  calc
    alt U w = ∑ B ∈ U.powerset, ((if B = ∅ then t else 0) - t) := by
      apply sum_congr rfl
      intro B hb
      by_cases b : B = ∅
      · simp [b,zero]
      rw [rest B (mem_powerset.mp hb) b, ite_eq_right b]
      have sq : (-1:ℝ)^B.card * (-1:ℝ)^B.card = 1 := by
        rw [← mul_pow]
        simp
      linear_combination -t * sq
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_powerset]
      simp
      ring

end MaskSTAR
