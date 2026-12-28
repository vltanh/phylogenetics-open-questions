module
public import CherryCuts.Marker
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

theorem base : 0 < invBase ∧ 2*invBase ≤ 1 ∧ 2*invBase + 2*invBase^2 = 1 := by
  have u := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p : (0:ℝ) < 1 + Real.sqrt 3 := by positivity
  unfold invBase
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ p]
    nlinarith [Real.sqrt_nonneg (3:ℝ)]
  · field_simp
    nlinarith

theorem overlapRate {L : Type*} (D : Overlap L) :
    2*invBase + (total D.pay : ℝ)*invBase^3 +
      (6-(total D.pay : ℝ))*2*invBase^4 ≤ 1 := by
  obtain ⟨p,s,e⟩ := base
  have b : (total D.pay : ℝ) ≤ 4 := by exact_mod_cast paid D
  have z : 2*invBase + 4*invBase^3 + 4*invBase^4 = 1 := by
    linear_combination (1+2*invBase^2)*e
  have g : 0 ≤ (4-(total D.pay : ℝ)) * invBase^3 * (1-2*invBase) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  linarith

theorem pathRate : 2*invBase + invBase^2 + 2*invBase^3 ≤ 1 := by
  obtain ⟨p,s,e⟩ := base
  nlinarith [mul_le_mul_of_nonneg_right s (sq_nonneg invBase)]

theorem longRate (t : ℕ) (large : 4 ≤ t) : Core.rate invBase t ≤ 1 := by
  obtain ⟨p,s,e⟩ := base
  induction t, large using Nat.le_induction with
  | base =>
    norm_num [Core.rate]
    nlinarith [mul_le_mul_of_nonneg_right s (sq_nonneg invBase)]
  | succ n hn ih =>
    unfold Core.rate at *
    rw [Nat.add_sub_cancel,show invBase ^ n = invBase ^ (n-1)*invBase by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    push_cast
    have h : (n:ℝ) ≥ 4 := by exact_mod_cast hn
    have w : ((n:ℝ)+1)*invBase ≤ n := by nlinarith
    linarith [mul_le_mul_of_nonneg_right w (show 0 ≤ invBase^(n-1) by positivity)]

theorem journal :
    let x := (2.846:ℝ)⁻¹
    let y := (2.4634:ℝ)⁻¹
    2*x+x^2+4*x^3 < 1 ∧ 2*y+2*y^3+2*y^4 < 1 ∧ 1+Real.sqrt 3 < 2.846 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num
  nlinarith

end CherryCuts
