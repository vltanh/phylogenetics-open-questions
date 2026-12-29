module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

private lemma weightedCS {X : Type} [Fintype X] (w f g : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (f x * g x))^2 ≤
    (∑ x, w x * (f x)^2) * (∑ x, w x * (g x)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x) * f x)
    (fun x => Real.sqrt (w x) * g x)
  have hx (x : X) : Real.sqrt (w x) * f x * (Real.sqrt (w x) * g x) = w x * (f x * g x) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x)]
  simp only [hx, mul_pow, Real.sq_sqrt (hw _)] at h
  exact h

theorem smoothingBound {X : Type} [Fintype X] (w f : X → ℝ) (L m : ℕ)
    (R ρ p q Δ : ℝ) (hL : 0 < L) (hm : L ≤ 2*m)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R)
    (hρ : |q - p| ≤ ρ) (hp : 1/4 ≤ p) (hp' : p ≤ 3/4)
    (Z : Fin m → X → ℝ)
    (horth : ∀ i j, ∑ x, w x * (Z i x * Z j x) = if i = j then p*(1-p) else 0)
    (hshift : ∀ i, Δ * (p*(1-p)) = (q - p) * ∑ x, w x * (f x * Z i x)) :
    |Δ| ≤ 4 * R * ρ / Real.sqrt L := by
  let v := p * (1-p)
  have hv : 1/8 ≤ v := by unfold v; nlinarith
  have vp : 0 < v := by linarith
  have hρ' := (abs_nonneg _).trans hρ
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hm' : (L : ℝ) ≤ 2*m := by exact_mod_cast hm
  have mp : (0 : ℝ) < m := by linarith
  let g (x : X) := ∑ i, Z i x
  have hg : ∑ x, w x * (g x)^2 = (m : ℝ) * v := by
    simp only [g, sq, sum_mul, mul_sum]
    rw [sum_comm]
    conv_lhs => enter [2,i]; rw [sum_comm]
    simp [horth, v]
  have eq : Δ * ((m : ℝ) * v) = (q-p) * ∑ x, w x * (f x * g x) := by
    simp only [g, mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, ← hshift]
    unfold v
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hr : ∑ x, w x * (f x)^2 ≤ R^2 := by
    calc
      _ ≤ ∑ x, w x * R^2 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) _) (hw x)
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  have co := weightedCS w f g hw
  rw [hg] at co
  have bound : Δ^2 * ((m : ℝ) * v) ≤ ρ^2 * R^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos mp vp)
    rw [mul_assoc, ← sq, ← mul_pow, eq, mul_pow, mul_assoc]
    exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ _)
      (co.trans (mul_le_mul_of_nonneg_right hr (by positivity))) (sq_nonneg _) (by positivity)
  have low : (L : ℝ) ≤ 16 * ((m : ℝ) * v) := by nlinarith
  rw [le_div_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, sq_abs, Real.sq_sqrt hL'.le]
  linarith only [bound, mul_le_mul_of_nonneg_left low (sq_nonneg Δ)]

end RandomClippedNJ
