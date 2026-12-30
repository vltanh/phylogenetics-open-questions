module
public import StretchRates.Words
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem labels (ρ : ℝ) (w : I → ℝ) (L : A → I → ℝ) (n : ℕ) (xs : Fin n → A) :
    segProb ρ (segment w L) (List.ofFn xs) =
      ∑ r : Fin n → I, ρ * (1-ρ)^(n-1) * ∏ i, w (r i) * L (xs i) (r i) := by
  rw [segProb,List.length_ofFn,List.map_ofFn,List.prod_ofFn,← mul_sum]
  congr 1
  exact Fintype.prod_sum (fun i j => w j * L (xs i) j)

theorem gap_sum (q : ℝ) (n : ℕ) (lo : 0 ≤ q) (hi : q < 1) :
    HasSum (fun z : Fin n → ℕ => ∏ i, q^(z i)) ((1-q)⁻¹ ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have one := hasSum_geometric_of_lt_one lo hi
    have sum := one.mul ih (one.summable.mul_of_nonneg ih.summable
      (fun _ => pow_nonneg lo _) (fun z => prod_nonneg fun _ _ => pow_nonneg lo _))
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    simpa only [Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv,Equiv.coe_fn_mk,
      Fin.cons_zero,Fin.cons_succ,pow_succ'] using sum

theorem invisible (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1)
    (f : A → ℝ) (xs : List A) (live : xs ≠ []) :
    HasSum (fun z : Fin (xs.length+1) → ℕ =>
      ρ * (1-ρ)^(xs.length + (∑ i, z i) - 1) * e^(∑ i, z i) * (xs.map f).prod)
      (visible ρ e f xs) := by
  have small : (1-ρ)*e < 1 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr cap) hi).trans_lt (by linarith)
  have h := (gap_sum ((1-ρ)*e) (xs.length+1)
    (mul_nonneg (sub_nonneg.mpr cap) lo) small).mul_left (segProb ρ f xs)
  rw [visible,div_eq_mul_inv,← inv_pow]
  convert h using 1
  funext z
  have pos := List.length_pos_iff.mpr live
  rw [show xs.length + (∑ i, z i) - 1 = xs.length-1 + (∑ i, z i) by omega,
    pow_add,prod_pow_eq_pow_sum,mul_pow,segProb]
  ring

theorem no_columns (ρ e : ℝ) (hr : 0 < ρ) (cap : ρ ≤ 1) (lo : 0 ≤ e) (hi : e ≤ 1) :
    HasSum (fun n : ℕ => ρ * (1-ρ)^n * e^(n+1)) (ρ * e / (1-(1-ρ)*e)) := by
  have small : (1-ρ)*e < 1 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr cap) hi).trans_lt (by linarith)
  rw [div_eq_mul_inv]
  convert (hasSum_geometric_of_lt_one (mul_nonneg (sub_nonneg.mpr cap) lo) small).mul_left
    (ρ * e) using 1
  funext n
  rw [mul_pow,pow_succ]
  ring

end StretchRates
