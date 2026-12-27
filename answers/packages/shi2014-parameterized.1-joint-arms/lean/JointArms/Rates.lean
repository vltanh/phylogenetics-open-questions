module
public import JointArms.Overlap
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem parameters :
    2 < rate ∧ rate < (2.42 : ℝ) ∧ 2 * rate⁻¹ + (rate⁻¹)^2 = 1 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg 2
  have hr : 2 < rate := by unfold rate; nlinarith
  have pos : 0 < rate := by linarith
  refine ⟨hr,by unfold rate; nlinarith,?_⟩
  field_simp
  unfold rate
  nlinarith

theorem simple (r : ℝ) (h : 2 ≤ r) : r⁻¹ + r⁻¹ ≤ 1 := by
  have p : 0 < r := by linarith
  field_simp
  linarith

theorem rootedRate (d : ℕ) (h : 2 ≤ d) :
    2 * rate⁻¹ + (rate⁻¹)^d ≤ 1 := by
  obtain ⟨g,_,eq⟩ := parameters
  have a : 1 ≤ rate := by linarith
  exact (add_le_add le_rfl (pow_le_pow_of_le_one
    (inv_nonneg.mpr (by linarith : 0 ≤ rate)) (inv_le_one_of_one_le₀ a) h)).trans eq.le

theorem unrootedRate (t : ℕ) (h : 3 ≤ t) :
    2 * (3:ℝ)⁻¹ + t * ((3:ℝ)⁻¹)^(t-1) ≤ 1 := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t h ih =>
    have step : ((t:ℝ)+1) * (3:ℝ)⁻¹ ≤ t := by
      have : (3:ℝ) ≤ t := by exact_mod_cast h
      linarith
    have eq : ((3:ℝ)⁻¹)^t = (3:ℝ)⁻¹ * ((3:ℝ)⁻¹)^(t-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    rw [Nat.cast_succ,Nat.add_sub_cancel,eq,← mul_assoc]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right step (by positivity))).trans ih

theorem shortRate : (3:ℝ)⁻¹ + 2 * (3:ℝ)⁻¹ = 1 := by norm_num

theorem budgetShift (K : ℕ) (pos : 0 < K) (b : ℕ) :
    (b ≤ 1 + (K-1) ↔ b ≤ K) ∧ (2.42:ℝ)^(K-1) < 3^K := by
  refine ⟨by omega,?_⟩
  have p : (2.42:ℝ)^(K-1) ≤ 3^(K-1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact p.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem shiftWeight (r : ℝ) (hr : 1 ≤ r) (k d : ℕ) (le : d ≤ k) :
    r ^ (k-d) = r^k * r⁻¹^d := by
  have pos : 0 < r := by linarith
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity : r^d ≠ 0),← pow_add,Nat.sub_add_cancel le]

end JointArms
