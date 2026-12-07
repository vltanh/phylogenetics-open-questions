module
public import VariableCovarion.Main
import all VariableCovarion.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public noncomputable section

open Finset Matrix
open scoped BigOperators

namespace VariableCovarion

variable {H A : Type} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]

theorem hidden_generator_projection (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) :
    jointGenerator s d r * forgetSymbol = (forgetSymbol : Matrix (H × A) H ℝ) * s := by
  ext ⟨i,x⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    (∑ k : H, ∑ y : A, jointGenerator s d r (i,x) (k,y) * forgetSymbol (k,y) j) =
        ∑ k : H, if k = j then ∑ y : A, jointGenerator s d r (i,x) (k,y) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = j <;> simp [forgetSymbol, hk]
    _ = ∑ y : A, jointGenerator s d r (i,x) (j,y) := by simp
    _ = ∑ k : H, forgetSymbol (i,x) k * s k j := by
      rw [show (∑ k : H, forgetSymbol (i,x) k * s k j) = s i j by
        simp [forgetSymbol, ite_mul]]
      by_cases hij : i = j
      · subst j
        simp [jointGenerator, switchLift, Finset.sum_add_distrib, ← Finset.mul_sum, hr.2 x]
      · simp [jointGenerator, switchLift, hij]

theorem hidden_power_projection (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) (n : ℕ) :
    jointGenerator s d r ^ n * forgetSymbol =
      (forgetSymbol : Matrix (H × A) H ℝ) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, hidden_generator_projection s d r hr,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

private theorem membership_row (active : Finset H) (inactive : H) (renewal : H → ℝ)
    (f g : ℝ) (hinactive : inactive ∉ active) (hrenew : probabilityRow renewal)
    (hsupported : ∀ i, i ∉ active → renewal i = 0) (i : H) :
    (∑ j ∈ active, membershipPulse active inactive renewal f g i j) =
      (if i ∈ active then 1 - g else f) := by
  have htotal : ∑ j ∈ active, renewal j = 1 := by
    rw [← hrenew.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hsupported j hj
  by_cases hi : i ∈ active
  · simp only [membershipPulse, ite_eq_left hi, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hi, hinactive]
  · simp only [membershipPulse, ite_eq_right hi, Finset.sum_add_distrib, ← Finset.mul_sum, htotal]
    simp [Finset.sum_ite_eq, hi]

theorem membership_change (active : Finset H) (inactive : H) (renewal h : H → ℝ)
    (f g : ℝ) (hinactive : inactive ∉ active) (hrenew : probabilityRow renewal)
    (hsupported : ∀ i, i ∉ active → renewal i = 0) (hh : probabilityRow h) :
    eligibility active (vecMul h (membershipPulse active inactive renewal f g)) =
      (1-g) * eligibility active h + f * (1-eligibility active h) := by
  unfold eligibility
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, membership_row active inactive renewal f g hinactive hrenew hsupported,
    mul_ite, Finset.sum_ite, ← Finset.sum_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcompl : (∑ i ∈ Finset.univ.filter (· ∉ active), h i) =
      1 - ∑ i ∈ active, h i := by
    rw [← hh.2]
    exact eq_sub_of_add_eq' (by
      simpa [Finset.sum_add_distrib, Finset.filter_mem_eq_inter] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ active) h))
  rw [hcompl]
  ring

theorem redraw_generator (speed : ℝ) (rho : H → ℝ) (hs : 0 ≤ speed)
    (hrho : probabilityRow rho) : generator (redraw speed rho) := by
  classical
  constructor
  · intro i j hij
    simpa [redraw, hij] using mul_nonneg hs (hrho.1 j)
  · intro i
    simp [redraw, ← Finset.mul_sum, Finset.sum_sub_distrib, hrho.2]

omit [DecidableEq H] in
theorem arrival_calibration (u : ℝ) (h₀ h₁ : H → ℝ)
    (hu : u < 1) (h₀row : probabilityRow h₀) (h₁row : probabilityRow h₁)
    (reach : ∀ i, u * h₀ i ≤ h₁ i) :
    let target := fun i => (h₁ i - u * h₀ i) / (1 - u)
    probabilityRow target ∧ (∀ i, u * h₀ i + (1 - u) * target i = h₁ i) := by
  have hp : 0 < 1 - u := sub_pos.mpr hu
  refine ⟨⟨fun i => div_nonneg (sub_nonneg.mpr (reach i)) hp.le, ?_⟩, fun i => ?_⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h₀row.2, h₁row.2, mul_one]
    exact mul_inv_cancel₀ hp.ne'
  · field_simp
    ring

end VariableCovarion
