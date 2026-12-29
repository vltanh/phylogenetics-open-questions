module

public import FixedTierMixing.Decay

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:decay` -/
theorem tv_decay {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (A h : ℝ) (comp : Comparison P μ A) (a : 0 < A) (b : 0 ≤ h)
    (hold : ∀ x, h ≤ P x x) (t : ℕ) (x : V) :
    4 * μ x * (tv P μ t x)^2 ≤ Real.exp (-(t : ℝ) * h / A) := by
  have norm : second μ (error P μ t x) ≤ Real.exp (-(t : ℝ) * h / A) / μ x := by
    rw [show -(t : ℝ) * h / A = (t : ℝ) * (-(h / A)) by ring,Real.exp_natCast_mul]
    induction t with
    | zero => rw [pow_zero]; exact initial p total x
    | succ t ih =>
      rw [evolve p,pow_succ',mul_div_assoc]
      have step : 1 - h / A ≤ Real.exp (-(h / A)) := by
        linarith [Real.add_one_le_exp (-(h / A))]
      exact (contract p hold comp a b _ (error_zero p total t x)).trans
        ((mul_le_mul_of_nonneg_right step (second_nonneg p _)).trans
          (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le))
  rw [mul_right_comm]
  exact (le_div_iff₀ (p.full x)).mp ((tv_second p total t x).trans norm)

/-- `thm:decay` -/
theorem tv_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (A h ε : ℝ) (comp : Comparison P μ A) (a : 0 < A) (b : 0 < h) (e : 0 < ε)
    (hold : ∀ x, h ≤ P x x) (t : ℕ) (x : V)
    (time : A / h * Real.log (1 / (4 * μ x * ε^2)) ≤ t) :
    tv P μ t x ≤ ε := by
  have hx := p.full x
  have ht : -(t : ℝ) * h / A ≤ Real.log (4 * μ x * ε^2) := by
    rw [one_div,Real.log_inv] at time
    rw [div_mul_eq_mul_div,div_le_iff₀ b] at time
    rw [div_le_iff₀ a]
    linarith
  have hsq := (tv_decay P μ p total A h comp a b.le hold t x).trans (Real.exp_le_exp.mpr ht)
  rw [Real.exp_log (by positivity)] at hsq
  have := le_of_mul_le_mul_left hsq (by positivity)
  nlinarith

end FixedTierMixing.Proof
