module

public import FixedTierMixing.Warm

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:warm` -/
theorem warm_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (R H h : ℝ) (hr : 0 < R) (hh : 0 < H) (hc : 0 < h)
    (high : ∀ x, μ x ≤ H) (hold : ∀ x, h ≤ P x x)
    (bound : ∀ f, ∃ c : ℝ, H * (∑ x, (f x - c)^2) ≤ R * energy P μ f)
    (s t : ℕ) (hs : 2 * R / h ≤ s) (x : V) (ε : ℝ) (he : 0 < ε)
    (ht : R / h * Real.log (1 / (4 * H * ε^2)) ≤ t) :
    tv P μ (s+t) x ≤ ε := by
  have comp : Comparison P μ R := by
    intro f
    obtain ⟨c,hf⟩ := bound f
    refine ⟨c, le_trans ?_ hf⟩
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (high y) (sq_nonneg _)
  have norm : second μ (error P μ (s+t) x) ≤ Real.exp (-(t : ℝ) * h / R) / H := by
    rw [show -(t : ℝ) * h / R = (t : ℝ) * (-(h / R)) by ring,Real.exp_natCast_mul]
    clear ht
    induction t with
    | zero =>
      rw [pow_zero, add_zero, le_div_iff₀ hh, mul_comm]
      exact density_burn P μ p total R H h hr hh hc hold bound s hs x
    | succ t ih =>
      rw [Nat.add_succ, evolve p,pow_succ',mul_div_assoc]
      have step : 1 - h / R ≤ Real.exp (-(h / R)) := by
        linarith [Real.add_one_le_exp (-(h / R))]
      exact (contract p hold comp hr hc.le _ (error_zero p total _ x)).trans
        ((mul_le_mul_of_nonneg_right step (second_nonneg p _)).trans
          (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le))
  have hlog : -(t : ℝ) * h / R ≤ Real.log (4 * H * ε^2) := by
    rw [one_div,Real.log_inv] at ht
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at ht
    rw [div_le_iff₀ hr]
    linarith
  have hsq := ((tv_second p total (s+t) x).trans norm).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlog) hh.le)
  rw [Real.exp_log (by positivity), show 4 * H * ε^2 / H = 4 * ε^2 by field_simp] at hsq
  nlinarith

end FixedTierMixing.Proof
