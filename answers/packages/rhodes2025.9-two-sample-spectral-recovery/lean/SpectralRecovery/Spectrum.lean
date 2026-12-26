import Mathlib

/-!
# Finite spectral uniqueness

These proofs use the Vandermonde theorem at the pinned Mathlib revision.
No coalescent-model assumption is encoded in this module: it is the analytic
identification step used after deriving the literal two-lineage density.
-/

noncomputable section

open scoped BigOperators

namespace SpectralRecovery

/-- The first `n` power moments determine coefficients at `n` distinct nodes. -/
theorem finite_power_coefficients_unique {n : ℕ} (x c : Fin n → ℝ)
    (hx : Function.Injective x)
    (hm : ∀ j : Fin n, (∑ i : Fin n, c i * x i ^ (j : ℕ)) = 0) :
    c = 0 := by
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx hm

/-- A finite sum with distinct real exponents cannot vanish on an open interval
unless every coefficient vanishes. The interval may be arbitrarily short. -/
theorem finite_exp_coefficients_unique {n : ℕ} (rates c : Fin n → ℝ)
    (hRates : Function.Injective rates) {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Ioo a b, (∑ i : Fin n, c i * Real.exp (rates i * t)) = 0) :
    c = 0 := by
  let h : ℝ := (b - a) / ((n : ℝ) + 1)
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hd
  have hscale : ((n : ℝ) + 1) * h = b - a := by
    dsimp [h]
    field_simp [ne_of_gt hd] <;> ring
  let x : Fin n → ℝ := fun i => Real.exp (rates i * h)
  let w : Fin n → ℝ := fun i => c i * Real.exp (rates i * (a + h))
  have hx : Function.Injective x := by
    intro i j hij
    apply hRates
    have he : rates i * h = rates j * h := Real.exp_injective hij
    exact mul_right_cancel₀ (ne_of_gt hh) he
  have hw : w = 0 := by
    apply finite_power_coefficients_unique x w hx
    intro j
    let t : ℝ := a + h + (j : ℕ) * h
    have hj : ((j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := by positivity
    have ht : t ∈ Set.Ioo a b := by
      constructor
      · dsimp [t]
        nlinarith [mul_nonneg hj0 hh.le]
      · have hlt := mul_lt_mul_of_pos_right
          (show ((j : ℕ) : ℝ) + 1 < (n : ℝ) + 1 by linarith) hh
        dsimp [t]
        nlinarith
    calc
      (∑ i : Fin n, w i * x i ^ (j : ℕ)) =
          ∑ i : Fin n, c i * Real.exp (rates i * t) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w, x, t]
        rw [show rates i * (a + h + (j : ℕ) * h) =
            rates i * (a + h) + (j : ℕ) * (rates i * h) by ring,
          Real.exp_add, Real.exp_natCast_mul]
        ring
      _ = 0 := hf t ht
  funext i
  have hi : c i * Real.exp (rates i * (a + h)) = 0 := congrFun hw i
  exact (mul_eq_zero.mp hi).resolve_right (Real.exp_ne_zero _)

/-- The same uniqueness statement for any finite index type. -/
theorem finite_exp_coefficients_unique_fintype {ι : Type*} [Fintype ι]
    (rates c : ι → ℝ) (hRates : Function.Injective rates) {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Ioo a b, (∑ i : ι, c i * Real.exp (rates i * t)) = 0) :
    c = 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hz : (fun j => c (e.symm j)) = 0 := by
    apply finite_exp_coefficients_unique (fun j => rates (e.symm j))
      (fun j => c (e.symm j)) (hRates.comp e.symm.injective) hab
    intro t ht
    calc
      (∑ j : Fin (Fintype.card ι),
          c (e.symm j) * Real.exp (rates (e.symm j) * t)) =
          ∑ i : ι, c i * Real.exp (rates i * t) :=
        e.symm.sum_comp (fun i => c i * Real.exp (rates i * t))
      _ = 0 := hf t ht
  funext i
  simpa using congrFun hz (e i)

/-- Three distinct exponential rates cannot have all first three moment jumps
zero unless the entire jump coefficient vector is zero. -/
theorem three_rate_jump_unique (rates c : Fin 3 → ℝ)
    (hRates : Function.Injective rates)
    (h0 : (∑ i : Fin 3, c i) = 0)
    (h1 : (∑ i : Fin 3, c i * rates i) = 0)
    (h2 : (∑ i : Fin 3, c i * rates i ^ 2) = 0) : c = 0 := by
  apply finite_power_coefficients_unique rates c hRates
  intro j
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

end SpectralRecovery
