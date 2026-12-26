module

public import CalibratedAges.Defs
public import CalibratedAges.DetExp

public section

open scoped BigOperators

namespace CalibratedAges

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem pair_entries (π : n → ℝ) (P : Matrix n n ℝ) (i j : n) :
    pairJoint π P i j = ∑ x, π x * P x i * P x j := by
  unfold pairJoint
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem pair_determinant (π : n → ℝ) (P : Matrix n n ℝ) :
    (pairJoint π P).det = (∏ i, π i) * P.det ^ 2 := by
  simp [pairJoint, Matrix.det_mul]
  ring

private theorem pair_symmetric (π : n → ℝ) (P : Matrix n n ℝ) (i j : n) :
    pairJoint π P i j = pairJoint π P j i := by
  rw [pair_entries, pair_entries]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem pair_marginals (π : n → ℝ) (P : Matrix n n ℝ) (h : stationaryKernel π P) :
    (∀ i, rowMass (pairJoint π P) i = π i) ∧
      (∀ i, colMass (pairJoint π P) i = π i) := by
  have row (i : n) : rowMass (pairJoint π P) i = π i := by
    unfold rowMass
    simp_rw [pair_entries]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h.1, mul_one]
    exact h.2 i
  exact ⟨row, fun i => by
    unfold colMass
    simp_rw [show ∀ j, pairJoint π P j i = pairJoint π P i j from fun j => pair_symmetric π P j i]
    exact row i⟩

theorem distance_margin_ratio (J : Matrix n n ℝ)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    pairDistance J =
      Real.log (((∏ i, rowMass J i) * ∏ j, colMass J j) / J.det ^ 2) / 8 := by
  have hr' : 0 < ∏ i, rowMass J i := Finset.prod_pos fun i _ => hr i
  have hc' : 0 < ∏ i, colMass J i := Finset.prod_pos fun i _ => hc i
  unfold pairDistance
  rw [Real.log_div (mul_pos hr' hc').ne' (pow_ne_zero _ hd.ne'),
    Real.log_mul hr'.ne' hc'.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hc i).ne'), Real.log_pow]
  ring

theorem clock_distance_formula (π : n → ℝ) (Q : Matrix n n ℝ) (age : ℝ)
    (hπ : ∀ i, 0 < π i) (stationary : stationaryKernel π (substitutionKernel Q age)) :
    clockDistance π Q age = -(age * Q.trace) / 2 := by
  have hmass : 0 < ∏ i, π i := Finset.prod_pos fun i _ => hπ i
  have hd : (substitutionKernel Q age).det = Real.exp (age * Q.trace) :=
    determinant_exponential Q age
  obtain ⟨hr, hc⟩ := pair_marginals π (substitutionKernel Q age) stationary
  unfold clockDistance pairDistance
  simp_rw [hr, hc]
  rw [pair_determinant, hd, Real.log_mul hmass.ne' (pow_ne_zero _ (Real.exp_ne_zero _)),
    Real.log_prod (fun i _ => (hπ i).ne'), Real.log_pow, Real.log_exp]
  ring

theorem mean_equal_distance {P : Type} (pairs : Finset P) (hpair : pairs.Nonempty)
    (D : P → ℝ) (d : ℝ) (h : ∀ p ∈ pairs, D p = d) : meanDistance pairs D = d := by
  unfold meanDistance
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hn : (pairs.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hpair)
  exact (mul_div_cancel_left₀ d hn)

theorem calibrated_clock_age (π : n → ℝ) (Q : Matrix n n ℝ) (age referenceAge : ℝ)
    (hπ : ∀ i, 0 < π i) (hq : Q.trace < 0) (h₀ : 0 < referenceAge)
    (h : stationaryKernel π (substitutionKernel Q age))
    (hRef : stationaryKernel π (substitutionKernel Q referenceAge)) :
    0 < clockDistance π Q referenceAge ∧
      datedAge referenceAge (clockDistance π Q age) (clockDistance π Q referenceAge) = age := by
  rw [clock_distance_formula π Q age hπ h, clock_distance_formula π Q referenceAge hπ hRef]
  refine ⟨div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg h₀ hq)) (by norm_num), ?_⟩
  unfold datedAge
  field_simp [h₀.ne', hq.ne]

theorem common_exit_trace (rate : ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (zeroDiagonal : ∀ i, R i i = 0) :
    (rate • (R - 1)).trace = -4 * rate := by
  simp [Matrix.trace, Matrix.smul_apply, Matrix.sub_apply, zeroDiagonal]

theorem common_exit_distance (π : Fin 4 → ℝ) (rate age : ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (zeroDiagonal : ∀ i, R i i = 0)
    (hπ : ∀ i, 0 < π i)
    (stationary : stationaryKernel π (substitutionKernel (rate • (R - 1)) age)) :
    clockDistance π (rate • (R - 1)) age = 2 * rate * age := by
  rw [clock_distance_formula _ _ _ hπ stationary, common_exit_trace rate R zeroDiagonal]
  ring

end

end CalibratedAges
