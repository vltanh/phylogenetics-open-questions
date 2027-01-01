module

public import CasterGTR.FullTree
public import Mathlib.LinearAlgebra.Matrix.Trace
import Caster.Foundations.SiteLawAux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-! # Strict decrease of every positively weighted return probability -/

@[expose] public noncomputable section

open Finset Phylogenetics Caster Wastral MeasureTheory

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {π : α → ℝ} {Q : Matrix α α ℝ}

private def energy (π : α → ℝ) (Q : Matrix α α ℝ) (f : α → ℝ) : ℝ :=
  ∑ j, ∑ k, π j * Q j k * (f j - f k)^2

omit [DecidableEq α] in
private theorem energy_id (hQ : IsRateMatrix Q) (hr : IsReversible π Q) (f : α → ℝ) :
    energy π Q f = -2 * ∑ j, π j * f j * ∑ k, Q j k * f k := by
  have h1 : (∑ j, ∑ k, π j * Q j k * (f j)^2) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [← sum_mul, ← mul_sum, hQ.row_sum, mul_zero, zero_mul]
  have h2 : (∑ j, ∑ k, π j * Q j k * (f k)^2) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← sum_mul, stationary hQ hr, zero_mul]
  calc
    energy π Q f = (∑ j, ∑ k, π j * Q j k * (f j)^2) +
        (∑ j, ∑ k, π j * Q j k * (f k)^2) -
        2 * ∑ j, π j * f j * ∑ k, Q j k * f k := by
      simp only [energy, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    _ = _ := by rw [h1, h2]; ring

omit [DecidableEq α] in
private theorem energy_nonneg (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (f : α → ℝ) (j k : α) : 0 ≤ π j * Q j k * (f j - f k)^2 := by
  by_cases e : j = k
  · simp [e]
  exact mul_nonneg (mul_nonneg (hπ j).le (hQ.nonneg _ _ e)) (sq_nonneg _)

private theorem rows_ne (Q : Matrix α α ℝ) (t : ℝ) {j k : α} (h : j ≠ k) :
    ∃ i, transition Q t j i ≠ transition Q t k i := by
  by_contra! e
  have hi : transition Q t * transition Q (-t) = 1 := by
    unfold transition
    rw [← Matrix.exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have a : (transition Q t * transition Q (-t)) j j =
      (transition Q t * transition Q (-t)) k j := by
    simp only [Matrix.mul_apply, e]
  simp [hi, h.symm] at a

def wtrace (a : α → ℝ) (Q : Matrix α α ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * transition Q t i i

private theorem trace_deriv_neg (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) (hn : ∃ i j, i ≠ j ∧ 0 < Q i j)
    {a : α → ℝ} (ha : ∀ i, 0 < a i) (t : ℝ) :
    ∑ i, a i * (transition Q t * Q) i i < 0 := by
  let P := transition Q (t/2)
  have hp : transition Q t = P * P := by
    unfold P transition
    rw [← Matrix.exp_add_smul, add_halves]
  have diag (i : α) : (P * (Q * P)) i i =
      -(energy π Q (fun j => P j i) / (2 * π i)) := by
    rw [energy_id hQ hr]
    have h : π i * (P * (Q * P)) i i = ∑ j, π j * P j i * ∑ k, Q j k * P k i := by
      rw [Matrix.mul_apply, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Matrix.mul_apply, show π i * P i j = π j * P j i from
        siteLaw_reversible hr _ _ _]
    have := hπ i
    field_simp
    linarith
  have hc : Q * P = P * Q := ((Commute.refl Q).smul_right (t/2)).exp_right
  rw [hp, Matrix.mul_assoc, ← hc]
  simp_rw [diag, mul_neg, sum_neg_distrib, neg_lt_zero]
  obtain ⟨j, k, hjk, hpos⟩ := hn
  obtain ⟨i, hi⟩ := rows_ne Q (t/2) hjk
  have hE (i : α) := energy_nonneg hπ hQ (fun j => P j i)
  refine sum_pos' (fun i _ => mul_nonneg (ha i).le (div_nonneg
    (sum_nonneg fun j _ => sum_nonneg fun k _ => hE i j k) (by have := hπ i; positivity)))
    ⟨i, mem_univ _, mul_pos (ha i) (div_pos ?_ (by have := hπ i; positivity))⟩
  refine sum_pos' (fun j _ => sum_nonneg fun k _ => hE i j k) ⟨j, mem_univ _, ?_⟩
  refine sum_pos' (fun k _ => hE i j k) ⟨k, mem_univ _, ?_⟩
  exact mul_pos (mul_pos (hπ j) hpos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))

/-- Apply reversibility halfway along the edge. Invertibility separates
the rows joined by any positive rate. -/
theorem wtrace_strictAnti (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hr : IsReversible π Q) (hn : ∃ i j, i ≠ j ∧ 0 < Q i j)
    {a : α → ℝ} (ha : ∀ i, 0 < a i) : StrictAnti (wtrace a Q) := by
  apply strictAnti_of_deriv_neg
  intro t
  have hd : HasDerivAt (wtrace a Q) (∑ i, a i * (transition Q t * Q) i i) t := by
    open scoped Matrix.Norms.Operator in
    refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.const_mul (a i) ?_)
    open scoped Matrix.Norms.Operator in
    exact (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const Q t)
  rw [hd.deriv]
  exact trace_deriv_neg hπ hQ hr hn ha t

theorem wtrace_bound (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t)
    {a : α → ℝ} (ha : ∀ i, 0 < a i) :
    0 ≤ wtrace a Q t ∧ wtrace a Q t ≤ ∑ i, a i := by
  have hp (i j : α) : 0 ≤ transition Q t i j := Matrix.exp_smul_nonneg hQ.nonneg ht i j
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ha i).le (hp i i), sum_le_sum fun i _ => ?_⟩
  exact mul_le_of_le_one_right (ha i).le
    ((single_le_sum (fun j _ => hp i j) (mem_univ i)).trans_eq (cons_transition_row hQ t i))

end CasterGTR
