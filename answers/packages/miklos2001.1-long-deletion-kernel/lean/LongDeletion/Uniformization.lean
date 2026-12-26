module

public import LongDeletion.EventRates

public section

open scoped BigOperators

namespace LongDeletion

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem killed_row_nonpos (rates : Rates) (terminal : Bool) (marker : α) (K : ℕ)
    (x : State α K) : (∑ y, killedGenerator rates terminal marker K x y) ≤ 0 := by
  calc
    _ = -leaveRate rates x.val.length +
        ∑ y : State α K, if x = y then 0 else jumpRate rates terminal marker K x.val y.val := by
      have hdiag : (∑ y : State α K, if x = y then -leaveRate rates x.val.length else 0) =
          -leaveRate rates x.val.length := by
        exact (Finset.sum_ite_eq Finset.univ x (fun _ => -leaveRate rates x.val.length)).trans (by simp)
      rw [← hdiag, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp [killedGenerator, h]
    _ ≤ -leaveRate rates x.val.length +
        ∑ y : State α K, jumpRate rates terminal marker K x.val y.val := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro y _
      split
      · exact jump_rate_nonneg rates terminal marker K x.val y.val
      · exact le_rfl
    _ ≤ _ := by linarith [jump_row_le rates terminal marker K x.val]

/-- The finite step matrix loses only nonnegative mass to the killing boundary. -/
theorem uniform_step_substochastic (rates : Rates) (terminal : Bool) (marker : α) (K : ℕ) :
    (∀ x y, 0 ≤ uniformStep rates terminal marker K x y) ∧
      ∀ x, ∑ y, uniformStep rates terminal marker K x y ≤ 1 := by
  let ω := leaveRate rates K
  have hω : 0 < ω := leave_rate_pos rates K
  constructor
  · intro x y
    change 0 ≤ (1 + ω⁻¹ • killedGenerator rates terminal marker K) x y
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : x = y
    · subst y
      simp only [killedGenerator, ite_true, mul_neg]
      have hratio : ω⁻¹ * leaveRate rates x.val.length ≤ 1 := by
        calc
          _ ≤ ω⁻¹ * ω :=
            mul_le_mul_of_nonneg_left (leave_rate_monotone rates (state_length x)) (inv_nonneg.mpr hω.le)
          _ = 1 := inv_mul_cancel₀ hω.ne'
      linarith
    · simp only [h, ite_false, killedGenerator, zero_add]
      exact mul_nonneg (inv_nonneg.mpr hω.le) (jump_rate_nonneg rates terminal marker K x.val y.val)
  · intro x
    change (∑ y, (1 + ω⁻¹ • killedGenerator rates terminal marker K) x y) ≤ 1
    rw [show (∑ y : State α K, (1 + ω⁻¹ • killedGenerator rates terminal marker K) x y) =
        (∑ y : State α K, (1 : Matrix (State α K) (State α K) ℝ) x y) +
          ω⁻¹ * ∑ y, killedGenerator rates terminal marker K x y by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]]
    rw [show (∑ y : State α K, (1 : Matrix (State α K) (State α K) ℝ) x y) = 1 by
      simp only [Matrix.one_apply]
      exact (Finset.sum_ite_eq Finset.univ x (fun _ => (1 : ℝ))).trans (by simp)]
    have h := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hω.le)
      (killed_row_nonpos rates terminal marker K x)
    exact add_le_of_nonpos_right h

section Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

private def Substochastic (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j ≤ 1

private theorem substochastic_one : Substochastic (1 : Matrix S S ℝ) := by
  constructor
  · intro x y
    rw [Matrix.one_apply]
    split <;> norm_num
  · intro x
    simp [Matrix.one_apply]

omit [DecidableEq S] in
private theorem substochastic_mul {A B : Matrix S S ℝ}
    (hA : Substochastic A) (hB : Substochastic B) : Substochastic (A * B) := by
  refine ⟨fun x z => ?_, fun x => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hA.1 x y) (hB.1 y z)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hA.1 x y) (hB.2 y)).trans (hA.2 x)

private theorem substochastic_pow {A : Matrix S S ℝ}
    (hA : Substochastic A) (n : ℕ) : Substochastic (A ^ n) := by
  induction n with
  | zero => simpa using (substochastic_one : Substochastic (1 : Matrix S S ℝ))
  | succ n ih => simpa only [pow_succ] using substochastic_mul ih hA

end Matrix

private theorem poisson_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ poissonWeight a n := by
  unfold poissonWeight
  positivity

private theorem poisson_summable (a : ℝ) : Summable (poissonWeight a) := by
  change Summable (fun n : ℕ => Real.exp (-a) * a^n / (n.factorial : ℝ))
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial a).mul_left (Real.exp (-a))

private theorem poisson_sum (a : ℝ) : (∑' n, poissonWeight a n) = 1 := by
  have h : (∑' n : ℕ, a ^ n / (n.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [poissonWeight, mul_div_assoc, tsum_mul_left, h, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]

private theorem finite_term_bounds (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : List α) (j : ℕ) :
    0 ≤ finiteTerm rates terminal marker K t x y j ∧
      finiteTerm rates terminal marker K t x y j ≤ poissonWeight (t * leaveRate rates K) j := by
  have hprob := poisson_nonneg _ (mul_nonneg ht (leave_rate_pos rates K).le) j
  unfold finiteTerm
  split
  · rename_i hx
    split
    · rename_i hy
      have h := substochastic_pow (A := uniformStep rates terminal marker K)
        (uniform_step_substochastic rates terminal marker K) j
      have hle : ((uniformStep rates terminal marker K)^j) ⟨x, hx⟩ ⟨y, hy⟩ ≤ 1 :=
        (Finset.single_le_sum (fun z _ => h.1 ⟨x, hx⟩ z) (Finset.mem_univ ⟨y, hy⟩)).trans (h.2 _)
      exact ⟨mul_nonneg hprob (h.1 _ _), mul_le_of_le_one_right hprob hle⟩
    · exact ⟨le_rfl, hprob⟩
  · exact ⟨le_rfl, hprob⟩

/-- Each entry of the finite Poisson kernel belongs to the unit interval. -/
theorem finite_kernel_entry_bounds (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : List α) :
    0 ≤ finiteKernel rates terminal marker K t x y ∧
      finiteKernel rates terminal marker K t x y ≤ 1 := by
  let term := finiteTerm rates terminal marker K t x y
  let weight := poissonWeight (t * leaveRate rates K)
  have hnonneg (j : ℕ) : 0 ≤ term j := (finite_term_bounds rates terminal marker K t ht x y j).1
  have hbound (j : ℕ) : term j ≤ weight j := (finite_term_bounds rates terminal marker K t ht x y j).2
  have hs : Summable weight := poisson_summable _
  have hst := Summable.of_nonneg_of_le hnonneg hbound hs
  change 0 ≤ (∑' j, term j) ∧ (∑' j, term j) ≤ 1
  exact ⟨tsum_nonneg hnonneg, (Summable.tsum_le_tsum hbound hst hs).trans_eq (poisson_sum _)⟩

/-- The omitted entry mass is bounded by the Poisson tail for the finite killed generator. -/
theorem uniformizationTail (rates : Rates) (terminal : Bool) (marker : α) (K J : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (x y : List α) :
    let truncated := ∑ j ∈ Finset.range (J + 1), finiteTerm rates terminal marker K t x y j
    let visit := finiteKernel rates terminal marker K t x y
    truncated ≤ visit ∧
      visit - truncated ≤ 1 - ∑ j ∈ Finset.range (J + 1), poissonWeight (t * leaveRate rates K) j := by
  dsimp only
  let term := finiteTerm rates terminal marker K t x y
  let weight := poissonWeight (t * leaveRate rates K)
  have hnonneg (j : ℕ) : 0 ≤ term j := (finite_term_bounds rates terminal marker K t ht x y j).1
  have hbound (j : ℕ) : term j ≤ weight j := (finite_term_bounds rates terminal marker K t ht x y j).2
  have hs := poisson_summable (t * leaveRate rates K)
  have hst := Summable.of_nonneg_of_le hnonneg hbound hs
  unfold finiteKernel
  refine ⟨hst.sum_le_tsum _ fun j _ => hnonneg j, ?_⟩
  change (∑' j, term j) - (∑ j ∈ Finset.range (J + 1), term j) ≤
    1 - ∑ j ∈ Finset.range (J + 1), weight j
  have hsum := poisson_sum (t * leaveRate rates K)
  change (∑' j, weight j) = 1 at hsum
  rw [← hsum, ← hst.sum_add_tsum_nat_add (J + 1), ← hs.sum_add_tsum_nat_add (J + 1),
    add_sub_cancel_left, add_sub_cancel_left]
  exact Summable.tsum_le_tsum (fun i => hbound (i + (J + 1)))
    ((summable_nat_add_iff _).mpr hst) ((summable_nat_add_iff _).mpr hs)

end LongDeletion
