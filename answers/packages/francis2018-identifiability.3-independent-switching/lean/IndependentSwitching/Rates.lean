module

public import IndependentSwitching.Walsh

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Finset

theorem bias_sign (p : ℝ) (hp : p ≠ 1/2) :
    1 - 2*p = (if 1/2 < p then -1 else 1) * Real.exp (-switchCost p) := by
  have h : 1 - 2*p ≠ 0 := by intro he; apply hp; linarith
  rw [switchCost,neg_neg,Real.exp_log (abs_pos.mpr h)]
  split
  · rw [abs_of_neg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith),one_mul]

/-- `lem:cost` A nonhalf switch is recovered from its sign and cost. The cost vanishes at the endpoints. -/
theorem rate_coordinate (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hp : p ≠ 1/2) :
    0 ≤ switchCost p ∧ (switchCost p = 0 ↔ p = 0 ∨ p = 1) ∧
    (0 < switchCost p ↔ 0 < p ∧ p < 1) ∧
    costRate (decide (1/2 < p)) (switchCost p) = p := by
  have hn : 0 < |1 - 2*p| := abs_pos.mpr (by intro he; apply hp; linarith)
  have hm : |1 - 2*p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hk : 0 ≤ switchCost p := neg_nonneg.mpr (Real.log_nonpos hn.le hm)
  have hz : switchCost p = 0 ↔ p = 0 ∨ p = 1 := by
    rw [switchCost,neg_eq_zero,Real.log_eq_zero]
    constructor
    · rintro (h|h|h)
      · exact (hn.ne' h).elim
      · rcases le_total 0 (1-2*p) with hpos|hneg
        · rw [abs_of_nonneg hpos] at h
          left; linarith
        · rw [abs_of_nonpos hneg] at h
          right; linarith
      · linarith
    · rintro (rfl|rfl) <;> norm_num
  refine ⟨hk,hz,?_,?_⟩
  · constructor
    · intro h
      have hne := mt hz.mpr h.ne'
      exact ⟨h₀.lt_of_ne (fun he => hne (.inl he.symm)),h₁.lt_of_ne (fun he => hne (.inr he))⟩
    · rintro ⟨h,h'⟩
      exact hk.lt_of_ne (fun he => (hz.mp he.symm).elim h.ne' h'.ne)
  · simp only [costRate,decide_eq_true_eq]
    rw [← bias_sign p hp]
    ring

/-- `lem:cost` Every sign and nonnegative cost gives a unique admissible nonhalf coordinate. -/
theorem cost_coordinate (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ costRate b t ∧ costRate b t ≤ 1 ∧ costRate b t ≠ 1/2 ∧
    decide (1/2 < costRate b t) = b ∧ switchCost (costRate b t) = t := by
  have hp := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : |1 - 2*costRate b t| = Real.exp (-t) := by
    cases b
    · rw [abs_of_pos (by simp [costRate]; linarith)]
      simp [costRate]
      ring
    · rw [abs_of_neg (by simp [costRate]; linarith)]
      simp [costRate]
      ring
  refine ⟨?_,?_,?_,?_,by rw [switchCost,he,Real.log_exp,neg_neg]⟩
  · cases b <;> simp [costRate] <;> linarith
  · cases b <;> simp [costRate] <;> linarith
  · cases b <;> simp [costRate] <;> linarith
  · cases b <;> simp [costRate] <;> linarith

variable {I J : Type*} [Fintype I] [Fintype J]

/-- `lem:cost` The selected bias product factors into a parity sign and an exponential. -/
theorem signed_product (p : I → ℝ) (hp : ∀ i, p i ≠ 1/2) (u : I → Bool) :
    biasProduct p u = (-1:ℝ) ^ switchParity p u * Real.exp (-costSum p u) := by
  have h (i : I) : (if u i then 1-2*p i else (1:ℝ)) =
      (-1:ℝ) ^ (if u i = true ∧ 1/2 < p i then 1 else 0 : ℕ) *
        Real.exp (-(if u i then switchCost (p i) else 0)) := by
    cases he : u i
    · simp
    · by_cases ht : 1/2 < p i <;> simpa [ht] using bias_sign (p i) (hp i)
  simp only [biasProduct,h,prod_mul_distrib,prod_pow_eq_pow_sum,switchParity,costSum,
    ← Real.exp_sum,sum_neg_distrib]
  rw [neg_one_pow_eq_pow_mod_two]

theorem signed_product_eq (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, p i ≠ 1/2)
    (hq : ∀ j, q j ≠ 1/2) (u : I → Bool) (v : J → Bool) :
    biasProduct p u = biasProduct q v ↔
      switchParity p u = switchParity q v ∧ costSum p u = costSum q v := by
  rw [signed_product p hp,signed_product q hq]
  constructor
  · intro h
    have habs := congrArg abs h
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (Real.exp_pos _),
      Real.exp_eq_exp,neg_inj] at habs
    refine ⟨?_,habs⟩
    rw [habs] at h
    have hs := mul_right_cancel₀ (Real.exp_pos _).ne' h
    have ha : switchParity p u < 2 := Nat.mod_lt _ (by decide)
    have hb : switchParity q v < 2 := Nat.mod_lt _ (by decide)
    rcases show switchParity p u = 0 ∨ switchParity p u = 1 by omega with h₁|h₁ <;>
      rcases show switchParity q v = 0 ∨ switchParity q v = 1 by omega with h₂|h₂ <;> norm_num [h₁,h₂] at hs <;> omega
  · rintro ⟨h,h'⟩
    rw [h,h']

variable [DecidableEq I] [DecidableEq J]

/-- `thm:equations` Equality of transported persistent kernels is given by parity and cost equations. -/
theorem rate_equations (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, p i ≠ 1/2)
    (hq : ∀ j, q j ≠ 1/2) (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔ rateEquations p q e := by
  rw [walsh_equivalence]
  simp only [spectralMatch,rateEquations,signed_product_eq p q hp hq]

end IndependentSwitching
