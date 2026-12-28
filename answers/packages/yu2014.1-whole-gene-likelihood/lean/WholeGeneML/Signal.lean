module

public import WholeGeneML.Learning
public import WholeGeneML.Grid

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

lemma inside {x : P → ℝ} (h : interior x) : cube x :=
  fun i => ⟨(h i).1.le,(h i).2.le⟩

lemma pulse_nonneg (i j : P) : 0 ≤ pulse i j := by
  unfold pulse;split <;> norm_num

lemma signal_nonneg (C : Circuit P) {x f g : P → ℝ}
    (h : cube x) (u : ∀ i, 0 ≤ f i) (v : ∀ i, 0 ≤ g i) : 0 ≤ signal x f g C := by
  induction C with
  | num => exact le_rfl
  | plus _ _ a b => exact add_nonneg a b
  | div _ _ a => exact div_nonneg a (Nat.cast_nonneg _)
  | times A B a b =>
    exact add_nonneg (mul_nonneg a (nonneg B x h)) (mul_nonneg (nonneg A x h) b)
  | draw i A B a b =>
    exact add_nonneg
      (mul_nonneg (h i).1 (add_nonneg a (mul_nonneg (nonneg A x h) (u i))))
      (mul_nonneg (sub_nonneg.mpr (h i).2) (add_nonneg b (mul_nonneg (nonneg B x h) (v i))))

lemma signal_zero (C : Circuit P) {x f g : P → ℝ}
    (h : interior x) (e : C.value x = 0) : signal x f g C = 0 := by
  have t := inside h
  induction C with
  | num => rfl
  | plus A B a b =>
    rw [Circuit.value] at e
    rw [signal,a (by linarith [nonneg A x t,nonneg B x t]),
      b (by linarith [nonneg A x t,nonneg B x t]),add_zero]
  | times A B a b =>
    rw [Circuit.value,mul_eq_zero] at e
    rcases e with l | r
    · simp [signal,l,a l]
    · simp [signal,r,b r]
  | div A d a =>
    rw [Circuit.value,div_eq_zero_iff] at e
    rw [signal,div_eq_zero_iff]
    exact e.imp a id
  | draw i A B a b =>
    rw [Circuit.value] at e
    have p := (h i).1
    have q := sub_pos.mpr (h i).2
    have l : A.value x = 0 := by
      apply le_antisymm _ (nonneg A x t)
      exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg q.le (nonneg B x t)]) p
    have r : B.value x = 0 := by
      apply le_antisymm _ (nonneg B x t)
      exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg p.le (nonneg A x t)]) q
    simp [signal,l,r,a l,b r]

/-- `lem:counts` The circuit signal is a linear combination of the unnormalized success and failure counts. -/
theorem Proof.signal_counts {P : Type} [Fintype P] (C : Circuit P) (x f g : P → ℝ) :
    signal x f g C = ∑ i, (heads C x i * f i + tails C x i * g i) := by
  unfold heads tails
  induction C with
  | num k => simp [signal]
  | plus A B a b =>
    rw [signal,a,b,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [signal,signal];ring
  | times A B a b =>
    rw [signal,a,b,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [signal,signal];ring
  | div A d a =>
    rw [signal,a,sum_div]
    apply sum_congr rfl
    intro i _
    rw [signal,signal];ring
  | draw j A B a b =>
    have one (s : P → ℝ) : s j = ∑ i, pulse i j * s i := by
      simp [pulse,ite_mul]
    rw [signal,a,b]
    conv_lhs =>
      enter [1,2,2,2];rw [one f]
    conv_lhs =>
      enter [2,2,2,2];rw [one g]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [signal,signal];ring

end
end WholeGeneML
