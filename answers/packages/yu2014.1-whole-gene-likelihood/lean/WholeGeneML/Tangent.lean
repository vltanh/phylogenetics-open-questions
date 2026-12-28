module

public import WholeGeneML.Signal

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

lemma exp_tangent (z : ℝ) : Real.exp z * (1-z) ≤ 1 := by
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at b
  linarith

lemma shifted (u v r s t : ℝ) (p : 0 < u) (q : 0 < v)
    (h : ∀ z, Real.exp z * ((1-z)*r+s) ≤ t) (z : ℝ) :
    Real.exp z * ((1-z)*(u*r)+u*(s+r*Real.log (v/u))) ≤ v*t := by
  have g := mul_le_mul_of_nonneg_left (h (z-Real.log (v/u))) q.le
  rw [Real.exp_sub,Real.exp_log (div_pos q p)] at g
  convert g using 1
  field_simp
  ring

lemma tangent (C : Circuit P) (x y : P → ℝ) (h : interior x) (k : interior y)
    (z : ℝ) : Real.exp z * ((1-z)*C.value x + gain C x y) ≤ C.value y := by
  unfold gain
  induction C generalizing z with
  | num d =>
    rw [signal,add_zero,Circuit.value,Circuit.value,← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right (exp_tangent z) (Nat.cast_nonneg (α := ℝ) d)
  | plus A B a b =>
    rw [signal,Circuit.value,Circuit.value]
    linarith [a z,b z]
  | div A d a =>
    rw [signal,Circuit.value,Circuit.value,← mul_div_assoc,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (a z) (Nat.cast_nonneg _)
  | times A B a b =>
    rw [signal,Circuit.value,Circuit.value]
    by_cases e : A.value x = 0
    · simp only [e,signal_zero A h e,zero_mul,add_zero,mul_zero]
      exact mul_nonneg (nonneg A y (inside k)) (nonneg B y (inside k))
    let w := gain A x y / A.value x
    have o : w * A.value x = gain A x y := div_mul_cancel₀ _ e
    have r : Real.exp w * A.value x ≤ A.value y := by
      have m := a w
      change Real.exp w * ((1-w)*A.value x + gain A x y) ≤ _ at m
      rw [show (1-w)*A.value x + gain A x y = A.value x by linarith] at m
      exact m
    have j := mul_le_mul_of_nonneg_left (b (z-w))
      (mul_nonneg (Real.exp_pos w).le (nonneg A x (inside h)))
    apply le_trans _ (j.trans (mul_le_mul_of_nonneg_right r (nonneg B y (inside k))))
    rw [mul_mul_mul_comm,← Real.exp_add,add_sub_cancel]
    unfold gain at o
    rw [← o];exact le_of_eq (by ring)
  | draw i A B a b =>
    rw [signal,Circuit.value,Circuit.value]
    have l := shifted _ _ _ _ _ (h i).1 (k i).1 a z
    have r := shifted _ _ _ _ _ (sub_pos.mpr (h i).2) (sub_pos.mpr (k i).2) b z
    linarith

/-- `thm:tangent` The circuit's expected complete-data log ratio gives a lower bound on its likelihood change. -/
theorem Proof.gain_lower {P : Type} (C : Circuit P) (x y : P → ℝ)
    (h : interior x) (k : interior y) :
    C.value x + gain C x y ≤ C.value y := by
  simpa using tangent C x y h k 0

end
end WholeGeneML
