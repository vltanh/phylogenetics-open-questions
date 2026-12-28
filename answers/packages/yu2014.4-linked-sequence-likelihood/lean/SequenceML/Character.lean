module

public import SequenceML.Core

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}

lemma base_zero : ∀ x : Base, sign 0 x = 1 := by decide +kernel

lemma base_symm : ∀ x y : Base, sign x y = sign y x := by decide +kernel

lemma base_add : ∀ x y z : Base, sign (x+y) z = sign x z * sign y z := by decide +kernel

lemma base_scalar : ∀ (x y : Base) (a : Bit), sign (a • x) y = sign x (a • y) := by decide +kernel

lemma base_orthogonal : ∀ x y : Base, ∑ r : Base, sign r x * sign r y =
    if x = y then 4 else 0 := by decide +kernel

lemma base_sum : ∀ x : Base, ∑ r : Base, sign x r =
    if x = 0 then 4 else 0 := by decide +kernel

lemma chars_zero (y : Strand s) : chars 0 y = 1 := by simp [chars,base_zero]

lemma chars_symm (x y : Strand s) : chars x y = chars y x := by
  exact prod_congr rfl fun _ _ => base_symm _ _

lemma chars_add (x y z : Strand s) : chars (x+y) z = chars x z * chars y z := by
  simp [chars,base_add,prod_mul_distrib]

lemma chars_scalar (x y : Strand s) (a : Bit) : chars (a • x) y = chars x (a • y) := by
  exact prod_congr rfl fun _ _ => base_scalar _ _ _

lemma chars_sum (r : Alignment n s) (z : Strand s) (A : Finset (Fin n)) :
    chars (∑ i ∈ A, r i) z = ∏ i ∈ A, chars (r i) z := by
  induction A using Finset.induction_on with
  | empty => simp [chars_zero]
  | @insert i A e h => simp [e,chars_add,h]

lemma chars_orthogonal (x y : Strand s) :
    ∑ r, chars r x * chars r y = if x = y then 4^s else 0 := by
  simp only [chars,←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (r : Base) => sign r (x i) * sign r (y i))]
  simp only [base_orthogonal,prod_ite_zero]
  simp [funext_iff]

lemma chars_total (r : Strand s) :
    ∑ x, chars r x = if r = 0 then 4^s else 0 := by
  unfold chars
  rw [← Fintype.prod_sum (fun i (x : Base) => sign (r i) x)]
  simp only [base_sum,prod_ite_zero]
  simp [funext_iff]

lemma phase_orthogonal (x y : Alignment n s) :
    ∑ r, phase r x * phase r y = if x = y then (4^s)^n else 0 := by
  simp only [phase,←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (r : Strand s) => chars r (x i) * chars r (y i))]
  simp only [chars_orthogonal,prod_ite_zero]
  simp [funext_iff]

lemma phase_translate (r y : Alignment n s) (b : Block n) (z : Strand s) :
    phase r (translate b z y) = phase r y * chars (freq r b) z := by
  unfold phase freq
  rw [chars_sum (fun i => b i • r i), ←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [translate, chars_symm,chars_add,chars_symm (y i),chars_scalar,chars_symm,chars_symm z]

lemma base_transfer (r : Base) (v : ℝ) :
    ∑ y, jc v y * (sign r y : ℝ) = v^(if r = 0 then 0 else 1 : ℕ) := by
  simp only [jc,add_mul,ite_mul,zero_mul,sum_add_distrib,←mul_sum,
    ←Rat.cast_sum,base_sum,sum_ite_eq',mem_univ,ite_true,base_symm r 0,base_zero]
  by_cases k : r = 0 <;> simp [k]

/-- `lem:transfer` A linked strand character is an eigenfunction for the substitution step. -/
theorem Proof.strand_transfer {s : ℕ} (r : Strand s) (t : ℝ) :
    ∑ z, increments (Real.exp (-t)) z * (chars r z : ℝ) =
      Real.exp (-(mismatch r : ℝ)*t) := by
  simp only [increments,chars,Rat.cast_prod,←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Base) => jc (Real.exp (-t)) z * (sign (r i) z : ℝ))]
  simp only [base_transfer,prod_pow_eq_pow_sum]
  rw [←Real.exp_natCast_mul,mismatch,neg_mul,mul_neg]

lemma degree_add (r : Alignment n s) (a b : Block n) :
    degree r (a + b) ≤ degree r a + degree r b := by
  have h : freq r (a+b) = freq r a + freq r b := by simp [freq,add_smul,sum_add_distrib]
  unfold degree
  rw [h]
  unfold mismatch
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> simp_all

end
end SequenceML
