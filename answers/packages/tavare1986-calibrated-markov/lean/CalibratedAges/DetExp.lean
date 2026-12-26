module

public import Mathlib

public section

open scoped BigOperators Matrix.Norms.Operator
open NormedSpace

set_option backward.isDefEq.respectTransparency false

namespace CalibratedAges

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem differentiable_det : Differentiable ℝ (fun A : Matrix n n ℝ => A.det) := by
  have entry (i j : n) : Differentiable ℝ (fun A : Matrix n n ℝ => A i j) := by
    let eval : (Matrix n n ℝ) →ₗ[ℝ] ℝ :=
      ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact eval.toContinuousLinearMap.differentiable
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro p _
  have hp (s : Finset n) : Differentiable ℝ (fun A : Matrix n n ℝ => ∏ i ∈ s, A (p i) i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (entry (p i) i).mul ih
  exact (differentiable_const _).mul (hp Finset.univ)

theorem det_linear_derivative (Q : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • Q).det) Q.trace 0 := by
  let p : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • Q.map Polynomial.C).det
  have h := p.hasDerivAt 0
  have hd : p.derivative.eval 0 = Q.trace := Matrix.derivative_det_one_add_X_smul Q
  rw [hd] at h
  convert h using 1
  funext t
  symm
  change Polynomial.evalRingHom t _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  have unitEntry : Polynomial.eval t ((1 : Matrix n n (Polynomial ℝ)) i j) =
      (1 : Matrix n n ℝ) i j := by
    by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ite_true, ite_false,
      Polynomial.eval_one, Polynomial.eval_zero]
  change Polynomial.eval t (((1 : Matrix n n (Polynomial ℝ)) + Polynomial.X • Q.map Polynomial.C) i j) = _
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, unitEntry]

private theorem det_exp_derivative_zero (Q : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => (exp (t • Q)).det) Q.trace 0 := by
  let f := fun A : Matrix n n ℝ => A.det
  let L := fderiv ℝ f 1
  have hd : HasFDerivAt f L 1 := (differentiable_det (n := n) 1).hasFDerivAt
  have hlinear : HasDerivAt (fun t : ℝ => 1 + t • Q) Q 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add (1 : Matrix n n ℝ))
  have hexp : HasDerivAt (fun t : ℝ => exp (t • Q)) Q 0 := by
    simpa using (hasDerivAt_exp_smul_const Q (0 : ℝ))
  have h₁ : HasFDerivAt f L ((fun t : ℝ => 1 + t • Q) 0) := by simpa using hd
  have hfirst : HasDerivAt (fun t : ℝ => f (1 + t • Q)) (L Q) 0 :=
    h₁.comp_hasDerivAt (0 : ℝ) hlinear
  have htrace : L Q = Q.trace := hfirst.unique (det_linear_derivative Q)
  have h₂ : HasFDerivAt f L ((fun t : ℝ => exp (t • Q)) 0) := by simpa using hd
  have hsecond : HasDerivAt (fun t : ℝ => f (exp (t • Q))) (L Q) 0 :=
    h₂.comp_hasDerivAt (0 : ℝ) hexp
  simpa [htrace, f] using hsecond

private theorem det_exp_add (Q : Matrix n n ℝ) (x y : ℝ) :
    (exp ((x + y) • Q)).det = (exp (x • Q)).det * (exp (y • Q)).det := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left x).smul_right y),
    Matrix.det_mul]

theorem determinant_exponential (Q : Matrix n n ℝ) (t : ℝ) :
    (exp (t • Q)).det = Real.exp (t * Q.trace) := by
  let g := fun x : ℝ => (exp (x • Q)).det
  have hmul (x y : ℝ) : g (x + y) = g x * g y := det_exp_add Q x y
  have hd0 : HasDerivAt g Q.trace 0 := det_exp_derivative_zero Q
  have hd (x : ℝ) : HasDerivAt g (Q.trace * g x) x := by
    let shift := fun y : ℝ => y - x
    have hshift : HasDerivAt shift 1 x := (hasDerivAt_id x).sub_const x
    have h0 : HasDerivAt g Q.trace (shift x) := by simpa [shift] using hd0
    have hc : HasDerivAt (fun y : ℝ => g (y - x)) Q.trace x := by
      simpa [shift, Function.comp_def] using h0.comp x hshift
    convert hc.mul_const (g x) using 1
    funext y
    rw [← hmul, sub_add_cancel]
  let f := fun x : ℝ => g x * Real.exp (-(x * Q.trace))
  have hf (x : ℝ) : HasDerivAt f 0 x := by
    have hinner : HasDerivAt (fun y : ℝ => -(y * Q.trace)) (-Q.trace) x :=
      by simpa only [id_eq, mul_neg, one_mul] using (hasDerivAt_id x).mul_const (-Q.trace)
    convert (hd x).mul (hinner.exp) using 1; ring
  have he := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g]
  change g t * Real.exp (-(t * Q.trace)) = g 0 * Real.exp (-(0 * Q.trace)) at he
  rw [hg0, zero_mul, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at he
  simpa [g] using (mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero _)).mp he

end

end CalibratedAges
