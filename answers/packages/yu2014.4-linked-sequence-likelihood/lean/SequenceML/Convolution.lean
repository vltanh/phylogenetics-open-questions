module

public import SequenceML.Spectrum

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


lemma evaluate_C (x : P → ℝ) (a : ℚ) : evaluate x (MvPolynomial.C a) = (a:ℝ) := by
  exact MvPolynomial.eval₂Hom_C (Rat.castHom ℝ) x a

lemma evaluate_X (x : P → ℝ) (a : P) : evaluate x (MvPolynomial.X a) = x a :=
  MvPolynomial.eval₂_X _ _ _

lemma power_exp (a D : ℕ) (t : ℝ) :
    Real.exp (-t / D)^a = Real.exp (-((a:ℝ)/D)*t) := by
  rw [←Real.exp_natCast_mul]
  congr 1
  ring

/-- `lem:integral` Analytic integration of an exponential continuation over the first merger time. -/
theorem Proof.integrate_power (D A b : ℕ) (t : ℝ) (d : 0 < D) (l : b < A) :
    (∫ u in (0:ℝ)..t, Real.exp (-((A:ℝ)/D)*u) * Real.exp (-(t-u)/D)^b) =
    D / ((A:ℝ)-b) * (Real.exp (-t/D)^b - Real.exp (-t/D)^A) := by
  have e (u : ℝ) : Real.exp (-((A:ℝ)/D)*u) * Real.exp (-(t-u)/D)^b =
      Real.exp ((((b:ℝ)-A)/D)*u) * Real.exp (-((b:ℝ)/D)*t) := by
    rw [power_exp,←Real.exp_add,←Real.exp_add]
    congr 1; ring
  have f : (b:ℝ) < A := by exact_mod_cast l
  have g : (0:ℝ) < D := by exact_mod_cast d
  have q : ((b:ℝ)-A)/D ≠ 0 := div_ne_zero (sub_ne_zero.mpr f.ne) g.ne'
  simp_rw [e]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left _ q,
    integral_exp,smul_eq_mul,mul_zero,Real.exp_zero,mul_assoc,sub_mul,one_mul,←Real.exp_add,
    power_exp,power_exp,show ((b:ℝ)-A)/D*t + -(b/D)*t = -(A/D)*t by ring]
  rw [inv_div,←neg_sub (A:ℝ) b,div_neg]
  ring

lemma value_cons (x : P → ℝ) (q : ℕ × Poly P) (m : Spectrum P) (z : ℝ) :
    value x (q :: m) z = evaluate x q.2 * z^q.1 + value x m z := rfl

lemma value_through (x : P → ℝ) (m : Spectrum P) (i : P) :
    evaluate x (through m i) = value x m (x i) := by
  induction m with
  | nil => simp [through,value]
  | cons p m ih =>
    rw [value_cons,←ih]
    simp [through,evaluate_X]

lemma continuous_value (x : P → ℝ) (m : Spectrum P) : Continuous (value x m) := by
  induction m with
  | nil => exact continuous_const (y := (0:ℝ))
  | cons p m ih =>
    exact Continuous.add (continuous_const.mul (continuous_id'.pow _)) ih

lemma lift_cons (x : P → ℝ) (z : ℝ) (p : ℕ × Poly P) (m : Spectrum P) (A D : ℕ) :
    value x (liftTerms D A (p :: m)) z =
      D / ((A:ℝ) - p.1) * (z^p.1 - z^A) * evaluate x p.2 +
      value x (liftTerms D A m) z := by
  simp only [liftTerms,List.flatMap_cons,List.cons_append,List.nil_append,value_cons,map_neg,
    map_mul,evaluate_C,Rat.cast_div,Rat.cast_natCast,Rat.cast_sub]
  ring

/-- `lem:lift` A finite polynomial continuation passes through the first-event integral term by term. -/
theorem Proof.integrate_spectrum {P : Type} (x : P → ℝ) (m : Spectrum P) (D A b : ℕ)
    (t : ℝ) (d : 0 < D) (l : b < A) (h : below b m) :
    (∫ u in (0:ℝ)..t, Real.exp (-((A:ℝ)/D)*u) * value x m (Real.exp (-(t-u)/D))) =
    value x (liftTerms D A m) (Real.exp (-t/D)) := by
  induction m with
  | nil => simp [value,liftTerms]
  | cons p m ih =>
    have j : p.1 < A := (h p (by simp)).trans_lt l
    have k : below b m := fun q e => h q (List.mem_cons_of_mem _ e)
    have r := (continuous_value x m).comp (show Continuous (fun u => Real.exp (-(t-u)/D)) by fun_prop)
    have e (u : ℝ) : Real.exp (-((A:ℝ)/D)*u) * value x (p :: m) (Real.exp (-(t-u)/D)) =
        Real.exp (-((A:ℝ)/D)*u) * Real.exp (-(t-u)/D)^p.1 * evaluate x p.2 +
        Real.exp (-((A:ℝ)/D)*u) * value x m (Real.exp (-(t-u)/D)) := by
      rw [value_cons];ring
    simp_rw [e]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,
      Proof.integrate_power D A _ t d j,ih k,lift_cons]
    · apply Continuous.intervalIntegrable; fun_prop
    · exact (Continuous.mul (by fun_prop) r).intervalIntegrable _ _

end
end SequenceML
