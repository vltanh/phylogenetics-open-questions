module
public import Polymorphism.Monotone
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}
    {r t a p b : ℝ} {x y : I}

lemma holdSteps (hp : 0 ≤ p) (ok : P ∈ Matrix.rowStochastic ℝ I)
    (hx : p ≤ P x x) (n : ℕ) : p^n ≤ (P^n) x x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply]
    exact (mul_le_mul ih hx hp (Matrix.nonneg_of_mem_rowStochastic (pow_mem ok n))).trans
      (single_le_sum (f := fun z => (P^n) x z * P z x)
        (fun _ _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem ok n))
          (Matrix.nonneg_of_mem_rowStochastic ok)) (mem_univ x))

lemma oneStepPaths (hp : 0 ≤ p) (hb : 0 ≤ b) (ok : P ∈ Matrix.rowStochastic ℝ I)
    (ne : x ≠ y) (hx : p ≤ P x x) (hy : p ≤ P y y) (jump : b ≤ P x y) (n : ℕ) :
    (n+1:ℝ) * b * p^n ≤ (P^(n+1)) x y := by
  induction n with
  | zero => simpa using jump
  | succ n ih =>
    rw [pow_succ P (n+1), Matrix.mul_apply]
    have lo := sum_le_sum_of_subset_of_nonneg (f := fun z => (P^(n+1)) x z * P z y)
      (subset_univ ({x,y} : Finset I)) (fun _ _ _ => mul_nonneg
        (Matrix.nonneg_of_mem_rowStochastic (pow_mem ok _)) (Matrix.nonneg_of_mem_rowStochastic ok))
    rw [sum_insert (by simp [ne]), sum_singleton] at lo
    apply le_trans _ lo
    have pos (z : I) : 0 ≤ (P^(n+1)) x z :=
      Matrix.nonneg_of_mem_rowStochastic (pow_mem ok _)
    refine le_trans ?_ (add_le_add (mul_le_mul (holdSteps hp ok hx (n+1)) jump hb (pos x))
      (mul_le_mul ih hy hp (pos y)))
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma thinning (hr : 0 < r) (a t : ℝ) :
    HasSum (fun n => poissonMass (r*t) n * ((r-a)/r)^n) (Real.exp (-a*t)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r*t*((r-a)/r))).mul_left (Real.exp (-(r*t)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -(r*t)+r*t*((r-a)/r) = -a*t by
    field_simp; ring] at h
  convert h using 1
  funext n
  rw [mul_pow]
  unfold poissonMass
  ring

lemma holdProb (hr : 0 < r) (ht : 0 ≤ t) (ha : a ≤ r)
    (ok : 1 + r⁻¹ • Q ∈ Matrix.rowStochastic ℝ I) (hx : -Q x x ≤ a) :
    Real.exp (-a*t) ≤ kernel Q r t x x := by
  have lo : (r-a)/r ≤ (1 + r⁻¹ • Q) x x := by
    simp only [Matrix.add_apply,Matrix.one_apply,↓reduceIte,Matrix.smul_apply,smul_eq_mul]
    rw [← div_eq_inv_mul, add_div' _ _ _ hr.ne']
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left
    (holdSteps (div_nonneg (sub_nonneg.mpr ha) hr.le) ok lo n)
    (massPos (mul_nonneg hr.le ht) n)) (thinning hr a t) (entry_series Q hr t x x)

lemma jumpProb (hr : 0 < r) (ht : 0 ≤ t) (ha : a ≤ r)
    (ok : 1 + r⁻¹ • Q ∈ Matrix.rowStochastic ℝ I) (ne : x ≠ y)
    (hx : -Q x x ≤ a) (hy : -Q y y ≤ a) (hb : 0 ≤ b) (jump : b ≤ Q x y) :
    b*t*Real.exp (-a*t) ≤ kernel Q r t x y := by
  have lo (z : I) (hz : -Q z z ≤ a) : (r-a)/r ≤ (1 + r⁻¹ • Q) z z := by
    simp only [Matrix.add_apply,Matrix.one_apply,↓reduceIte,Matrix.smul_apply,smul_eq_mul]
    rw [← div_eq_inv_mul, add_div' _ _ _ hr.ne']
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have off : b/r ≤ (1 + r⁻¹ • Q) x y := by
    simp only [Matrix.add_apply,Matrix.one_apply,ne,↓reduceIte,Matrix.smul_apply,smul_eq_mul,
      zero_add, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right jump hr.le
  have tail := (hasSum_nat_add_iff' 1).mpr (entry_series Q hr t x y)
  simp only [sum_range_one,transitionTerm,pow_zero, Matrix.one_apply, ne,↓reduceIte,
    mul_zero,sub_zero] at tail
  apply hasSum_le _ ((thinning hr a t).mul_left (b*t)) tail
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (oneStepPaths (div_nonneg (sub_nonneg.mpr ha) hr.le) (div_nonneg hb hr.le)
      ok ne (lo x hx) (lo y hy) off n) (massPos (mul_nonneg hr.le ht) (n+1)))
  apply le_of_eq
  unfold poissonMass
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

end Polymorphism
