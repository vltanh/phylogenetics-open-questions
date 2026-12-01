module
public import NormalizedBreakpoint.Defs
public section
open Real
namespace NormalizedBreakpoint

theorem mass_strict {k : ℝ} (hk : 3 ≤ k) : StrictAnti (mass k) := by
  intro a b hab
  have h1 : -(k-1)*b < -(k-1)*a := by nlinarith
  have h2 : -(k/2)*b < -(k/2)*a := by nlinarith
  exact add_lt_add (add_lt_add (exp_lt_exp.mpr h1) (exp_lt_exp.mpr (neg_lt_neg hab)))
    (exp_lt_exp.mpr h2)

theorem exp_neg_bound {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1/(1+x) := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [add_one_le_exp x]

theorem log_lower {k : ℝ} (hk : 3 ≤ k) : 1/2 ≤ log k := by
  have hh := one_sub_inv_le_log_of_pos (show 0<k by linarith)
  have hi : k⁻¹ ≤ 1/2 := by rw [← one_div]; apply one_div_le_one_div_of_le <;> linarith
  linarith

theorem upper_test {k : ℝ} (hk : 3 ≤ k) :
    mass k (4*log k/k) ≤ 1 := by
  have hp : 0 < k := by linarith
  let u := 4*log k/k
  have hu : 0 ≤ u := by dsimp [u]; exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hp.le
  have he : exp (-(k/2)*u) = 1/(k*k) := by
    rw [show -(k/2)*u = -(log k+log k) by dsimp [u]; field_simp; ring,
      exp_neg, exp_add, exp_log hp, one_div]
  have hnear : exp (-(k-1)*u) ≤ exp (-(k/2)*u) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hu
  have hu2 : 2/k ≤ u := by
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [log_lower hk]
  have hub : 2 * (1+u) ≤ (k*k)*u := by
    have a : 2 ≤ k*u := by convert (div_le_iff₀ hp).mp hu2 using 1; ring
    have b : 3*(k*u) ≤ k*(k*u) := mul_le_mul_of_nonneg_right hk (by positivity)
    have c : 3*u ≤ k*u := mul_le_mul_of_nonneg_right hk hu
    nlinarith
  have hsum : 1/(1+u) + 2/(k*k) ≤ 1 := by
    field_simp [show 0 < 1+u by positivity, hp]
    nlinarith
  have hx := exp_neg_bound hu
  change exp (-(k-1)*u) + exp (-u) + exp (-(k/2)*u) ≤ 1
  rw [he] at hnear ⊢
  linarith only [hnear, hx, hsum, show 2/(k*k) = 2*(1/(k*k)) by ring]

theorem lower_test {k : ℝ} (hk : 3 ≤ k) :
    1 ≤ mass k (log k/(2*k)) := by
  have hp : 0 < k := by linarith
  have hl := log_lower hk
  let v := log k/(2*k)
  have hev : exp (-(k/2)*v) = exp (-log k/4) := by
    congr 1; dsimp [v]; field_simp; ring
  have small : v ≤ exp (-log k/2) := by
    have eq : exp (-log k/2)*k = exp (log k/2) := by
      conv_lhs => rhs; rw [← exp_log hp]
      rw [← exp_add]; congr 1; ring
    apply (div_le_iff₀ (show 0 < 2*k by positivity)).mpr
    nlinarith [add_one_le_exp (log k/2)]
  have order : exp (-log k/2) ≤ exp (-log k/4) := exp_le_exp.mpr (by linarith)
  have hx := add_one_le_exp (-v)
  change 1 ≤ exp (-(k-1)*v) + exp (-v) + exp (-(k/2)*v)
  rw [hev]
  linarith [exp_pos (-(k-1)*v)]

/-- Theorem 1. Uniform bounds on the logarithm of Gramm's branching base. -/
theorem root_bounds {k x : ℝ} (hk : 3 ≤ k) (root : mass k x = 1) :
    log k/(2*k) ≤ x ∧ x ≤ 4*log k/k := by
  constructor
  · by_contra! h
    have lt := mass_strict hk h
    linarith [lower_test hk]
  · by_contra! h
    have lt := mass_strict hk h
    linarith [upper_test hk]

/-- Theorem 1. The branching factor is single exponential in the calibrated budget. -/
theorem calibrated {k x d : ℝ} (hk : 3 ≤ k) (root : mass k x = 1) (hd : 0 ≤ d) :
    exp (d*x) ≤ exp (4*(d*log k/k)) := by
  apply exp_le_exp.mpr
  calc d*x ≤ d*(4*log k/k) := mul_le_mul_of_nonneg_left (root_bounds hk root).2 hd
       _ = _ := by ring

/-- Theorem 3. Finite squeeze behind the two-term expansion of the branching exponent. -/
theorem exp_squeeze {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t)
    (root : mass k (2*t/k) = 1) :
    1 ≤ (2*t/k)*exp t ∧
    (2*t/k)*exp t ≤ (1+2*t/k)*(1+exp (-(1-2/k)*t)) := by
  let z := 2*t/k
  have hp : 0 < k := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have iden : (1-exp (-z))*exp t = 1+exp (-(1-2/k)*t) := by
    have hr : exp (-(k-1)*z) + exp (-z) + exp (-t) = 1 := by
      unfold mass at root
      change exp (-(k-1)*z) + exp (-z) + exp (-(k/2)*z) = 1 at root
      rwa [show -(k/2)*z = -t by dsimp [z]; field_simp] at root
    rw [show 1-exp (-z) = exp (-(k-1)*z) + exp (-t) by linarith, add_mul,
      ← exp_add, ← exp_add]
    have he : -(k-1)*z+t = -(1-2/k)*t := by dsimp [z]; field_simp; ring
    rw [he]; simp [add_comm]
  have la := add_one_le_exp (-z)
  have lb := exp_neg_bound hz
  have e := exp_pos t
  have ae := exp_pos (-(1-2/k)*t)
  constructor
  · change 1 ≤ z*exp t
    nlinarith [mul_nonneg (show 0 ≤ z - (1-exp (-z)) by linarith) e.le]
  · change z*exp t ≤ (1+z)*(1+exp (-(1-2/k)*t))
    rw [← iden]
    have n := (le_div_iff₀ (show 0<1+z by positivity)).mp lb
    nlinarith [mul_nonneg (show 0 ≤ (1+z)*(1-exp (-z))-z by nlinarith) e.le]

end NormalizedBreakpoint
