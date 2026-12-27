import IndelProfile.Defs

namespace IndelProfile
open Filter Set
open scoped Topology

/-- The recurrence has weighted degree |x|+|y|: gaps have degree one, pairs degree two. -/
theorem kernel_homogeneous {α : Type*} (R : α → α → ℝ) (x y : List α)
    (b a c s : ℝ) :
    kernel (s * b) (s ^ 2 * a) (s ^ 2 * c) R x y =
      s ^ (x.length + y.length) * kernel b a c R x y := by
  induction x generalizing y with
  | nil =>
      induction y with
      | nil => simp [kernel]
      | cons y ys ih =>
          simp only [kernel, List.length_nil, List.length_cons, zero_add] at *
          rw [ih, pow_succ]
          ring
  | cons x xs ihx =>
      induction y with
      | nil =>
          simp only [kernel, List.length_nil, List.length_cons, add_zero]
          rw [ihx [], List.length_nil, add_zero, pow_succ]
          ring
      | cons y ys ihy =>
          simp only [kernel, List.length_cons]
          rw [ihx (y :: ys), ihy, ihx ys]
          simp only [List.length_cons]
          rw [show xs.length + (ys.length + 1) = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + ys.length = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + (ys.length + 1) = xs.length + ys.length + 2 by omega]
          simp only [pow_succ]
          ring

theorem scaled_diagonal (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    diagonal (scaledRho rho b s) (s * b) = s ^ 2 * diagonal rho b := by
  dsimp [diagonal, scaledRho]
  field_simp
  ring

theorem scaled_normalizer (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    (1 - scaledRho rho b s) * (1 - s * b) =
      1 - 2 * b * s - diagonal rho b * s ^ 2 := by
  dsimp [scaledRho]
  field_simp
  ring

theorem scalePoint_one (rho b c : ℝ) (h : b ≠ 1) :
    scalePoint rho b c 1 = (rho, b, c) := by
  have hd : 1 - b ≠ 0 := sub_ne_zero.mpr h.symm
  have hr : scaledRho rho b 1 = rho := by
    dsimp [scaledRho, diagonal]
    field_simp
    ring
  simp [scalePoint, hr]

/-- Exact finite change in the joint likelihood along the explicit curve. -/
theorem likelihood_scale {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c s : ℝ) (h : 1 - s * b ≠ 0) :
    pointLikelihood R x y (scalePoint rho b c s) =
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) s := by
  dsimp [pointLikelihood, scalePoint, likelihood]
  rw [scaled_diagonal rho b s h, kernel_homogeneous R x y b (diagonal rho b) c s]
  rw [← mul_assoc, scaled_normalizer rho b s h]
  dsimp [scalePolynomial]
  ring

/-- Derivative of the scaling likelihood, with no inference from numerical optimization. -/
theorem scalePolynomial_derivative (N : ℕ) (rho b H : ℝ) :
    HasDerivAt (scalePolynomial N rho b H)
      (H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho)) 1 := by
  have hs := hasDerivAt_id (1 : ℝ)
  have hp := hs.pow N
  have hq := ((hasDerivAt_const (1 : ℝ) 1).sub
    (hs.const_mul (2 * b))).sub ((hs.pow 2).const_mul (diagonal rho b))
  convert (hp.const_mul H).mul hq using 1 <;>
    (try funext z) <;> simp [scalePolynomial, diagonal] <;> ring

/-- Exact scalar stationarity criterion; H can be any nonzero word likelihood factor. -/
theorem scale_stationary_iff (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0) :
    H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho) = 0 ↔
      rho = calibratedRatio N := by
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hN : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hH, hb', or_self, false_or]
  dsimp [calibratedRatio]
  constructor
  · intro h
    apply (eq_div_iff hN).2
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

/-- A local maximum along the feasible scale direction must satisfy the source's ratio rule. -/
theorem scale_local_max_ratio (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0)
    (hm : IsLocalMax (scalePolynomial N rho b H) 1) :
    rho = calibratedRatio N :=
  (scale_stationary_iff N rho b H hb hH).mp
    (hm.hasDerivAt_eq_zero (scalePolynomial_derivative N rho b H))

end IndelProfile
