module

public import ThreeStateBlocks.Fork

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma centerFrame (z : Params K) :
    z.centered = z.frame 0 z.d 1 := by
  funext i
  fin_cases i <;> simp [Params.centered, Params.frame, Params.g, Params.h, Params.d,
    Params.mu, Params.s] <;> ring

lemma emptyFrame (z : Params K) :
    (fun _ => (1 : K)) = z.frame 1 0 0 := by
  funext i
  simp [Params.frame]

/-- `lem:frame` Multiplication by the centred emission in the constant and contrast coordinates. -/
theorem productFrame (z : Params K) (x y t : K) :
    (fun i => z.centered i * z.frame x y t i) =
      z.frame (z.r*z.s*z.d*y + z.B*t)
        (z.d*x + z.phi*y - z.v*t) (x - z.r*y + z.psi*t) := by
  rw [centerFrame]
  have h (i : Fin 3) : z.h i ^ 2 = z.v * (z.s-z.g i) + z.tau * z.h i := by
    fin_cases i <;> simp [Params.g, Params.h, Params.tau, Params.s, Params.v, Params.m] <;> ring
  have g (i : Fin 3) : z.g i ^ 2 = z.r*z.s + (z.s-z.r) * z.g i := by
    fin_cases i <;> simp [Params.g, Params.s] <;> ring
  have gh (i : Fin 3) : z.g i * z.h i = -z.r * z.h i := by
    fin_cases i <;> simp [Params.g, Params.h]
  funext i
  unfold Params.frame Params.phi Params.psi Params.c Params.B
  linear_combination z.d * y * g i + (z.d*t + y) * gh i + t * h i

lemma frameShift (z : Params K) (u x y t : K) :
    (fun i => (z.p i - u) * z.frame x y t i) =
      z.frame ((z.mu-u)*x + z.r*z.s*z.d*y + z.B*t)
        ((z.mu-u)*y + z.d*x + z.phi*y - z.v*t)
        ((z.mu-u)*t + x - z.r*y + z.psi*t) := by
  funext i
  have h := congrFun (productFrame z x y t) i
  simp only [Params.frame, Params.centered] at h ⊢
  linear_combination h

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `lem:frame` The transition acts diagonally and the stationary expectation selects the constant. -/
theorem transitionFrame (z : Params K) (hz : z.interior) (x y t : K) :
    z.P.mulVec (z.frame x y t) = z.frame x (z.alpha*y) (z.beta*t) ∧
    (∑ i, z.pi i * z.frame x y t i) = x := by
  have hn := (add_pos hz.1 hz.2.2.1).ne'
  constructor
  · funext i
    fin_cases i <;>
      simp [Params.P, fork, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Params.frame,
        Params.g, Params.h, Params.s, Params.r, Params.alpha, Params.beta, Params.m] <;>
      field_simp <;> ring
  · simp [Params.pi, start, Fin.sum_univ_three, Params.frame, Params.g, Params.h,
      Params.s, Params.r, Params.m]
    field_simp
    ring

lemma average (z : Params K) (hz : z.interior) :
    (∑ i, z.pi i * z.p i) = z.mu := by
  have hn := (add_pos hz.1 hz.2.2.1).ne'
  simp [Params.pi, start, Fin.sum_univ_three, Params.mu, Params.s, Params.r, Params.m]
  field_simp
  ring

lemma powerFrame (z : Params K) (hz : z.interior) (k : ℕ) (x y t : K) :
    (z.P ^ k).mulVec (z.frame x y t) = z.frame x (z.alpha^k*y) (z.beta^k*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, (transitionFrame z hz _ _ _).1,
      pow_succ', pow_succ', mul_assoc, mul_assoc]

/-- `thm:covariance` Hidden covariance at every lag, including the variance of the hidden mean at zero. -/
theorem covarianceModes (z : Params K) (hz : z.interior) (k : ℕ) :
    z.cov k = z.C k := by
  simp only [Params.cov, average z hz]
  change ∑ i, z.pi i * z.centered i * (z.P ^ k).mulVec z.centered i = _
  have hp : (z.P ^ k).mulVec z.centered = z.frame 0 (z.alpha^k*z.d) (z.beta^k*1) := by
    rw [centerFrame, powerFrame z hz]
  rw [hp]
  simp only [mul_assoc (z.pi _), congrFun (productFrame z _ _ _) _,
    (transitionFrame z hz _ _ _).2]
  unfold Params.C Params.A
  ring

end ThreeStateBlocks
