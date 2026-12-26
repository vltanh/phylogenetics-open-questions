import RatioCrossings.Transport

noncomputable section
open Set Filter
open scoped Topology
namespace RatioCrossings

/-- Polynomial/rational coefficients of the curvature differential equation. -/
def mCoeff (z β u : ℝ) : ℝ := 2*(u*(1+z)-1) + 3*β*u/(1+z)
def nCoeff (z β u : ℝ) : ℝ := 2*β*u^2*(u-1)/(1+z)
def mSlope (z β u H : ℝ) : ℝ :=
  H*(2*(1+z)+3*β/(1+z)) + β*u^2*(2-6*z/(1+z)-3*β/(1+z)^2)
def nSlope (z β u H : ℝ) : ℝ :=
  2*((-2*z*β*u)*u^2*(u-1) + β*(2*u*H*(u-1)+u^2*H))/(1+z) -
    2*β*u^2*(u-1)*(β*u)/(1+z)^2

def jExpr (z β u H : ℝ) : ℝ := -mCoeff z β u * H - nCoeff z β u
def kExpr (z β u H : ℝ) : ℝ :=
  -mSlope z β u H * H - mCoeff z β u * jExpr z β u H - nSlope z β u H

def zValue (a b x : ℝ) : ℝ := step b (transport a b x)
def betaValue (a b x : ℝ) : ℝ := b^2-(zValue a b x)^2

def curvatureSlope (a b x : ℝ) : ℝ :=
  jExpr (zValue a b x) (betaValue a b x) (speed a b x) (curvature a b x)
def curvatureSecond (a b x : ℝ) : ℝ :=
  kExpr (zValue a b x) (betaValue a b x) (speed a b x) (curvature a b x)

lemma z_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (zValue a b) (betaValue a b x * speed a b x) x :=
  (hasDerivAt_step b (transport a b x)).comp x (hasDerivAt_transport h x)

lemma beta_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (betaValue a b) (-2*zValue a b x*betaValue a b x*speed a b x) x := by
  convert (hasDerivAt_const x (b^2)).sub ((z_hasDerivAt h x).pow 2) using 1
  · rfl
  · ring

lemma curvature_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (curvature a b) (curvatureSlope a b x) x := by
  have hz : 1 + zValue a b x ≠ 0 :=
    ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 _))
  have hn := ((hasDerivAt_const x (a^2)).sub ((hasDerivAt_step a x).pow 2)).sub
    ((beta_hasDerivAt h x).mul ((speed_hasDerivAt h x).pow 2))
  have hh := hn.div ((z_hasDerivAt h x).const_add 1) hz
  have hstep : step a x = speed a b x * (1 + zValue a b x) - 1 := by
    change _ = ((1 + step a x) / (1 + zValue a b x)) * (1 + zValue a b x) - 1
    field_simp [hz] <;> ring
  have hcurvature : a ^ 2 - (step a x) ^ 2 =
      (1 + zValue a b x) * curvature a b x + betaValue a b x * (speed a b x) ^ 2 := by
    change _ = (1 + zValue a b x) *
      ((a ^ 2 - (step a x) ^ 2 - betaValue a b x * (speed a b x) ^ 2) /
        (1 + zValue a b x)) + betaValue a b x * (speed a b x) ^ 2
    field_simp [hz] <;> ring
  convert hh using 1
  · rfl
  · simp only [curvatureSlope, jExpr, mCoeff, nCoeff, Pi.sub_apply, Pi.mul_apply,
      Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    rw [hcurvature, hstep]
    field_simp [hz]
    ring

lemma m_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (fun t => mCoeff (zValue a b t) (betaValue a b t) (speed a b t))
      (mSlope (zValue a b x) (betaValue a b x) (speed a b x) (curvature a b x)) x := by
  have hz : 1 + zValue a b x ≠ 0 :=
    ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 _))
  have hzD := z_hasDerivAt h x
  have hbD := beta_hasDerivAt h x
  have huD := speed_hasDerivAt h x
  have hleft := ((huD.mul (hzD.const_add 1)).sub_const 1).const_mul 2
  have hright := ((hbD.const_mul 3).mul huD).div (hzD.const_add 1) hz
  convert hleft.add hright using 1
  · rfl
  · dsimp [mSlope]
    field_simp [hz]
    ring

lemma n_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (fun t => nCoeff (zValue a b t) (betaValue a b t) (speed a b t))
      (nSlope (zValue a b x) (betaValue a b x) (speed a b x) (curvature a b x)) x := by
  have hz : 1 + zValue a b x ≠ 0 :=
    ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 _))
  have hzD := z_hasDerivAt h x
  have hbD := beta_hasDerivAt h x
  have huD := speed_hasDerivAt h x
  have hh := (((hbD.const_mul 2).mul (huD.pow 2)).mul (huD.sub_const 1)).div
    (hzD.const_add 1) hz
  convert hh using 1
  · rfl
  · dsimp [nSlope]
    field_simp [hz]
    ring

lemma curvatureSlope_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (curvatureSlope a b) (curvatureSecond a b x) x := by
  convert ((m_hasDerivAt h x).neg.mul (curvature_hasDerivAt h x)).sub
    (n_hasDerivAt h x) using 1
  · rfl
  · simp only [curvatureSlope, curvatureSecond, jExpr, kExpr, Pi.neg_apply] <;> ring

lemma coeff_positive {z β u : ℝ} (hz : 0 < z) (hβ : 0 < β) (hu : 1 < u) :
    0 < mCoeff z β u ∧ 0 < nCoeff z β u := by
  have hd : 0 < 1+z := by linarith
  have hv : 0 < u-1 := by linarith
  have hu0 : 0 < u := by linarith
  constructor
  · dsimp [mCoeff]
    have : 0 < u*(1+z)-1 := by nlinarith
    positivity
  · dsimp [nCoeff]
    positivity

lemma transport_coeff_bounds {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    0 < zValue a b x ∧ zValue a b x < 1 ∧ 0 < betaValue a b x ∧
      betaValue a b x + (zValue a b x)^2 < 1 ∧ 1 < speed a b x := by
  obtain ⟨hz, hzb, _⟩ := step_transport_bounds h hx
  have hb1 := (admissible_bounds h).2.1
  refine ⟨hz, lt_trans hzb hb1, ?_, ?_, speed_gt_one h hx⟩
  · dsimp [betaValue, zValue]
    nlinarith [h.1]
  · dsimp [betaValue]
    nlinarith [h.1]

/-- Every positive-axis zero of h'' is a strict downward crossing. -/
lemma curvatureSlope_neg_of_nonneg {a b : ℝ} (h : Admissible a b)
    {x : ℝ} (hx : 0 < x) (hH : 0 ≤ curvature a b x) : curvatureSlope a b x < 0 := by
  obtain ⟨hz, _, hβ, _, hu⟩ := transport_coeff_bounds h hx
  obtain ⟨hm, hn⟩ := coeff_positive hz hβ hu
  dsimp [curvatureSlope, jExpr]
  nlinarith [mul_nonneg (le_of_lt hm) hH]

/-- Algebraic certificate for strict logarithmic concavity of the positive curvature.
All terms on the right of the certificate have a controlled sign. -/
lemma curvature_certificate {z β u H : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hβ : 0 < β)
    (hunit : β + z^2 < 1) (hu : 1 < u) (hH : 0 < H) :
    H * kExpr z β u H - (jExpr z β u H)^2 < 0 := by
  let C := H*(2*(1+z)+3*β/(1+z)) +
    β*u^2*((1-z)/(1+z)+4*(u-1)/(u*(1+z))+3*(1-z^2-β)/(1+z)^2)
  have hd : 0 < 1+z := by linarith
  have hu0 : 0 < u := by linarith
  have hv : 0 < u-1 := by linarith
  have hrem : 0 < 1-z^2-β := by linarith
  have hzrem : 0 < 1-z := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hn : 0 < nCoeff z β u := (coeff_positive hz0 hβ hu).2
  have hid : H*kExpr z β u H - (jExpr z β u H)^2 =
      -(C*H^2 + nCoeff z β u*(2*(u-1)+2*β*u/(1+z))*H + (nCoeff z β u)^2) := by
    dsimp [C, kExpr, jExpr, mSlope, nSlope, mCoeff, nCoeff]
    field_simp [ne_of_gt hd, ne_of_gt hu0]
    ring
  rw [hid]
  have hsq : 0 < (nCoeff z β u)^2 := sq_pos_of_pos hn
  have hterm : 0 ≤ nCoeff z β u*(2*(u-1)+2*β*u/(1+z))*H := by positivity
  have hterm2 : 0 ≤ C*H^2 := by positivity
  linarith

/-- Positive curvature is strictly log-concave on its full positive domain. -/
theorem curvature_log_strict {a b : ℝ} (h : Admissible a b)
    {x : ℝ} (hx : 0 < x) (hH : 0 < curvature a b x) :
    curvature a b x * deriv (deriv (curvature a b)) x -
      (deriv (curvature a b) x)^2 < 0 := by
  have hJ : deriv (curvature a b) = curvatureSlope a b := by
    funext t
    exact (curvature_hasDerivAt h t).deriv
  rw [hJ, (curvatureSlope_hasDerivAt h x).deriv]
  obtain ⟨hz0, hz1, hβ, hunit, hu⟩ := transport_coeff_bounds h hx
  exact curvature_certificate hz0 hz1 hβ hunit hu hH

end RatioCrossings
