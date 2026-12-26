module
public import Mathlib
@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace YuleRates
open Filter Set

def singletonFlow (r s d : ℝ) : ℝ := (1-r)*s + r*d - 2*s*d - s^2
def biasFlow (r x e : ℝ) : ℝ := (e-2*r)*x
def tieFlow (x e : ℝ) : ℝ := (1-4*e+3*e^2-x^2)/2
def accuracy (x : ℝ) : ℝ := (1+x)/2
def base (r : ℝ) : ℝ := Real.sqrt ((1-2*r)*(1-6*r))
def damping (r : ℝ) : ℝ := 2-6*r
def slow (r : ℝ) : ℝ :=
  (damping r - Real.sqrt ((damping r)^2-4*(base r)^2))/2
def delta (r : ℝ) : ℝ := 2*r-1/3

/-- The ODE of the one-lineage-start model, in birth-rate time units.
The probability conditions amount to nonnegativity of S, D and E. -/
structure Trajectory (r : ℝ) (x e : ℝ → ℝ) : Prop where
  x0 : x 0 = 1
  e0 : e 0 = 0
  probabilities : ∀ u ≥ 0, 0 ≤ e u ∧ |x u| + e u ≤ 1
  dx : ∀ u ≥ 0, HasDerivAt x (biasFlow r (x u) (e u)) u
  de : ∀ u ≥ 0, HasDerivAt e (tieFlow (x u) (e u)) u

def converges (f : ℝ → ℝ) (c : ℝ) := Tendsto f atTop (nhds c)

end YuleRates
-- END SHARED DEFINITIONS

namespace YuleRatesChallenge
open YuleRates Filter Set

theorem change_variables (r s d : ℝ) :
    singletonFlow r s d - singletonFlow r d s = biasFlow r (s-d) (1-s-d) ∧
    -(singletonFlow r s d + singletonFlow r d s) = tieFlow (s-d) (1-s-d) := by
  sorry

theorem subcritical_constants (r : ℝ) (hr : 0 < r) (hc : r < 1/6) :
    0 < base r ∧ (base r)^2=(1-2*r)*(1-6*r) ∧ base r < 1-2*r ∧
    2*base r < damping r := by
  sorry

theorem shifted_field (r b y z : ℝ) (hb : b^2=(1-2*r)*(1-6*r)) :
    biasFlow r (b+y) (2*r-z) = -z*(b+y) ∧
    -tieFlow (b+y) (2*r-z) = b*y-damping r*z+y^2/2-3*z^2/2 := by
  sorry

theorem inward_faces (a b z y : ℝ) (ab : 2*b<a) (hb : 0<b)
    (hz : 0<z) (hy : 0<y) :
    0 < b*y+y^2/2 ∧
    -z*(b+z)-(b*z-a*z+z^2/2-3*z^2/2) = (a-2*b)*z ∧ 0 < (a-2*b)*z := by
  sorry

theorem tie_acceleration (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun s => tieFlow (x s) (e s))
      ((3*e u-2)*tieFlow (x u) (e u) + (x u)^2*(2*r-e u)) u := by
  sorry

theorem invariant_region (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    0 < x u ∧ e u < 1/3 ∧ e u < 2*r ∧
    (r < 1/6 → 0 < 2*r-e u ∧ 2*r-e u < x u-base r) := by
  sorry

theorem positive_tie_derivative (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (u : ℝ) (hu : 0 < u) : 0 < tieFlow (x u) (e u) := by
  sorry

theorem accuracy_monotone (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    StrictAntiOn (fun u => accuracy (x u)) (Ici 0) ∧ StrictMonoOn e (Ici 0) := by
  sorry

theorem uniform_subcritical (r : ℝ) (hr : 0<r) (hc : r<1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (u : ℝ) (hu : 0 ≤ u) :
    1-3*r < accuracy (base r) ∧ accuracy (base r) < accuracy (x u) := by
  sorry

theorem zero_stationary : Trajectory 0 (fun _ => 1) (fun _ => 0) := by
  sorry

theorem perron_ratio (a b y z : ℝ) (hy : y ≠ 0) :
    ((b*y-a*z+y^2/2-3*z^2/2)*y - z*(-z*(b+y)))/y^2 =
      b-a*(z/y)+b*(z/y)^2+y/2*(1-(z/y)^2) := by
  sorry

theorem subcritical_rate (r : ℝ) (hr : 0<r) (hc : r<1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ C : ℝ, 0 < C ∧ converges (fun u => (x u-base r)*Real.exp (slow r*u)) C ∧
      converges (fun u => (2*r-e u)*Real.exp (slow r*u)) (slow r / base r*C) := by
  sorry

theorem critical_algebra (x v : ℝ) (hx : x ≠ 0) :
    let R := 1/x^2
    let w := v*R
    let dx := -v*x
    let dv := -v-3*v^2/2+x^2/2
    let dR := -2*dx/x^3
    let dw := dv*R+v*dR
    dR=2*w ∧ dw=1/2-(1-v/2)*w ∧ dR+2*dw=1+dR^2/(4*R) := by
  sorry

theorem critical_rate (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    (∃ C : ℝ, converges (fun u => 1/(x u)^2-u-Real.log u/4) C) ∧
    converges (fun u => Real.sqrt u*(accuracy (x u)-1/2)) (1/2) ∧
    converges (fun u => u*(1/3-e u)) (1/2) := by
  sorry

theorem above_field (r x v : ℝ) :
    biasFlow r x (1/3-v) = -(delta r+v)*x ∧
    -tieFlow x (1/3-v) = -v-3*v^2/2+x^2/2 := by
  sorry

theorem above_rate (r : ℝ) (hr : 1/6<r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ A : ℝ, 0<A ∧ converges (fun u => Real.exp (delta r*u)*x u) A ∧
    (2*delta r < 1 → converges (fun u => Real.exp (2*delta r*u)*(1/3-e u))
      (A^2/(2*(1-2*delta r)))) ∧
    (2*delta r = 1 → converges (fun u => Real.exp u*(1/3-e u)/u) (A^2/2)) ∧
    (1 < 2*delta r → ∃ B : ℝ, 0<B ∧ converges (fun u => Real.exp u*(1/3-e u)) B) := by
  sorry

end YuleRatesChallenge
