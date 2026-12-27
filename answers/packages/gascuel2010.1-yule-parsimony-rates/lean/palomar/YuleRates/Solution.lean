module
public import YuleRates.Results
public noncomputable section

namespace YuleRatesChallenge
open YuleRates Filter Set

theorem change_variables (r s d : ℝ) :
    singletonFlow r s d - singletonFlow r d s = biasFlow r (s-d) (1-s-d) ∧
    -(singletonFlow r s d + singletonFlow r d s) = tieFlow (s-d) (1-s-d) :=
  YuleRates.change_variables r s d

theorem subcritical_constants (r : ℝ) (hr : 0 < r) (hc : r < 1/6) :
    0 < base r ∧ (base r)^2=(1-2*r)*(1-6*r) ∧ base r < 1-2*r ∧
    2*base r < damping r :=
  YuleRates.subcritical_constants r hr hc

theorem shifted_field (r b y z : ℝ) (hb : b^2=(1-2*r)*(1-6*r)) :
    biasFlow r (b+y) (2*r-z) = -z*(b+y) ∧
    -tieFlow (b+y) (2*r-z) = b*y-damping r*z+y^2/2-3*z^2/2 :=
  YuleRates.shifted_field r b y z hb

theorem inward_faces (a b z y : ℝ) (ab : 2*b<a) (hb : 0<b)
    (hz : 0<z) (hy : 0<y) :
    0 < b*y+y^2/2 ∧
    -z*(b+z)-(b*z-a*z+z^2/2-3*z^2/2) = (a-2*b)*z ∧ 0 < (a-2*b)*z :=
  YuleRates.inward_faces a b z y ab hb hz hy

theorem tie_acceleration (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun s => tieFlow (x s) (e s))
      ((3*e u-2)*tieFlow (x u) (e u) + (x u)^2*(2*r-e u)) u :=
  YuleRates.tie_acceleration r x e h u hu

theorem invariant_region (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    0 < x u ∧ e u < 1/3 ∧ e u < 2*r ∧
    (r < 1/6 → 0 < 2*r-e u ∧ 2*r-e u < x u-base r) :=
  YuleRates.invariant_region r hr x e h u hu

theorem positive_tie_derivative (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (u : ℝ) (hu : 0 < u) : 0 < tieFlow (x u) (e u) :=
  YuleRates.positive_tie_derivative r hr x e h u hu

theorem accuracy_monotone (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    StrictAntiOn (fun u => accuracy (x u)) (Ici 0) ∧ StrictMonoOn e (Ici 0) :=
  YuleRates.accuracy_monotone r hr x e h

theorem uniform_subcritical (r : ℝ) (hr : 0<r) (hc : r<1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (u : ℝ) (hu : 0 ≤ u) :
    1-3*r < accuracy (base r) ∧ accuracy (base r) < accuracy (x u) :=
  YuleRates.uniform_subcritical r hr hc x e h u hu

theorem zero_stationary : Trajectory 0 (fun _ => 1) (fun _ => 0) :=
  YuleRates.zero_stationary

theorem perron_ratio (a b y z : ℝ) (hy : y ≠ 0) :
    ((b*y-a*z+y^2/2-3*z^2/2)*y - z*(-z*(b+y)))/y^2 =
      b-a*(z/y)+b*(z/y)^2+y/2*(1-(z/y)^2) :=
  YuleRates.perron_ratio a b y z hy

theorem subcritical_rate (r : ℝ) (hr : 0<r) (hc : r<1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ C : ℝ, 0 < C ∧ converges (fun u => (x u-base r)*Real.exp (slow r*u)) C ∧
      converges (fun u => (2*r-e u)*Real.exp (slow r*u)) (slow r / base r*C) :=
  YuleRates.subcritical_rate r hr hc x e h

theorem critical_algebra (x v : ℝ) (hx : x ≠ 0) :
    let R := 1/x^2
    let w := v*R
    let dx := -v*x
    let dv := -v-3*v^2/2+x^2/2
    let dR := -2*dx/x^3
    let dw := dv*R+v*dR
    dR=2*w ∧ dw=1/2-(1-v/2)*w ∧ dR+2*dw=1+dR^2/(4*R) :=
  YuleRates.critical_algebra x v hx

theorem critical_rate (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    (∃ C : ℝ, converges (fun u => 1/(x u)^2-u-Real.log u/4) C) ∧
    converges (fun u => Real.sqrt u*(accuracy (x u)-1/2)) (1/2) ∧
    converges (fun u => u*(1/3-e u)) (1/2) :=
  YuleRates.critical_rate x e h

theorem above_field (r x v : ℝ) :
    biasFlow r x (1/3-v) = -(delta r+v)*x ∧
    -tieFlow x (1/3-v) = -v-3*v^2/2+x^2/2 :=
  YuleRates.above_field r x v

theorem above_rate (r : ℝ) (hr : 1/6<r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ A : ℝ, 0<A ∧ converges (fun u => Real.exp (delta r*u)*x u) A ∧
    (2*delta r < 1 → converges (fun u => Real.exp (2*delta r*u)*(1/3-e u))
      (A^2/(2*(1-2*delta r)))) ∧
    (2*delta r = 1 → converges (fun u => Real.exp u*(1/3-e u)/u) (A^2/2)) ∧
    (1 < 2*delta r → ∃ B : ℝ, 0<B ∧ converges (fun u => Real.exp u*(1/3-e u)) B) :=
  YuleRates.above_rate r hr x e h

end YuleRatesChallenge
