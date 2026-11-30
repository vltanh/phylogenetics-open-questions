import Mathlib

/-! Yule recovery at the probability generating function / expected count level.
The stochastic derivation of the count inputs is in docs/paper.tex.
This is a draft, not a kernel-checked build. -/

namespace YuleRecovery

def geom (u z : ℝ) : ℝ := u * z / (1 - (1 - u) * z)
def den (u p : ℝ) : ℝ := p + (1 - p) * u
def weight (u p : ℝ) : ℝ := p / den u p
def effective (u p v : ℝ) : ℝ := u * v / den u p

def survivorMass (F : ℝ → ℝ) (p : ℝ) : ℝ := 1 - F (1-p)

def oldCount (F G : ℝ → ℝ) (p z : ℝ) : ℝ :=
  F (1-p+p*G z) - F (1-p)

/-- Per pre-catastrophe expected genus, including derived genera.
B is the no-shock monotypic-founder PGF at the recovery time;
c = exp(-g*t), G is the one-species growth PGF. -/
def expectedCount (F G B : ℝ → ℝ) (p c z : ℝ) : ℝ :=
  oldCount F G p z + survivorMass F p / c * (B z - c * G z)

def recovery (F G B : ℝ → ℝ) (p c z : ℝ) : ℝ :=
  B z + c * (oldCount F G p z / survivorMass F p - G z)

theorem geomDen_pos (u z : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hz1 : z ≤ 1) : 0 < 1 - (1-u)*z := by
  sorry

theorem geom_range (u z : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ geom u z ∧ geom u z ≤ 1 := by
  sorry

theorem geom_sub (u x y : ℝ) (hx : 1-(1-u)*x ≠ 0)
    (hy : 1-(1-u)*y ≠ 0) :
    geom u x - geom u y =
      u*(x-y)/((1-(1-u)*x)*(1-(1-u)*y)) := by
  sorry

theorem kernel_identity (u p v z : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hv : 0 < v) (hv1 : v ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    geom u (1-p+p*geom v z) - geom u (1-p) =
      weight u p * geom (effective u p v) z := by
  sorry

theorem exact_recovery (F G B : ℝ → ℝ) (p c z : ℝ)
    (hc : c ≠ 0) (hZ : survivorMass F p ≠ 0) :
    expectedCount F G B p c z / (survivorMass F p / c) =
      recovery F G B p c z := by
  sorry

theorem normalized_mass (F G B : ℝ → ℝ) (p c : ℝ)
    (hF : F 1 = 1) (hG : G 1 = 1) (hB : B 1 = 1) (hc : c ≠ 0) :
    expectedCount F G B p c 1 = survivorMass F p / c := by
  sorry

theorem recovery_endpoints (F G B : ℝ → ℝ) (p c : ℝ)
    (hF : F 1 = 1) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hB0 : B 0 = 0) (hB1 : B 1 = 1)
    (hZ : survivorMass F p ≠ 0) :
    recovery F G B p c 0 = 0 ∧ recovery F G B p c 1 = 1 := by
  sorry

theorem event_contraction (c x y j : ℝ) (hc : 0 ≤ c) :
    |(c*x+j)-(c*y+j)| = c*|x-y| := by
  sorry

theorem event_bound (c x y j : ℝ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(c*x+j)-(c*y+j)| ≤ c := by
  sorry

end YuleRecovery
