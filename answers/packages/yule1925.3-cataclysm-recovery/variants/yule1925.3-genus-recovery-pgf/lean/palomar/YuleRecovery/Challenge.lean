import Mathlib

namespace YuleRecovery
noncomputable section

/-- PGF of a positive geometric law with mean 1+r. -/
def geom (r z : ℝ) : ℝ := z / (1 + r * (1 - z))

/-- Probability that a genus with geometric excess r survives thinning. -/
def weight (r p : ℝ) : ℝ := p * (1 + r) / (1 + r * p)

def excess (s a : ℝ) : ℝ := Real.exp (s * a) - 1

/-- Finite-time Yule age averaging, including the primordial atom. -/
def ageAvg (g T : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.exp (-g * T) * f T +
    ∫ a in (0 : ℝ)..T, g * Real.exp (-g * a) * f a

def survivors (s g T p : ℝ) : ℝ :=
  ageAvg g T (fun a => weight (excess s a) p)

def newGenus (s g t z : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..t, g * Real.exp (-g * a) * geom (excess s a) z

/-- Recovery PGF: thin, discard empty genera, grow each remaining
species, and add the expected contribution of new genera. -/
def post (s g T t p z : ℝ) : ℝ :=
  Real.exp (-g * t) *
      ageAvg g T (fun a =>
        geom (excess s a) (1 - p + p * geom (excess s t) z) -
          geom (excess s a) (1 - p)) /
      ageAvg g T (fun a => 1 - geom (excess s a) (1 - p)) +
    newGenus s g t z

theorem geom_comp (r u z : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (hz : z ≤ 1) :
    geom r (geom u z) = geom (r + u + r * u) z := by
  sorry

theorem thin_geom (r p y : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) (hy : y ≤ 1) :
    geom r (1 - p + p * y) - geom r (1 - p) =
      weight r p * geom (r * p) y := by
  sorry

theorem survival_geom (r p : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    1 - geom r (1 - p) = weight r p := by
  sorry

theorem thin_grow (r u p z : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hz : z ≤ 1) :
    geom r (1 - p + p * geom u z) - geom r (1 - p) =
      weight r p * geom (r * p + u + r * p * u) z := by
  sorry

theorem survivors_pos (s g T p : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hT : 0 ≤ T) (hp : 0 < p) : 0 < survivors s g T p := by
  sorry

theorem recovery_formula (s g T t p z : ℝ)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hz : z ≤ 1) :
    post s g T t p z =
      Real.exp (-g * t) *
        ageAvg g T (fun a =>
          weight (excess s a) p *
            geom (excess s a * p + excess s t +
              excess s a * p * excess s t) z) /
        survivors s g T p + newGenus s g t z := by
  sorry

end
end YuleRecovery
