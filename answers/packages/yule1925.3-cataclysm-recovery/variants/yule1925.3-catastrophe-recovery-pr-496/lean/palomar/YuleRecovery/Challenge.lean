import Mathlib

noncomputable section
namespace YuleRecoveryChallenge

def geom (x z : ℝ) : ℝ := x * z / (1 - (1-x)*z)
def thinDen (p x : ℝ) : ℝ := p + (1-p)*x
def thinParam (p x : ℝ) : ℝ := x / thinDen p x
def survive (p x : ℝ) : ℝ := p / thinDen p x

def mix (r u : ℝ) (f : ℝ → ℝ) : ℝ :=
  u ^ r * f u + ∫ x in u..1, r * x ^ (r-1) * f x

def survivorPGF (r u p z : ℝ) : ℝ :=
  mix r u (fun x => geom x (1-p+p*z) - geom x (1-p)) /
    mix r u (survive p)

def recoveryPGF (r u p a z : ℝ) : ℝ :=
  a ^ r * survivorPGF r u p (geom a z) +
    ∫ y in a..1, r * y ^ (r-1) * geom y z

def explicitPGF (r u p a z : ℝ) : ℝ :=
  a ^ r * (mix r u (fun x => survive p x * geom (thinParam p x * a) z) /
    mix r u (survive p)) +
    ∫ y in a..1, r * y ^ (r-1) * geom y z
theorem thin_identity {p x z : ℝ}
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    geom x (1-p+p*z) - geom x (1-p) =
      survive p x * geom (thinParam p x) z := by
  sorry

theorem geom_comp {x a z : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    geom x (geom a z) = geom (x*a) z := by
  sorry

theorem recovery_pgf {r u p a z : ℝ}
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    recoveryPGF r u p a z = explicitPGF r u p a z := by
  sorry

theorem mixture_event_bound {w b c d : ℝ} (hw : 0 ≤ w)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    |(w*b+d)-(w*c+d)| ≤ w := by
  sorry
end YuleRecoveryChallenge
