import Mathlib

noncomputable section
namespace YuleRecovery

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
end YuleRecovery
