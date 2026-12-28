module

public import TriangleRegions.Defs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

/-- The odds of the nonhybrid factor on the inheritance side g. -/
def Cycle.odds (c : Cycle) := c.P/(1-c.P)

namespace Ratio

variable (v : Ratio) (r : ℝ)
def A := 1+v.u*r
def F := 1+2*v.u*r+v.u*r^2
def D := v.a*r*v.A r + v.b*(1+r)
def E₁ := v.D r + v.b - v.u*r
def E₂ := v.D r + v.a*v.u*r^2 - v.u*r
def N₁ := v.F r * (v.u*r-v.b) - v.A r * v.D r
def N₂ := v.F r * (1-v.a*r) - (1+r) * v.D r

def cycle : Cycle :=
  (v.u*r*(1+r)/v.F r, (1-v.u)*r / (v.A r * (1+r)),
    v.N₁ r / (v.u*r*(1+r)*v.D r), v.u*r*v.N₂ r / (v.A r * v.D r))

def regular := v.valid ∧ 0 < r ∧ 0 < v.D r
def feasible (m : Mode) :=
  v.regular r ∧ m.lower (v.N₁ r) ∧ m.upper (v.E₁ r) ∧ m.lower (v.N₂ r) ∧ m.upper (v.E₂ r)

end Ratio

namespace Values

variable (d : Values) (r : ℝ)

def J := d.ratios.u*r - d.x*d.ratios.D r
def Y := r - d.y*(1+r)
def Z := 1 - d.z*d.ratios.A r

def lift : Params :=
  (d.ratios.cycle r,d.x*(d.ratios.D r)/(d.ratios.u*r), d.y*(1+r)/r, d.z*d.ratios.A r)

def feasible (m : Mode) :=
  d.pos ∧ d.ratios.feasible r m ∧ m.lower (d.J r) ∧ m.lower (d.Y r) ∧ m.lower (d.Z r)

end Values

end TriangleRegions
