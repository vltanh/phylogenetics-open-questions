module

public import TriangleRegions.SmallDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

def κ (ρ : ℝ) := (3*ρ-2)/ρ^2
def K₂ (ρ t : ℝ) := (1-t)/(1-ρ*t)
def Kᵤ (ρ t : ℝ) := (1-t)*n ρ t/(1-ρ*t)^2
def c₃ (ρ : ℝ) := (3*ρ-1+Real.sqrt ((5*ρ-1)*(ρ-1)))/(2*ρ^2)

def bound (ρ B : ℝ) :=
  if ρ ≤ 1 then min (κ ρ) (K₂ ρ B)
  else min (c₃ ρ) (min ((2-B)/ρ) (Kᵤ ρ B))

def admissible (ρ B : ℝ) := 2 < 3*ρ ∧ B < 1 ∧ 0 < n ρ B

def fibre (ρ B : ℝ) := {a : ℝ | ∃ c : Cycle,
  c.valid .allowed ∧ c.M = ρ*c.P*c.K ∧ B < c.P ∧ c.K = a}

def diagonal (ρ t : ℝ) := ρ*(ρ+1)*t^3-6*ρ*t^2+3*(ρ+1)*t-2

end Small

end TriangleRegions
