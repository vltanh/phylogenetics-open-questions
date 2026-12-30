module

public import Discordance.ClockDefs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance

/-- Before coalescence the alternative sister pairs communicate at rates a and b. -/
def pairRates (c a b : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,a,c,0], ![b,0,0,c], 0, 0]

def pairCalls (u v : ℝ) : Fin 4 → ℝ := ![u,u,u+2*v/3,u-v/3]

/-- A scalar concordance frequency at stopping rate s. -/
def tripletCurve (c a b u v s : ℝ) : ℝ :=
  u + c * v / 3 * (2 * (s + (c + a + b)) - 3 * a) / ((s+c) * (s+(c+a+b)))

/-- Existence of a terminal call contrast and a paralog concordance probability. -/
def calibration (u v ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ ∃ ν q : ℝ, (0 ≤ ν ∧ ν ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧
    u = (1-ρ) / 3 + ρ*q ∧ v = (1-ρ)*ν

/-- Joint masses of discordant calls in the priority order copy, exchange, sorting, mutation. -/
def causes (c a b u v s ρ : ℝ) : Fin 4 → ℝ :=
  ![2*ρ/3 + 1/3 - u,
    (2/3)*(1-ρ-c*v/(s+c))*a/(s+c+a) + c*v*a/((s+c)*(s+(c+a+b))),
    2*s*(2*(1-ρ)+v)/(9*(s+c+a)),
    2*(c+s/3)*(1-ρ-v)/(3*(s+c+a))]

def causeLaw (c a b u v s ρ : ℝ) (i : Fin 4) : ℝ :=
  causes c a b u v s ρ i / (1-tripletCurve c a b u v s)

end Discordance
