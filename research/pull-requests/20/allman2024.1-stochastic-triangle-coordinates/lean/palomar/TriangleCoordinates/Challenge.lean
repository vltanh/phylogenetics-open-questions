import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext

/-! Six scaled quartet coordinates for a central three-cycle.
The forward map is Proposition 36(a) of Allman--Baños--Garrote-Lopez--Rhodes
(2024), with each of α, β, η, δ, ε, ζ multiplied by three. -/

namespace TriangleCoordinates

noncomputable section

@[ext] structure Parameters where
  g : ℝ
  x : ℝ
  l₁ : ℝ
  l₂ : ℝ
  l₃ : ℝ
  h₁ : ℝ
  h₂ : ℝ

@[ext] structure Coordinates where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

/-- Positive finite tree-edge lengths, nonnegative finite hybrid-edge lengths,
and both parental inheritance probabilities positive. -/
def Stochastic (p : Parameters) : Prop :=
  0 < p.g ∧ p.g < 1 ∧ 0 < p.x ∧ p.x < 1 ∧
  0 < p.l₁ ∧ p.l₁ < 1 ∧ 0 < p.l₂ ∧ p.l₂ < 1 ∧
  0 < p.l₃ ∧ p.l₃ < 1 ∧ 0 < p.h₁ ∧ p.h₁ ≤ 1 ∧ 0 < p.h₂ ∧ p.h₂ ≤ 1

def observe (p : Parameters) : Coordinates where
  a := p.l₁ * p.l₂ * (p.g ^ 2 * p.h₁ + 2*p.g*(1-p.g) + (1-p.g)^2*p.h₂*p.x)
  b := p.l₁ * (p.g ^ 2 * p.h₁ + p.g*(1-p.g)*(3-p.x) + (1-p.g)^2*p.h₂)
  c := p.l₂ * (p.g + (1-p.g)*p.x)
  d := p.l₃ * (1-p.g + p.g*p.x)
  e := p.l₁ * p.l₃ * (p.g ^ 2 * p.h₁*p.x + 2*p.g*(1-p.g) + (1-p.g)^2*p.h₂)
  f := p.x*p.l₂*p.l₃

def radius (p : Parameters) : ℝ := p.l₃ - (observe p).d

def delta (o : Coordinates) : ℝ := o.c*o.d-o.f
def U (o : Coordinates) (r : ℝ) : ℝ := o.c*r+delta o
def V (o : Coordinates) (r : ℝ) : ℝ := o.d+r
def W (o : Coordinates) (r : ℝ) : ℝ := U o r*V o r-o.f*r
def P (o : Coordinates) (r : ℝ) : ℝ :=
  (o.a-o.b*o.c)*r*V o r+(o.e-o.b*o.d)*U o r
def H₁ (o : Coordinates) (r : ℝ) : ℝ :=
  (2*o.b*U o r-o.a*r)*(V o r)^2-2*o.e*U o r*V o r+o.e*o.f*r
def H₂ (o : Coordinates) (r : ℝ) : ℝ :=
  (2*o.b*V o r-o.e)*(U o r)^2-2*o.a*U o r*V o r*r+o.a*o.f*r^2

/-- A coordinate-only prerequisite, with no unobserved network parameter. -/
def Basic (o : Coordinates) : Prop :=
  0 < o.c ∧ o.c < 1 ∧ 0 < o.d ∧ o.d < 1 ∧ 0 < o.f ∧ 0 < delta o

/-- A scalar feasibility certificate. All expressions here are polynomials in r;
the largest degree is four. -/
def Feasible (o : Coordinates) (r : ℝ) : Prop :=
  0 < r ∧ U o r < r ∧ V o r < 1 ∧
  0 < P o r ∧ P o r < r*delta o ∧
  0 < H₁ o r ∧ delta o*H₁ o r ≤ r*P o r*U o r ∧
  0 < H₂ o r ∧ r*H₂ o r ≤ P o r*V o r*delta o

/-- Explicit rational reconstruction; on a feasible certificate all denominators
are strictly positive. -/
def recover (o : Coordinates) (r : ℝ) : Parameters where
  g := U o r*r/W o r
  x := o.f*r/(U o r*V o r)
  l₁ := P o r/(r*delta o)
  l₂ := U o r/r
  l₃ := V o r
  h₁ := delta o*H₁ o r/(r*P o r*U o r)
  h₂ := r*H₂ o r/(P o r*V o r*delta o)

end

end TriangleCoordinates

namespace TriangleCoordinatesChallenge

open TriangleCoordinates

theorem stochastic_image (o : Coordinates) :
    (∃ p : Parameters, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r : ℝ, Feasible o r := by
  sorry

theorem recover_stochastic (o : Coordinates) (r : ℝ) (ho : Basic o) (hr : Feasible o r) :
    Stochastic (recover o r) := by
  sorry

theorem observe_recover (o : Coordinates) (r : ℝ) (ho : Basic o) (hr : Feasible o r) :
    observe (recover o r) = o := by
  sorry

theorem recover_observe (p : Parameters) (hp : Stochastic p) :
    recover (observe p) (radius p) = p := by
  sorry

theorem fibre_characterization (o : Coordinates) (ho : Basic o) (p : Parameters) :
    (Stochastic p ∧ observe p = o) ↔
      ∃ r : ℝ, Feasible o r ∧ recover o r = p := by
  sorry

theorem recover_injective (o : Coordinates) (ho : Basic o) (r s : ℝ)
    (hr : Feasible o r) (hs : Feasible o s)
    (heq : recover o r = recover o s) :
    r = s := by
  sorry

theorem feasible_signs (o : Coordinates) (r : ℝ) (ho : Basic o) :
    Feasible o r ↔
      delta o/(1-o.c) < r ∧ r < 1-o.d ∧
      0 < P o r ∧ 0 < r*delta o-P o r ∧
      0 < H₁ o r ∧ 0 ≤ r*P o r*U o r-delta o*H₁ o r ∧
      0 < H₂ o r ∧ 0 ≤ P o r*V o r*delta o-r*H₂ o r := by
  sorry

theorem objective_values (F : Coordinates → ℝ) (z : ℝ) :
    (∃ p : Parameters, Stochastic p ∧ F (observe p) = z) ↔
      ∃ o : Coordinates, Basic o ∧ (∃ r : ℝ, Feasible o r) ∧ F o = z := by
  sorry

end TriangleCoordinatesChallenge
