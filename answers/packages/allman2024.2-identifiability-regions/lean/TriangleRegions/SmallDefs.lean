module

public import TriangleRegions.Defs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Small

abbrev Point := ℝ × ℝ × ℝ
abbrev Input := Cycle × ℝ × ℝ

namespace Point
variable (z : Point)
def ρ := z.1
def A := z.2.1
def B := z.2.2
def m := z.ρ*z.A*z.B
def swap : Point := (z.ρ,z.B,z.A)
def pos := 0 < z.ρ ∧ 0 < z.A ∧ 0 < z.B
end Point

namespace Input
variable (p : Input)
def c := p.1
def a := p.2.1
def b := p.2.2
def valid := p.c.valid .allowed ∧ 0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b < 1
def aboveS : Point := (p.c.x/(p.c.P*p.c.Q),p.a*p.c.P,p.b*p.c.Q)
def aboveA : Point := (p.c.M/(p.c.K*p.c.P),p.a*p.c.K,p.b*p.c.P)
end Input

def n (ρ t : ℝ) := 2-ρ*t*(3-t)
def q (ρ l g : ℝ) := (1-ρ*l)*g*(g-1+l)+(ρ-1)*l
def D (ρ l g : ℝ) := g*(1-ρ*l)+(ρ-1)*l
def V (ρ A t : ℝ) := (1-t)*n ρ t-A*(1-ρ*t)^2
def C (ρ A : ℝ) := ρ^2*A^2-(3*ρ-1)*A+1
def I (ρ A : ℝ) := A*ρ^2-3*ρ+2
def F (ρ A B : ℝ) := 1-A-B+ρ*A*B

namespace Point
variable (z : Point)
def inS := ∃ p : Input, p.valid ∧ p.aboveS = z
def inA := ∃ p : Input, p.valid ∧ p.aboveA = z
def identifiedS := ¬z.inA ∧ ¬z.swap.inA
def identifiedA := ¬z.inS ∧ ¬z.swap.inA
def sTest := z.pos ∧ z.ρ < 1 ∧ z.A < 1 ∧ z.B < 1 ∧ 0 < F z.ρ z.A z.B
def lowTest := I z.ρ z.A < 0 ∧ 0 < F z.ρ z.A z.B
def highTest := z.ρ*z.A < 2-z.B ∧ 0 < V z.ρ z.A z.B ∧ (z.A ≤ 1 ∨ C z.ρ z.A < 0)
def aTest :=
  z.pos ∧ z.B < 1 ∧ ((z.ρ ≤ 1 ∧ z.lowTest) ∨ (1 < z.ρ ∧ z.highTest))
def sFront := 0 ≤ I z.ρ z.A ∧ 0 ≤ I z.ρ z.B ∧ (I z.ρ z.A = 0 ∨ I z.ρ z.B = 0)
def aFront := 1 < z.ρ ∧ z.A < 1 ∧ V z.ρ z.B z.A = 0
end Point

def cut (ρ A B : ℝ) :=
  ∃ c : Cycle, c.valid .allowed ∧ c.M = ρ*c.P*c.K ∧ A < c.K ∧ B < c.P

def large (s : ℝ) := ∃ (c : Cycle) (p : ℝ), c.valid .allowed ∧ 0 < p ∧ p < 1 ∧ p*c.K = s
def small (s : ℝ) := ∃ (c : Cycle) (p : ℝ), c.valid .allowed ∧ 0 < p ∧ p < 1 ∧ p*c.P = s

end Small

end TriangleRegions
