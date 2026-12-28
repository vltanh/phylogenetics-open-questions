module

public import Mathlib

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

/-- Strict points, allowed hybrid edges of length zero, and limiting faces. -/
inductive Mode where
  | strict
  | allowed
  | closed
  deriving DecidableEq

def Mode.lower (m : Mode) (x : ℝ) := if m = .closed then 0 ≤ x else 0 < x
def Mode.upper (m : Mode) (x : ℝ) := if m = .strict then 0 < x else 0 ≤ x

abbrev Cycle := ℝ × ℝ × ℝ × ℝ
abbrev Params := Cycle × ℝ × ℝ × ℝ
abbrev Values := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Ratio := ℝ × ℝ × ℝ

namespace Cycle

variable (c : Cycle)
def g := c.1
def x := c.2.1
def h := c.2.2.1
def k := c.2.2.2

def proper := 0 < c.g ∧ c.g < 1 ∧ 0 < c.x ∧ c.x < 1
def valid (m : Mode) :=
  c.proper ∧ m.lower c.h ∧ m.upper (1-c.h) ∧ m.lower c.k ∧ m.upper (1-c.k)

def U := c.g^2 * c.h
def V := (1-c.g)^2 * c.k
def mix := c.g * (1-c.g)
def K := c.U + c.V + c.mix * (3-c.x)
def P := c.g + (1-c.g)*c.x
def Q := 1-c.g + c.g*c.x
def M := c.U + c.x*c.V + 2*c.mix
def N := c.x*c.U + c.V + 2*c.mix

def mirror : Cycle := (1-c.g,c.x,c.k,c.h)
def ratios : Ratio := (c.M / (c.K*c.P) - 1,c.N / (c.K*c.Q) - 1,1-c.x / (c.P*c.Q))

end Cycle

namespace Params

variable (p : Params)
def cycle : Cycle := p.1
def x := p.2.1
def y := p.2.2.1
def z := p.2.2.2
def stem (m : Mode) (s : ℝ) := 0 < s ∧ m.lower (1-s)
def valid (m : Mode) := p.cycle.valid m ∧ stem m p.x ∧ stem m p.y ∧ stem m p.z

/-- Scaled local concordance factors in the order X,Y,Z,XY,XZ,YZ. -/
def observe : Values :=
  (p.x*p.cycle.K, p.y*p.cycle.P, p.z*p.cycle.Q,
    p.x*p.y*p.cycle.M, p.x*p.z*p.cycle.N, p.y*p.z*p.cycle.x)

def mirror : Params := (p.cycle.mirror,p.x,p.z,p.y)

end Params

namespace Values

variable (d : Values)
def x := d.1
def y := d.2.1
def z := d.2.2.1
def xy := d.2.2.2.1
def xz := d.2.2.2.2.1
def yz := d.2.2.2.2.2
def pos := 0 < d.x ∧ 0 < d.y ∧ 0 < d.z ∧ 0 < d.xy ∧ 0 < d.xz ∧ 0 < d.yz
def ratios : Ratio := (d.xy/(d.x*d.y)-1, d.xz/(d.x*d.z)-1, 1-d.yz/(d.y*d.z))
def swapY : Values := (d.y,d.x,d.z,d.xy,d.yz,d.xz)
def swapZ : Values := (d.z,d.y,d.x,d.yz,d.xz,d.xy)
def mirror : Values := (d.x,d.z,d.y,d.xz,d.xy,d.yz)
def attainable (m : Mode) := ∃ p : Params, p.valid m ∧ p.observe = d

end Values

namespace Ratio

variable (v : Ratio)
def a := v.1
def b := v.2.1
def u := v.2.2
def valid := 0 < v.u ∧ v.u < 1

end Ratio

def identifiable (p : Params) :=
  ¬ p.observe.swapY.attainable .allowed ∧ ¬ p.observe.swapZ.attainable .allowed

/-- Relative boundary in the indicated domain. -/
def boundary {X : Type} [TopologicalSpace X] (domain test : X → Prop) (p : X) :=
  domain p ∧ p ∈ closure {q | domain q ∧ test q} ∧ p ∈ closure {q | domain q ∧ ¬ test q}

end TriangleRegions
