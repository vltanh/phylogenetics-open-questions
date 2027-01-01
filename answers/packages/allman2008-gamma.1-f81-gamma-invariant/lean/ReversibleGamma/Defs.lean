module

public import Mathlib

@[expose] public noncomputable section

namespace ReversibleGamma

noncomputable def width (a d t : ℝ) := d + (1+t) ^ (-a)
noncomputable def warp (a b d t : ℝ) := (width a d t) ^ (-b)
noncomputable def speed (a b d t : ℝ) :=
  a*b * (width a d t)^(-b-1) * (1+t)^(-a-1)
noncomputable def score (a b d t : ℝ) :=
  (a+1)*d + (1-a*b)*(1+t)^(-a)
noncomputable def bend (a b d t : ℝ) :=
  (speed a b d t / ((1+t)*width a d t)) * score a b d t

/-- Length units absorb the scale of the gamma law. -/
noncomputable def survival (p α t : ℝ) := p + (1-p)*(1+t)^(-α)

structure Rates where
  p : ℝ
  shape : ℝ
  mass_nonneg : 0 ≤ p
  mass_lt_one : p < 1
  shape_pos : 0 < shape

/-- Local order places one positive pendant second on each side. All leaf distances are positive. -/
structure Geometry where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  a_nn : 0 ≤ a
  b_pos : 0 < b
  c_nn : 0 ≤ c
  d_pos : 0 < d
  e_nonneg : 0 ≤ e
  across_pos : 0 < e+a+c

inductive Reading | empty | left | right | both | cross | leftTriple | rightTriple | allFour
  deriving DecidableEq, Fintype

open Reading

def span (g : Geometry) : Reading → ℝ
  | empty => 0
  | left => g.a+g.b
  | right => g.c+g.d
  | both => (g.a+g.b)+(g.c+g.d)
  | cross => g.e+g.a+g.c
  | leftTriple => g.e+(g.a+g.b)+g.c
  | rightTriple => g.e+g.a+(g.c+g.d)
  | allFour => g.e+(g.a+g.b)+(g.c+g.d)

noncomputable def readings (r : Rates) (g : Geometry) (i : Reading) := survival r.p r.shape (span g i)

/-- Three Laplace readings at the two sides of a rectangle and their sum. -/
noncomputable def spectralTriple (r : Rates) (x y : ℝ) : ℝ × ℝ × ℝ :=
  (survival r.p r.shape x, survival r.p r.shape y, survival r.p r.shape (x+y))

/-- On an equilateral tripod, these two moments determine all partition weights. -/
noncomputable def tripodMoments (p α x : ℝ) := (survival p α (2*x), survival p α (3*x))

end ReversibleGamma
