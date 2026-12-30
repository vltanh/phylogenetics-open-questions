module

public import FilteredBinary.ClockDefs

@[expose] public section

namespace FilteredBinary

/-- Split edge t at a root with equal path products on its two sides. -/
def Balanced (t x y : ℝ) : Prop :=
  ∃ l m : ℝ, 0 < l ∧ l < 1 ∧ 0 < m ∧ m < 1 ∧ l * m = t ∧ l * x = m * y

def RootedClock (e : Edges) (j : Placement) : Prop :=
  match j with
  | .left => e.d * e.v = e.c ∧ Balanced e.u e.a e.c
  | .right => e.a * e.u = e.c ∧ Balanced e.v e.d e.c
  | .middle => e.a * e.u = e.d * e.v ∧ Balanced e.c 1 (e.a * e.u)

end FilteredBinary
