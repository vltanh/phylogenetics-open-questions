module

public import PLRDiameter.MetricDefs

@[expose] public section

namespace PLRDiameter.SpeciesShape

/-- Maximum species root-to-leaf distance, in unit edges. -/
def height : SpeciesShape → Nat
  | .tip => 0
  | .fork l r => 1 + max l.height r.height

/-- A deepest leaf, choosing the left child on ties. -/
def deepest : SpeciesShape → Path
  | .tip => []
  | .fork l r => if r.height ≤ l.height then false :: l.deepest else true :: r.deepest

/-- Put the whole fixed-size population at one selected species leaf. -/
def concentrated (p : Path) (m : Nat) : Path → Nat := fun q => if q = p then m else 0

/-- A binary caterpillar with n+1 species leaves. -/
def caterpillar : Nat → SpeciesShape
  | 0 => .tip
  | n + 1 => .fork (caterpillar n) .tip

end PLRDiameter.SpeciesShape
