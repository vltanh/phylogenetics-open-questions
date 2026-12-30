module

public import TripletMax.FullDefs

@[expose] public section

namespace TripletMax

/-- A rooted caterpillar has a leaf child at every fork. -/
def Caterpillar : Tree → Prop
  | .leaf _ => True
  | .fork l r => Caterpillar l ∧ Caterpillar r ∧
      ((∃ x, l = .leaf x) ∨ (∃ x, r = .leaf x))

def CombFamily (X : Clade) (P : Family) : Prop :=
  species P = X ∧ ∀ t ∈ P, On X t ∧ Caterpillar t

end TripletMax
