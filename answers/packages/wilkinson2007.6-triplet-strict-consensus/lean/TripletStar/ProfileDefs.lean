module

public import TripletStar.WeightedDefs

@[expose] public section
namespace TripletStar

/-- A profile of contrary binary votes with a certified score and positive margin. -/
def Forces (P : List Tree) (s d : Nat) : Prop :=
  (∀ t ∈ P, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t) ∧
  (binary center).value P = s ∧ 0 < d ∧
  ∀ u : Candidate, u.full → ¬ sameClusters u (binary center) → u.value P + d ≤ s

end TripletStar
