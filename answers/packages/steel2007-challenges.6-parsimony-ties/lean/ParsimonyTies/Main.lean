module
public import ParsimonyTies.Twigs
public section

namespace ParsimonyTies.TreeGoals

def stochastic_ties_dominated : Prop := ∀ {n r k : ℕ} (_ : 5 ≤ n) (_ : 2 ≤ r) (_ : 16 ≤ k)
    (C : Finset (Graph n)) (_ : representsTrees C) (D : Rule n r k)
    (_ : stochastic C D) (_ : ∀ x T, 0 < D x T ↔ minimumScore C x T),
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T)

end ParsimonyTies.TreeGoals
