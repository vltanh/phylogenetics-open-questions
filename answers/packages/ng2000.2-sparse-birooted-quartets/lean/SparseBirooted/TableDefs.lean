module

public import SparseBirooted.CostDefs

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

/-- Store feasible subsets in order of increasing cardinality. -/
def table (Q : List (Quartet α)) (U : Finset α) : Nat → Finset (Finset α)
  | 0 => ∅
  | k+1 =>
    let prev := table Q U k
    prev ∪ (U.powersetCard (k+1)).filter (fun S =>
      S.card = 1 ∨ ∃ A ∈ S.powerset, 0 < A.card ∧ 0 < (S \ A).card ∧
        (∀ q ∈ Q, CompatibleSplit A (S \ A) q) ∧ A ∈ prev ∧ (S \ A) ∈ prev)

def decideTable (L : List α) (Q : List (Quartet α)) (x y : α) : Bool :=
  let S := (coreTaxa L Q x y).toFinset
  decide (S ∈ table (core Q x y) S S.card)

end SparseBirooted
