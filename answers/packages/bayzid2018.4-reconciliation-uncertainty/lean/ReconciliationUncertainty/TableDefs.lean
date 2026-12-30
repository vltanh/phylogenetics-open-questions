module

public import ReconciliationUncertainty.NoiseDefs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

def treePairs {α : Type} (xs ys : List (Tree α)) : List (Tree α) :=
  xs.flatMap fun x => ys.map (node x)

def expandTable {α : Type} [DecidableEq α]
    (rows : Finset α → Finset (Finset α × Finset α)) : ℕ → Finset α → List (Tree α)
  | 0, _ => []
  | k+1, C =>
    if C.card = 1 then C.toList.map leaf
    else (rows C).toList.flatMap fun e =>
      treePairs (expandTable rows k e.1) (expandTable rows k e.2)

end ReconciliationUncertainty
