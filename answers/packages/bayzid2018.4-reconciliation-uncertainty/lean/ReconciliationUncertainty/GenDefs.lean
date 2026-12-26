module

public import ReconciliationUncertainty.Defs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

def duplicationTotal {β : Type} [DecidableEq β] (S G : Tree β) : ℕ :=
  ((localSplits G).map fun p => if localDup S p.1 p.2 then 1 else 0).sum

def lossTotal {β : Type} [DecidableEq β] (S G : Tree β) (stem : Bool) : ℕ :=
  ((localSplits G).map fun p => localLoss S p.1 p.2).sum +
    if stem then mappedDepth S (support G) else 0

def eventPGF {α β : Type} [DecidableEq β] (σ : α → β) (S : Tree β) (P : Law α)
    (stem : Bool) (z w : ℝ) : ℝ :=
  avg P (fun G => z ^ duplicationTotal S (project σ G) * w ^ lossTotal S (project σ G) stem)

def independentJoin {α : Type} (P Q : Law α) : Law α :=
  P.flatMap fun p => Q.map fun q => (p.1 * q.1, node p.2 q.2)

def splitExpansion {α : Type} [DecidableEq α] (P : Law α) (C : Finset α)
    (lefts : Finset (Finset α)) (child : Finset α → Law α) : Law α :=
  lefts.toList.flatMap fun A =>
    (independentJoin (child A) (child (C \ A))).map fun p =>
      (branchProbability P A (C \ A) * p.1, p.2)

end ReconciliationUncertainty
