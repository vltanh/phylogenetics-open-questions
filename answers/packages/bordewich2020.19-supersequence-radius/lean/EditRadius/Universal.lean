module

public import EditRadius.Types
public import EditRadius.Transfer
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

def rowScript (W X : Word) := shortTrace W X.toFinset X

theorem row_script (W X : Word) : optimumScript W X X.toFinset (rowScript W X) := by
  sorry

theorem sample_transfer {W S T X : Word} {r : ℕ}
    (size : lev W S ≤ 2*r) (hx : lev W X ≤ r) (good : lev S X ≤ r)
    (p : profile (partitionGrid W (2*r)) (2*r) W none (rowScript W S) =
      profile (partitionGrid W (2*r)) (2*r) W none (rowScript W T))
    (keys : traceKeys (partitionGrid W (2*r)) 0 (rowScript W S) ∩
      query (partitionGrid W (2*r)) (2*r) (rowScript W X) ⊆
      traceKeys (partitionGrid W (2*r)) 0 (rowScript W T)) :
    lev T X ≤ lev S X := by
  sorry

end EditRadius
