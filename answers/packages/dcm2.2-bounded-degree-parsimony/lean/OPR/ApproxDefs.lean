module

public import OPR.CutDefs

@[expose] public section

namespace OPR

variable {α : Type}

def discrepancy (t : BTree α) (χ ψ : α → Bool) : Nat :=
  (t.leaves.filter (fun x => χ x != ψ x)).length

def totalDistance (vars : List α) (cs : List (BinaryCharacter α)) : Nat :=
  (cs.map (siteDistance vars)).sum

end OPR
