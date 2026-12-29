module

public import DiscoSmallDuplication.RootDefs

@[expose] public section

namespace DiscoSmallDuplication

/-- Tally forced AB, ambiguous AB, forced absence of AB, and no votes.
Any other combination is an error. -/
def edgeBin (votes : List ℕ) : ℕ :=
  match votes.eraseDups with
  | [0] => 0
  | [1] => 1
  | [2] | [3] => 3
  | [1,2] | [2,1] | [1,3] | [3,1] => 2
  | [2,3] | [3,2] => 3
  | _ => 4

def edgeClasses (forest : List GeneTree) : Totals :=
  (rankedForests (forest.length - 1) forest).foldl (fun s trees =>
    match trees with
    | [t] => addVote 1 (edgeBin ((best .allEdges t).map checkedVote)) s
    | _ => addVote 1 4 s) ⟨0,0,0,0,0⟩

end DiscoSmallDuplication
