module

public import DiscoSmallDuplication.RootDefs

@[expose] public section

namespace DiscoSmallDuplication

/-- The starting edge wins a cost tie against any internal edge. -/
def initialVotes (randomEdge : Bool) (t : GeneTree) : List ℕ :=
  match best .internal t with
  | [] => []
  | x :: _ =>
    let initial := if randomEdge then positions t else [t]
    initial.map fun r => if cost r ≤ cost x then checkedVote r else checkedVote x

def scanTable (randomEdge : Bool) (forest : List GeneTree) : Totals :=
  (rankedForests (forest.length - 1) forest).foldl (fun s trees =>
    match trees with
    | [t] =>
      let votes := initialVotes randomEdge t
      let n := votes.length
      if n > 0 && 2520 % n == 0 then
        votes.foldl (fun a i => addVote (2520/n) i a) s
      else addVote 1 4 s
    | _ => addVote 1 4 s) ⟨0,0,0,0,0⟩

/-- Forests in which only A experienced terminal births. -/
def oneSpecies : List (List GeneTree) :=
  let a := GeneTree.tip 0
  let other := [1,2,3].map GeneTree.tip
  [a :: other, a :: a :: other, .fork a a :: other, a :: a :: a :: other,
    .fork a a :: a :: other, .fork (.fork a a) a :: other]

def equalScores (t : Totals) : Bool :=
  t.invalid == 0 && t.ab == t.ac && t.ac == t.ad

end DiscoSmallDuplication
