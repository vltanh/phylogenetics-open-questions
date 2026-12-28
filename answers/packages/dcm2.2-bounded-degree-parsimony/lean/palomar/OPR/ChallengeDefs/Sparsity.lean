import OPR.ChallengeDefs.Bounds

namespace OPR

def background : Taxon α → Bool := character (fun _ => none)

def difference (c : Clause α) (a : Taxon α) : Bool :=
  character c a != background a

def characterDistance (vars : List α) (c : Clause α) : Nat :=
  ((skeleton vars).leaves.filter (difference c)).length

end OPR
