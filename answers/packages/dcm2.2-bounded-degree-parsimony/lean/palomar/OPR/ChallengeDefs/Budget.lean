import OPR.ChallengeDefs.Reduction

namespace OPR

def booleanUnsatisfied (vars : List α) (cs : List (Clause α)) (a : α → Bool) : Nat :=
  (cs.map (fun c => if clauseTrue vars c a then 0 else 1)).sum

end OPR
