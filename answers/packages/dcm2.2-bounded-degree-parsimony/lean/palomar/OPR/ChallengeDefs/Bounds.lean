import OPR.ChallengeDefs.Structural

namespace OPR

namespace Skeleton

def leaves : Skeleton α → List α
  | .leaf a => [a]
  | .fork l r => l.leaves ++ r.leaves
  | .triple p q t => p.leaves ++ q.leaves ++ t.leaves

def degrees (parent : Bool) : Skeleton α → List Nat
  | .leaf _ => [if parent then 1 else 0]
  | .fork l r => (if parent then 3 else 2) :: (degrees true l ++ degrees true r)
  | .triple p q t => (if parent then 4 else 3) ::
      (degrees true p ++ degrees true q ++ degrees true t)

end Skeleton

def unrootedDegrees (vars : List α) : List Nat :=
  1 :: (skeletonComb vars).degrees true

def clauseSize (vars : List α) (c : Clause α) : Nat :=
  (vars.filter (fun v => (c v).isSome)).length

def outputMatrix (vars : List α) (cs : List (Clause α)) : List (List Bool) :=
  cs.map (fun c => (skeleton vars).leaves.map (character c))

end OPR
