import EvenFive.StatementCore

namespace EvenFive
open RTree

def BalancedAboveFour : RTree → Prop
  | .leaf => True
  | .node l r =>
      (8≤leaves l + leaves r → leaves l=leaves r) ∧
      BalancedAboveFour l ∧ BalancedAboveFour r

def threeBaseFlipped : RTree := .node (.node .leaf .leaf) .leaf

inductive ThreeExtremal : RTree → Prop
  | base_left : ThreeExtremal threeBase
  | base_right : ThreeExtremal threeBaseFlipped
  | fork {l r : RTree} (hl : ThreeExtremal l) (hr : ThreeExtremal r)
      (heq : leaves l=leaves r) : ThreeExtremal (.node l r)

end EvenFive
