import EvenFive.StatementExtremizers

namespace EvenFive
open RTree

def IsEven : RTree → Prop
  | .leaf => True
  | .node l r =>
      (leaves l ≤ leaves r+1 ∧ leaves r ≤ leaves l+1) ∧ IsEven l ∧ IsEven r

/-- An optimal host splits evenly at every node with at least five leaves. -/
def BalancedFromFive : RTree → Prop
  | .leaf => True
  | .node l r =>
      (5≤leaves l+leaves r →
        leaves l ≤ leaves r+1 ∧ leaves r ≤ leaves l+1) ∧
      BalancedFromFive l ∧ BalancedFromFive r

end EvenFive
