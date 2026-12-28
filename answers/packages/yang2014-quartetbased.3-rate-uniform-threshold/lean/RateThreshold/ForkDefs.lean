module

public import RateThreshold.HighDefs

@[expose] public section
namespace RateThreshold

inductive Fork
  | leaf
  | node (left right : Fork)

def leaves : Fork → ℕ
  | .leaf => 1
  | .node x y => leaves x + leaves y

def hasLarge (n : ℕ) : Fork → Prop
  | .leaf => False
  | .node x y =>
    (3 ≤ leaves x + leaves y ∧ leaves x + leaves y + 3 ≤ n) ∨ hasLarge n x ∨ hasLarge n y

end RateThreshold
