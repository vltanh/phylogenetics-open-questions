module

public import SprtaAugmentation.DisplayDefs

@[expose] public section

namespace SprtaAugmentation

/-- A cherry and its sibling. Moving the first tip to the third changes
the displayed rooted triple. -/
def block (i : ℕ) : Tree ℕ ℕ :=
  .fork (6*i+5) [] []
    (.fork (6*i+4) [] [] (.tip (6*i+1) [i] []) (.tip (6*i+2) [] []))
    (.tip (6*i+3) [] [i])

def blocks : ℕ → Tree ℕ ℕ
  | 0 => .tip 0 [] []
  | n + 1 => .fork (6*n+6) [] [] (block n) (blocks n)

def variant (i : ℕ) (b : Bool) : View ℕ :=
  let a := View.leaf (6*i+1)
  let j := View.leaf (6*i+2)
  let k := View.leaf (6*i+3)
  if b then .pair j (.pair k a) else .pair (.pair a j) k

def variations (on : ℕ → Bool) : ℕ → View ℕ
  | 0 => .leaf 0
  | n + 1 => .pair (variant n (on n)) (variations on n)

end SprtaAugmentation
