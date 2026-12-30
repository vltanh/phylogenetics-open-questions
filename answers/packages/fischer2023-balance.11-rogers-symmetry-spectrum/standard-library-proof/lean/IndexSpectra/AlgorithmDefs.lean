module

public import IndexSpectra.Defs

@[expose] public section

namespace IndexSpectra

/-- Replace every leaf by a cherry. -/
def inflate : Tree → Tree
  | .leaf => .fork .leaf .leaf
  | .fork a b => .fork (inflate a) (inflate b)

def Fits (t : Tree) (n k : Nat) : Prop :=
  leaves t = n ∧ rogers t = k ∧ symmetry t = k

/-- The total recursion is used on admissible inputs by `witness`. -/
def build (n k : Nat) : Tree :=
  if n ≤ 1 then .leaf
  else if n = 2 then .fork .leaf .leaf
  else if n % 2 = 0 ∧ k + 2 ≤ n / 2 then
    inflate (build (n / 2) k)
  else if n % 2 ≠ 0 ∧ k = 2 ∧ weight (n - 1) = 1 then
    let t := build (n / 2) 0
    .fork t (.fork .leaf t)
  else .fork .leaf (build (n - 1) (k - 1))
termination_by n
decreasing_by all_goals omega

instance (n k : Nat) : Decidable (Admissible n k) := by
  unfold Admissible
  infer_instance

def witness (n k : Nat) : Option Tree :=
  if Admissible n k then some (build n k) else none

def valueCount (n : Nat) : Nat :=
  if n = 1 then 1 else n - weight n - if 4 ≤ n ∧ weight n = 1 then 1 else 0

end IndexSpectra
