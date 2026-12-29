import Mathlib

namespace SackinEndpoint

inductive OccupiedTree where
  | vacant
  | occupied (minor major : OccupiedTree)

open OccupiedTree

def size : OccupiedTree → ℕ
  | .vacant => 0
  | .occupied small large => 1 + size small + size large

def internalLength : OccupiedTree → ℕ
  | .vacant => 0
  | .occupied small large =>
      internalLength small + size small + internalLength large + size large

def sackin : OccupiedTree → ℕ
  | .vacant => 0
  | .occupied small large =>
      sackin small + (size small + 1) + sackin large + (size large + 1)

def majorChild : OccupiedTree → OccupiedTree
  | .vacant => .vacant
  | .occupied _ large => large

def minorChild : OccupiedTree → OccupiedTree
  | .vacant => .vacant
  | .occupied small _ => small

def majorAt (t : OccupiedTree) : ℕ → OccupiedTree
  | 0 => t
  | j + 1 => majorChild (majorAt t j)

def drift (m : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => m
  | j + 1 => q * (drift m q j - 1)

end SackinEndpoint
