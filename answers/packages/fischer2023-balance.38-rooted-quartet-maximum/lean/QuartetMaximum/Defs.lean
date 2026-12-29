module
public import Mathlib

@[expose] public section
namespace QuartetMaximum

/-- Child order is retained as a representation. Quartet counts ignore it. -/
inductive Tree where
  | leaf
  | fork (left right : Tree)
deriving DecidableEq, Repr

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork left right => leaves left + leaves right

/-- The index with unit weight on the balanced quartet. -/
def quartets : Tree → ℕ
  | .leaf => 0
  | .fork left right => quartets left + quartets right +
      (leaves left).choose 2 * (leaves right).choose 2

def evenlySplit : Tree → Prop
  | .leaf => True
  | .fork left right => evenlySplit left ∧ evenlySplit right ∧
      leaves left ≤ leaves right + 1 ∧ leaves right ≤ leaves left + 1

/-- Four times the cross-quartet count at a node, as a polynomial in the orders. -/
def toll (a b : ℤ) : ℤ := a*(a-1)*b*(b-1)

/-- The analytic polynomial is normalized to vanish at order one.
Its coefficients are scaled by 168 to be integral. -/
def polynomial (n : ℤ) : ℤ := 3*n^4-14*n^3+21*n^2-10*n

/-- Sum of m²−1 over the odd-sized nodes at the indicated level.
Among the 2^d potential nodes, r have order q+1 and the others have order q. -/
def level (n d : ℕ) : ℤ :=
  let width := 2^d
  let q := n / width
  let r := n % width
  let odd := fun m : ℕ => if m % 2 = 1 then (m : ℤ)^2-1 else 0
  ((width : ℤ)-r)*odd q + (r : ℤ)*odd (q+1)

/-- Nonrecursive maximum expression in terms of dyadic digits of the order.
The numerator is divisible by 168 for every positive order. -/
def numerator (n : ℕ) : ℤ :=
  polynomial n - 3 * ∑ d ∈ Finset.range n.log2, level n d

/-- The scaled loss from the polynomial envelope at order n. -/
def correction (n : ℕ) : ℤ := 3 * ∑ d ∈ Finset.range n.log2, level n d

/-- The all-one-in-alternating-places binary orders, 1, 101, 10101, ... -/
def alternating : ℕ → ℕ
  | 0 => 1
  | k+1 => 4*alternating k+1

noncomputable def relativeCorrection (n : ℕ) : ℝ := (correction n : ℝ)/(n:ℝ)^2

end QuartetMaximum
