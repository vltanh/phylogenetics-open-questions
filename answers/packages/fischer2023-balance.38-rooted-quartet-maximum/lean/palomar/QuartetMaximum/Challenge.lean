module
public import Mathlib

/-! # The quadratic fluctuation of the maximum rooted quartet index

The input is a rooted full binary tree. Child order is a representation convention.
The index counts four-element leaf subsets whose induced restriction is the balanced
quartet. Its recurrence separates subsets entirely in a daughter from those with
two leaves in each. Recursively balanced trees have daughter sizes differing by
at most one at each vertex. At dyadic level d of an order n the widths are powers
of two and the sizes are determined by the quotient and remainder. The correction
is the contribution of odd-sized subtrees, scaled by three. The main maximum
has been multiplied by 168 so that all coefficients are integral. The alternating
sequence starts at one and adds the binary suffix 01 at each step.
-/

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

namespace QuartetMaximumChallenge
open QuartetMaximum Filter Topology

/-- The scaled maximum bounds every tree and gives equality exactly at recursively balanced trees. -/
theorem maximum (t : Tree) :
    168*(quartets t : ℤ)≤numerator (leaves t) ∧
    (168*(quartets t : ℤ)=numerator (leaves t) ↔ evenlySplit t) := by
  sorry

/-- An optimizing tree exists at each positive order. -/
theorem attained (n : ℕ) (pos : 0<n) :
    ∃ t, leaves t=n ∧ 168*(quartets t : ℤ)=numerator n := by
  sorry

/-- The quadratic correction has the signed bounds in the paper, including the explicit remainder. -/
theorem correction_upper (n : ℕ) :
    0≤correction n ∧ 5*correction n ≤ 24*(n:ℤ)^2+12*n*(n.log2+1 : ℕ) := by
  sorry

/-- Powers of two and alternating binary orders give exact examples at both ends of the quadratic scale. -/
theorem subsequences (k : ℕ) : correction (2^k)=0 ∧
    5*correction (alternating k)=24*(alternating k:ℤ)*((alternating k:ℤ)-1) ∧
    5*correction (alternating k+1)=12*(alternating k:ℤ)*((alternating k:ℤ)-1) := by
  sorry

/-- The normalized correction has lower limit zero and upper limit twenty-four fifths. -/
theorem fluctuation_limits :
    liminf relativeCorrection atTop=0 ∧ limsup relativeCorrection atTop=(24:ℝ)/5 := by
  sorry

end QuartetMaximumChallenge
