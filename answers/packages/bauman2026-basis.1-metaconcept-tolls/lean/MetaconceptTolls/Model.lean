import Mathlib

open scoped BigOperators

namespace MetaconceptTollsDraft

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def size : Tree → ℕ
  | .leaf => 1
  | .node l r => size l + size r

def comb : ℕ → Tree
  | 0 => .leaf
  | m + 1 => if m = 0 then .leaf else .node .leaf (comb m)

def pad (tree : Tree) : ℕ → Tree
  | 0 => tree
  | m + 1 => .node .leaf (pad tree m)

def daughterCounts (pair : ℕ × ℕ) : Tree → ℕ
  | .leaf => 0
  | .node l r =>
    (if (min (size l) (size r), max (size l) (size r)) = pair then 1 else 0) +
      daughterCounts pair l + daughterCounts pair r

noncomputable def daughterScore (cost : ℕ → ℕ → ℝ) : Tree → ℝ
  | .leaf => 0
  | .node l r =>
    cost (min (size l) (size r)) (max (size l) (size r)) +
      daughterScore cost l + daughterScore cost r

noncomputable def cladeScore (g : ℕ → ℝ) : Tree → ℝ :=
  daughterScore (fun a b => g (a+b))

noncomputable def balanceScore (g : ℕ → ℝ) : Tree → ℝ :=
  daughterScore (fun a b => g (b-a))

noncomputable def sizePotential (h : ℕ → ℝ) (a b : ℕ) : ℝ :=
  h (a+b) - h a - h b

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)).product (Finset.range (n+1))).filter
    (fun ab => 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.1 + ab.2 ≤ n)

noncomputable def outflow (n : ℕ) (count : ℕ × ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ ab ∈ pairs n, if ab.1 + ab.2 = s then count ab else 0

noncomputable def inflow (n : ℕ) (count : ℕ × ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ ab ∈ pairs n, (if ab.1 = s then count ab else 0) + (if ab.2 = s then count ab else 0)

def flowEquations (n : ℕ) (count : ℕ × ℕ → ℝ) : Prop :=
  ∀ s, 2 ≤ s → s ≤ n → outflow n count s - inflow n count s = if s = n then 1 else 0

noncomputable def paritySign (n : ℕ) : ℝ := (-1 : ℝ)^n

noncomputable def polynomial (A B C : ℝ) (d : ℕ) : ℝ :=
  A * (d : ℝ)^2 + B * paritySign d + C

def cladeRepresentable (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ k, ∀ T, size T = n → balanceScore g T = cladeScore k T

end MetaconceptTollsDraft
