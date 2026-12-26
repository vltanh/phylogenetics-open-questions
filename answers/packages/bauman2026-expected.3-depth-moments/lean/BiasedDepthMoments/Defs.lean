module

public import Mathlib

open scoped BigOperators
@[expose] public section

namespace BiasedDepthMoments

structure WeightedLeaf where
  mass : ℝ
  depth : ℕ

def leafTerm (q : ℕ) (z : ℝ) (v : WeightedLeaf) : ℝ :=
  v.mass ^ q * z ^ v.depth

def listProfile (q : ℕ) (z : ℝ) (leaves : List WeightedLeaf) : ℝ :=
  (leaves.map (leafTerm q z)).sum

def daughters (v : WeightedLeaf) (x : ℝ) : List WeightedLeaf :=
  [⟨v.mass * x, v.depth + 1⟩, ⟨v.mass * (1 - x), v.depth + 1⟩]

def daughterPowers (q : ℕ) (x : ℝ) : ℝ := x ^ q + (1 - x) ^ q

def delta (q : ℕ) (z : ℝ) (v : WeightedLeaf) (x : ℝ) : ℝ :=
  leafTerm q z v * (z * daughterPowers q x - 1)

def profile {J : Type*} [Fintype J] (leaf : J → WeightedLeaf) (q : ℕ) (z : ℝ) : ℝ :=
  ∑ j, leafTerm q z (leaf j)

def symmetricPower (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => 1
  | k + 2 => symmetricPower y (k + 1) - y * symmetricPower y k

end BiasedDepthMoments
