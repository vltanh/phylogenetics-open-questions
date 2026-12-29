module

public import MigrationCounts.Defs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

def ratio (q : ℝ) (K : ℕ) := q / ((K:ℝ) + 2)

def tailCap (q : ℝ) (K : ℕ) := wt q (K+1) / (1 - ratio q K)

def prefixSum (q : ℝ) (K : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ range (K+1), wt q k * a k

def prefixMass (q : ℝ) (K : ℕ) := ∑ k ∈ range (K+1), wt q k

def normalizer (q : ℝ) (K : ℕ) := prefixMass q K + tailCap q K

def allowance (q : ℝ) (K : ℕ) := tailCap q K / normalizer q K

def lower (q : ℝ) (K : ℕ) (a : ℕ → ℝ) := prefixSum q K a / normalizer q K

def upper (q : ℝ) (K : ℕ) (a : ℕ → ℝ) :=
  (prefixSum q K a + tailCap q K) / normalizer q K

def Encloses (l a u : ℝ) := 0 ≤ l ∧ l ≤ a ∧ a ≤ u ∧ u ≤ 1

def Width (l u ε : ℝ) := u - l ≤ ε

end MigrationCounts
