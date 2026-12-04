import Mathlib

open scoped BigOperators

namespace BmeSdpGap

def dyadic (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

def beta (rooted : Bool) : ℕ → ℝ
  | 0 => if rooted then 1 else 2
  | 1 => if rooted then 3 else 2
  | k + 2 => 3 * 4 ^ (k + 1)

def total [Fintype V] (D : V → V → ℝ) : ℝ := ∑ i, ∑ j, D i j

def score [Fintype V] (D W : V → V → ℝ) : ℝ := ∑ i, ∑ j, D i j * W i j

def cutMass [Fintype V] [DecidableEq V] (W : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j

def PosSemidefinite [Fintype V] (M : V → V → ℝ) : Prop :=
  ∀ x : V → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j

end BmeSdpGap
