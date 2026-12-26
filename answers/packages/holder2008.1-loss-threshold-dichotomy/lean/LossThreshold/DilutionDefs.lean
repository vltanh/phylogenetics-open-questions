import Mathlib

/-! Theorem-free definitions for the explicit cyclic-refinement design. -/
namespace LossThreshold.Dilution

open scoped BigOperators

/-- Forward cyclic distance from `start` to `x`, on indices below `k`. -/
def cyclicOffset (k start x : ℕ) : ℕ :=
  if start ≤ x then x - start else x + k - start

def cyclicPredecessor (k x : ℕ) : ℕ :=
  if x = 0 then k - 1 else x - 1

/-- A consecutive block of child indices in one rotated caterpillar order. -/
def cyclicArc (k start len : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun x => cyclicOffset k start x < len

def residueHits (k M r : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j => j % k = r

/-- Sample indices whose rotation produces the specified proper child block. -/
def arcHits (k len M : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j => cyclicArc k (j % k) len = A

end LossThreshold.Dilution
