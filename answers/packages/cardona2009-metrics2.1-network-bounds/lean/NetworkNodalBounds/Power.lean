module

public import NetworkNodalBounds.Timetable

public import Mathlib.Data.Nat.Log

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

def arrayCount (n : ℕ) := n * (n^n * 2^(n*n))
def radix (n : ℕ) := 2^(n*n) * (arrayCount n)^2 + 2

def partition {n : ℕ} (s : Finset (Pairs n)) :=
  ∑ p : Plan n, radix n ^ p.side s

def moment (n : ℕ) :=
  ∑ s : Finset (Pairs n), partition s * partition (univ \ s)

def arithmeticDiameter (n : ℕ) := Nat.log (radix n) (moment n) - n * (n-1) * (2*n)

end NetworkNodalBoundsChallenge
