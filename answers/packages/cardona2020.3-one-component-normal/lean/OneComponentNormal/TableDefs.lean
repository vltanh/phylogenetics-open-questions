module

public import OneComponentNormal.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace OneComponentNormal.Core

open Finset

/-- The split sum with coefficients for choosing a subset and inserting new marks. -/
def splitStep (C R B : ℕ → ℕ → ℕ) (o d : ℕ) : ℕ :=
  (if o = 1 ∧ d = 0 then 1 else 0) +
  ∑ a ∈ Ico 1 o, C (o - 1) (a - 1) *
    ∑ l ∈ range (d + 1), C d l *
      ∑ r ∈ range (d - l + 1), C (d - l) r *
        ((R (2 * a + 2 * l - 1) (d - l - r) * B a l) *
         (R (2 * (o - a) + 2 * r - 1) (d - l - r) * B (o - a) r))

/-- The ordinary leaf count and the number of paired marks suffice. -/
def pairedStep := splitStep Nat.choose Nat.ascFactorial

/-- The table uses a factorial array for constant-size coefficient expressions. -/
def facts (n : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin (2 * n + 1) => i.val.factorial

def binom (A : Array ℕ) (n j : ℕ) : ℕ :=
  A[n]?.getD 0 / (A[j]?.getD 0 * A[n-j]?.getD 0)

def rising (A : Array ℕ) (n j : ℕ) : ℕ :=
  A[n+j-1]?.getD 0 / A[n-1]?.getD 0

def lookup (T : Array (Array ℕ)) (o d : ℕ) : ℕ :=
  (T[o]?.getD #[])[d]?.getD 0

/-- `table A k m` contains the rows with ordinary count below `m` for all `d ≤ k`. -/
def table (A : Array ℕ) (k : ℕ) : ℕ → Array (Array ℕ)
  | 0 => #[]
  | m + 1 =>
    let T := table A k m
    T.push (Array.ofFn fun d : Fin (k+1) =>
      splitStep (binom A) (rising A) (lookup T) m d.val)

/-- Exact network count by bottom-up evaluation, with zero outside the taxon range. -/
def tabulated (n k : ℕ) : ℕ :=
  if k ≤ n then
    let A := facts n
    binom A n k * lookup (table A k (n - k + 1)) (n - k) k
  else 0

end OneComponentNormal.Core
