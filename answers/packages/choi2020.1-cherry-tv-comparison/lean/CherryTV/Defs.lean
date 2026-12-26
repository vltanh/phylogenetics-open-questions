import Mathlib

noncomputable section

/-! The index `k` denotes `k + 1` cherries. `rootY t` and `rootP t` have
`t + 2` leaves; `unrootY t` and `unrootP t` have `t + 4` leaves.
The four recurrences are the published cherry-count growth laws. -/
namespace CherryTV

open scoped BigOperators

abbrev Mass := ℕ → ℝ

def point (j : ℕ) : Mass := fun k => if k = j then 1 else 0

def shift (p : Mass) : Mass
  | 0 => 0
  | k + 1 => p k

def birth (n d : ℝ) (p : Mass) : Mass :=
  fun k => (n - 2 * ((k : ℝ) + 1)) / d * p k

def stay (n d : ℝ) (p : Mass) : Mass :=
  fun k => (1 - (n - 2 * ((k : ℝ) + 1)) / d) * p k

def advance (n d : ℝ) (p : Mass) : Mass :=
  fun k => stay n d p k + shift (birth n d p) k

def mass (N : ℕ) (p : Mass) : ℝ := ∑ k ∈ Finset.range (N + 1), p k

def mean (N : ℕ) (p : Mass) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * p k

def tv (N : ℕ) (p q : Mass) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), |p k - q k|) / 2

def Supported (n : ℕ) (p : Mass) : Prop :=
  ∀ k, n < 2 * (k + 1) → p k = 0

def IsLaw (n : ℕ) (p : Mass) : Prop :=
  (∀ k, 0 ≤ p k) ∧ Supported n p ∧ mass n p = 1

def rootY : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (t + 2) (rootY t)

def unrootY : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (t + 4) (unrootY t)

def rootP : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (2 * (t + 2) - 1) (rootP t)

def unrootP : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (2 * (t + 4) - 3) (unrootP t)

def yBound (t : ℕ) : ℝ := 4 / (((t : ℝ) + 3) * (t + 2))

def pBound (t : ℕ) : ℝ :=
  2 * ((t : ℝ) + 4) * (t + 3) /
    ((2 * t + 3) * (2 * t + 5) * (t + 2))

def yDistance (t : ℕ) : ℝ := tv (t + 4) (rootY (t + 2)) (unrootY t)

def pDistance (t : ℕ) : ℝ := tv (t + 4) (rootP (t + 2)) (unrootP t)

end CherryTV
