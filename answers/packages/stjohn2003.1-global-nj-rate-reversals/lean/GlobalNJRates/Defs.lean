import Mathlib

noncomputable section

open scoped BigOperators

namespace GlobalNJRates

abbrev Dist (n : ℕ) := Fin n → Fin n → ℝ

def jcCorrelation (r d : ℝ) : ℝ := Real.exp (-(4/3) * r * d)

def jcCorrection (observed floor : ℝ) : ℝ :=
  -(3/4) * Real.log (max observed floor)

def qCriterion {n : ℕ} (d : Dist n) (i j : Fin n) : ℝ :=
  ((n : ℝ) - 2) * d i j - (∑ a : Fin n, d i a) - (∑ a : Fin n, d j a)

def joinScore {n : ℕ} (d : Dist n) (a b x y z : Fin n) : ℝ :=
  (d a x + d b x) / 2 + d y z

/-- Build a symmetric five-leaf dissimilarity from its strict upper triangle. -/
def matrix5 (entries : ℕ → ℕ → ℝ) : Dist 5 :=
  fun i j => if i = j then 0 else entries (min i.val j.val) (max i.val j.val)

def negative : Dist 5 := matrix5 fun i j =>
  match i, j with
  | 0, 1 => 22
  | 0, 2 => 20
  | 0, 3 => 23
  | 1, 2 => 38
  | 1, 3 => 41
  | 2, 3 => 35
  | _, _ => 50

/-- The flag is true if the cherry attaches to the A arm and false for the C arm. -/
def witness (onA : Bool) : Dist 5 := matrix5 fun i j =>
  match i, j with
  | 0, 1 => 10
  | 0, 2 => 9
  | 1, 2 => 11
  | 0, 4 => if onA then 9 else 13
  | 1, 4 => 15
  | 2, 4 => if onA then 14 else 10
  | 3, 4 => 37
  | _, _ => 40

end GlobalNJRates

end
