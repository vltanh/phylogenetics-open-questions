import Mathlib

noncomputable section

open scoped BigOperators

namespace MinimaxSplits

def pathWeight (n a : ℕ) : ℚ :=
  if 2 ≤ a ∧ a ≤ n - 2 then 2 / (n.choose a : ℚ) else 0

def dpStep (n s : ℕ) (row : List ℚ) : List ℚ :=
  let options := (List.range (s - 1)).map fun i => row[i + 1]! + row[s - 1 - i]!
  row ++ [pathWeight n s + options.foldl max 0]

def splitDP (n : ℕ) : ℚ :=
  let row := (List.range (n - 2)).foldl (fun acc i => dpStep n (i + 2) acc) [0, 0]
  row[n - 1]!

inductive Shape where
  | leaf
  | fork : Shape → Shape → Shape

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

/-- The root's weight is zero at n - 1 for the chosen outgroup. -/
def Shape.pathValue (n : ℕ) : Shape → ℚ
  | .leaf => 0
  | .fork a b => pathWeight n (a.leaves + b.leaves) + a.pathValue n + b.pathValue n

def transition {q : ℕ} (strength : ℝ) (z x : Fin q) : ℝ :=
  (1 - strength) / (q : ℝ) + if x = z then strength else 0

def cherryLaw {q : ℕ} (theta phi : ℝ) (root x y v : Fin q) : ℝ :=
  transition (theta * phi) root v *
    ∑ u : Fin q, transition phi root u * transition theta u x * transition theta u y

def productLaw {q : ℕ} (theta phi : ℝ) (root x y v : Fin q) : ℝ :=
  transition (theta * phi) root x *
    transition (theta * phi) root y * transition (theta * phi) root v

def signal (theta phi : ℝ) : ℝ := theta ^ 2 * (1 - phi ^ 2)

def a (q : ℕ) : ℝ := 1 - (1 / (q : ℝ))

def coinTail (g k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k g, (g.choose j : ℝ) * p ^ j * (1 - p) ^ (g - j)

def accumulate {X : Type*} (xs : Finset X) (law stat : X → ℝ) : ℝ :=
  ∑ x ∈ xs, law x * stat x

end MinimaxSplits
