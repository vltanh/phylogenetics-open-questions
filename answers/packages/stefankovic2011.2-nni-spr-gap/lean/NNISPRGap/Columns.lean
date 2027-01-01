module

public import NNISPRGap.Table
public import NNISPRGap.Observations

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

def twig (i : Leaf) : Column := fun j => decide (i = 0 ∨ i.val = j.val + 1)

def unionPair (p : Leaf × Leaf) : Column := fun j => xor (twig p.1 j) (twig p.2 j)

def columns (x : Row) : Branch → Column :=
  ![twig 0, twig 1, twig 2, twig 3, twig 4, unionPair (leftPair x), unionPair (rightPair x)]

def signal : Split → Column :=
  ![twig 0, twig 1, twig 2, twig 3, twig 4, unionPair (1,2), unionPair (0,4),
    unionPair (1,4), unionPair (0,3)]

def halfUnits : Split → ℕ := ![2, 2, 2, 2, 2, 1, 2, 3, 1]

def pattern (v : Column) (t : Letter) : Observed := fun i => if v i then t else 0

def group5 (i : Split) (x : Observed) : Prop := ∃ t, t ≠ 0 ∧ x = pattern (signal i) t

def pulse (e : Branch) (t : Letter) : Branch → Letter :=
  fun i => if i = e then t else 0

def report5 (x : Row) : Report Branch Observed := word (columns x)


end NNISPRGap
