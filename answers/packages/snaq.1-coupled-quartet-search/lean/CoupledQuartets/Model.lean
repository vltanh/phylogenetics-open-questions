module

public import CoupledQuartets.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

noncomputable section

namespace CoupledQuartets


/-- A branching vertex uses just one parent with positive probability. -/
def separated {v : ℕ} (N : Network v) : Prop :=
  ∀ x, 1 < (possibleChildren N x).card →
    ∀ j k, 0 < N.inheritance x j → 0 < N.inheritance x k → j = k

/-- A common metric for all sample tuples on the same ordered DAG. -/
def realize {v : ℕ} (shape : Network v) (x : Parameter v → ℝ) : Network v where
  parent := shape.parent
  parent_lt := shape.parent_lt
  survival u j := x (.inl (u,j))
  inheritance u j := x (.inr (u,j))

def coupled {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (x : Parameter v → ℝ) : CFTable q :=
  fun r => cf (realize shape x) common (rows r)

def affinity {q : ℕ} (p b : CFTable q) : ℝ :=
  ∑ k, ∑ i, Real.sqrt (p k i) * Real.sqrt (b k i)

def rowTotal {q : ℕ} (c : Counts q) (n : ℕ) : Prop :=
  ∀ k, ∑ i, c k i = n

def capacity {q : ℕ} (p : CFTable q) (c : Counts q) (a : ℝ) : Prop :=
  ∀ k i, (c k i : ℝ) ≤ a * p k i

def dominates {q : ℕ} (I J : Set (CFTable q)) : Prop :=
  ∀ c, equalTotal c → profile I c ≤ profile J c

end CoupledQuartets
