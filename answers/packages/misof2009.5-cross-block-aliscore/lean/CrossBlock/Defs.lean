import Mathlib

/-!
Definitions for the literature-resolution audit of misof2009.5.
All score aggregation is deterministic. No stochastic or biological interpretation is built in.
-/

namespace CrossBlock
open scoped BigOperators

/-- Each cross-block comparison is included once, oriented from A to B. -/
def crossPairs {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (α × α) :=
  A.product B

def crossMean {α : Type*} [DecidableEq α] (A B : Finset α) (s : α → α → ℚ) : ℚ :=
  (∑ p ∈ crossPairs A B, s p.1 p.2) / ((A.card : ℚ) * (B.card : ℚ))

/-- The sorted sign list has `negative` entries -1 followed by positive entries +1. -/
def binaryEntry (negative index : ℕ) : ℚ := if index < negative then -1 else 1

/-- Standard median: average the two middle entries, also when they coincide.
Only nonempty sign lists are used in the theorems. -/
def binaryMedian (positive negative : ℕ) : ℚ :=
  (binaryEntry negative ((positive + negative - 1) / 2) +
    binaryEntry negative ((positive + negative) / 2)) / 2

def withinCount (a b : ℕ) : ℕ := a.choose 2 + b.choose 2

def crossCount (a b : ℕ) : ℕ := a * b

/-- All within-block scores are +1 and all cross-block scores are -1. -/
def globalBinaryMean (a b : ℕ) : ℚ :=
  ((withinCount a b : ℚ) - (crossCount a b : ℚ)) /
    ((withinCount a b : ℚ) + (crossCount a b : ℚ))

abbrev Matrix (a b : ℕ) := Fin a → Fin b → ℚ

def matrixSum {a b : ℕ} (s : Matrix a b) : ℚ := ∑ i, ∑ j, s i j

def rowSum {a b : ℕ} (s : Matrix a b) (i : Fin a) : ℚ := ∑ j, s i j

def colSum {a b : ℕ} (s : Matrix a b) (j : Fin b) : ℚ := ∑ i, s i j

def classMean {a b : ℕ} (s : Matrix a b) : ℚ := matrixSum s / ((a : ℚ) * (b : ℚ))

/-- The mean after adding one extra copy of class i. -/
def rowDuplicateMean {a b : ℕ} (s : Matrix a b) (i : Fin a) : ℚ :=
  (matrixSum s + rowSum s i) / (((a : ℚ) + 1) * (b : ℚ))

/-- The mean after adding one extra copy of class j. -/
def colDuplicateMean {a b : ℕ} (s : Matrix a b) (j : Fin b) : ℚ :=
  (matrixSum s + colSum s j) / ((a : ℚ) * ((b : ℚ) + 1))

/-- Duplicating both classes adds their intersection one additional time. -/
def bothDuplicateMean {a b : ℕ} (s : Matrix a b) (i : Fin a) (j : Fin b) : ℚ :=
  (matrixSum s + rowSum s i + colSum s j + s i j) /
    (((a : ℚ) + 1) * ((b : ℚ) + 1))

def DuplicationStable {a b : ℕ} (s : Matrix a b) : Prop :=
  (∀ i, rowDuplicateMean s i = classMean s) ∧
  (∀ j, colDuplicateMean s j = classMean s) ∧
  (∀ i j, bothDuplicateMean s i j = classMean s)

def rawCloneMean {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  (∑ i, ∑ j, (m i : ℚ) * (n j : ℚ) * s i j) /
    ((∑ i, (m i : ℚ)) * (∑ j, (n j : ℚ)))

def AllCloneInvariant {a b : ℕ} (s : Matrix a b) : Prop :=
  ∀ (m : Fin a → ℕ) (n : Fin b → ℕ),
    (∀ i, 0 < m i) → (∀ j, 0 < n j) → rawCloneMean s m n = classMean s

def doubleCount {a : ℕ} (i k : Fin a) : ℕ := if k = i then 2 else 1

def doubleWeight {a : ℕ} (i k : Fin a) : ℚ := 1 + if k = i then 1 else 0

/-- Sum over literal copies, each pair given inverse multiplicity weight. -/
def inverseCloneSum {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  ∑ i, ∑ j, ∑ _u : Fin (m i), ∑ _v : Fin (n j), s i j / ((m i : ℚ) * (n j : ℚ))

def inverseCloneMean {a b : ℕ} (s : Matrix a b) (m : Fin a → ℕ) (n : Fin b → ℕ) : ℚ :=
  inverseCloneSum s m n / ((a : ℚ) * (b : ℚ))

end CrossBlock
