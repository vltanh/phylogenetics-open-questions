module

public import AggregateSplits.Core

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

def internal (n : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1+1 < e.2 ∧ e.2 < n ∧ e ≠ (0,n-1)

def labels (n : ℕ) (D : E ↪ ℕ × ℕ) : Prop :=
  ∀ a, (∃ i, D i = a) ↔ internal n a

def triangular (n : ℕ) (D : E ↪ ℕ × ℕ) (F : CompletionFamily E) : Prop :=
  ∀ S, S ∈ F ↔ IntervalTriangulation 0 (n-1) (insert (0,n-1) (S.map D))

def interlaces (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2

def crosses (D : E ↪ ℕ × ℕ) (i j : E) : Prop :=
  interlaces (D i) (D j) ∨ interlaces (D j) (D i)

def independent (D : E ↪ ℕ × ℕ) (S : Finset E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬crosses D i j

def separates (a : ℕ × ℕ) (x : ℕ) : Prop := a.1 ≤ x ∧ x < a.2

def incompatible (n : ℕ) (a b : ℕ × ℕ) : Prop :=
  (∃ x < n, separates a x ∧ separates b x) ∧
  (∃ x < n, separates a x ∧ ¬separates b x) ∧
  (∃ x < n, ¬separates a x ∧ separates b x) ∧
  (∃ x < n, ¬separates a x ∧ ¬separates b x)

def crossings (D : E ↪ ℕ × ℕ) :=
  univ.filter fun a : E × E => interlaces (D a.1) (D a.2)

def inflation (n : ℕ) (τ l : ℝ) :=
  (1 + 4 / (n:ℝ)) * Real.exp (Real.sqrt 6 * (τ * Real.sqrt (Real.log n))) * (l+1/n)

end AggregateSplits
