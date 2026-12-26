module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace NJAverages

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbor joining evaluates the score only on distinct leaves. -/
def qScore (d : V → V → ℝ) (i j : V) : ℝ :=
  ((Fintype.card V : ℝ) - 2) * d i j -
    (∑ x : V, d i x) - (∑ x : V, d j x)

/-- Apply the pendant shifts and keep the diagonal unchanged. -/
def shift (d : V → V → ℝ) (s : V → ℝ) (i j : V) : ℝ :=
  if i = j then d i j else d i j + s i + s j

def sharedMargin (d : V → V → ℝ) (a b c : V) : ℝ :=
  ∑ x ∈ Finset.univ \ ({a, b, c} : Finset V), (d a c + d b x - d a b - d c x)

def disjointMargin (d : V → V → ℝ) (a b i j : V) : ℝ :=
  ((Fintype.card V : ℝ) - 4) * (d i j - d a b) +
    ∑ x ∈ Finset.univ \ ({a, b, i, j} : Finset V), (d a x + d b x - d i x - d j x)

def rowBudget (e : V → V → ℝ) (B : ℝ) : Prop :=
  ∀ i, ∑ j : V, |e i j| ≤ B

def isDissimilarity (d : V → V → ℝ) : Prop :=
  (∀ i j, d i j = d j i) ∧ (∀ i, d i i = 0)

def supportAt (e : V → V → ℝ) (u v : V) (H : ℝ) : Prop :=
  ∀ (i j : V), e i j = if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then H else 0

variable {L : Type*} [Fintype L]

/-- Off-diagonal group errors average the two original leaf weights. -/
def averaged (e : L → L → ℝ) (w : V → L → ℝ) (A B : V) : ℝ :=
  if A = B then 0 else ∑ a : L, ∑ b : L, w A a * w B b * e a b

end NJAverages
