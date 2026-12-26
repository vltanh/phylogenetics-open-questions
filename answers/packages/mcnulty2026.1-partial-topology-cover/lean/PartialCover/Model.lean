module

public import Mathlib

public noncomputable section

namespace PartialCover

open Finset
open scoped BigOperators

noncomputable def mass {S : Type*} [Fintype S] (weight : S → ℝ) (event : S → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then weight x else 0

def locusProductWeight {Coordinate : Type*} [Fintype Coordinate]
    {Cell : Coordinate → Type*}
    (weight : (i : Coordinate) → Cell i → ℝ)
    (state : (i : Coordinate) → Cell i) : ℝ :=
  ∏ i, weight i (state i)

def covered {Split State : Type*}
    (observed : Split → State → Prop) (block : Finset Split) (state : State) : Prop :=
  ∀ s ∈ block, observed s state

def allMissed {Split State : Type*}
    (observed : Split → State → Prop) (miss : Finset Split) (state : State) : Prop :=
  ∀ s ∈ miss, ¬ observed s state

def greaterCount (left right : ℕ → ℝ) : Prop :=
  ∀ r, (∑ a ∈ range (r + 1), left a) ≤ ∑ a ∈ range (r + 1), right a

def normalizedMass (d : ℕ → ℝ) (size : ℕ) : Prop :=
  (∀ n, 0 ≤ d n) ∧ (∀ n, size < n → d n = 0) ∧
    (∑ n ∈ range (size + 1), d n) = 1

/-- The exit distribution after adding two independent counts and applying the branch kernel. -/
def mergeMass (left right : ℕ → ℝ) (kernel : ℕ → ℕ → ℝ) (n m state : ℕ) : ℝ :=
  ∑ a ∈ range (n + 1), ∑ b ∈ range (m + 1), left a * right b * kernel (a + b) state

def completionFactor (loci : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ loci

def rootFactor (loci : ℕ) (pLeft pRight : ℝ) : ℝ :=
  1 - ((1 - pLeft) * (1 - pRight)) ^ loci

structure Profile where
  count : ℕ → ℝ
  bound : ℝ

def Adverse (first second : Profile) : Prop :=
  greaterCount first.count second.count ∧ first.bound ≤ second.bound

end PartialCover
