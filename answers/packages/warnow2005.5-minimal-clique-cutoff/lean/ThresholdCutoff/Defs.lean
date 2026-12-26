module

public import Mathlib

@[expose] public section

/-! Cutoff, closure, and positive-tree completion definitions for warnow2005.5. -/

open scoped BigOperators

namespace ThresholdCutoff

abbrev Distance (X : Type) := X → X → ℚ

structure Quartet (X : Type) where
  a : X
  b : X
  c : X
  e : X

def quartetWidth {X : Type} (d : Distance X) (s : Quartet X) : ℚ :=
  max (max (d s.a s.b) (d s.a s.c))
    (max (d s.a s.e) (max (d s.b s.c) (max (d s.b s.e) (d s.c s.e))))

def goodShort {X : Type} (d D : Distance X) (r δ : ℚ) : Prop :=
  ∀ x y, x ≠ y → min (d x y) (D x y) ≤ r → |d x y - D x y| ≤ δ

def thresholdEdge {X : Type} (d : Distance X) (r : ℚ) (x y : X) : Prop :=
  x ≠ y ∧ d x y ≤ r

def fourPoint {X : Type} (d : Distance X) (s : Quartet X) : Prop :=
  d s.a s.b + d s.c s.e ≤ d s.a s.c + d s.b s.e ∧
  d s.a s.b + d s.c s.e ≤ d s.a s.e + d s.b s.c

def admitted {X : Type} (d : Distance X) (q : ℚ) (s : Quartet X) : Prop :=
  quartetWidth d s ≤ q ∧ fourPoint d s

def firstAt {X : Type} [Fintype X] (d : Distance X) (test : ℚ → Prop) (q : ℚ) : Prop :=
  (∃ x y, x ≠ y ∧ q = d x y) ∧
    test q ∧ ∀ x y, x ≠ y → test (d x y) → q ≤ d x y

def pathDistance {X E : Type} (path : X → X → Finset E) (u : E → ℚ) : Distance X :=
  fun x y => ∑ e ∈ path x y, u e

def feasibleCompletion {X E : Type} (d : Distance X)
    (path : X → X → Finset E) (q t r : ℚ) (u : E → ℚ) : Prop :=
  (∀ e, 1 ≤ u e) ∧
  (∀ x y, thresholdEdge d q x y → pathDistance path u x y ≤ r) ∧
  (∀ x y, x ≠ y → t < d x y → r + 1 ≤ pathDistance path u x y)

end ThresholdCutoff
