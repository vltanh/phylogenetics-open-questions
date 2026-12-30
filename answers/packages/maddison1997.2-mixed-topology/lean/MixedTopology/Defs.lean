module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace MixedTopology
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def Law (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def pass (p : I → ℝ) (K : I → J → ℝ) (j : J) :=
  ∑ i, p i * K i j

def mix (h : ℝ) (p q : I → ℝ) (i : I) :=
  (1-h)*p i + h*q i

def push [DecidableEq J] (p : I → ℝ) (f : I → J) (j : J) :=
  ∑ i, if f i = j then p i else 0

/-- Probability of stopping before the next pair merger. -/
def stop (q : ℝ) (pairs : ℕ) := q / (q + (pairs:ℝ)*(1-q))

def perPair (q : ℝ) (pairs : ℕ) := (1-q) / (q + (pairs:ℝ)*(1-q))

def concord (q : ℝ) (m : ℕ) (good : Bool) :=
  (if good then 1-q^m else 0) + q^m/3

def amplitude (d q : ℝ) (m : ℕ) := (1-3*d/4)*(1-q^m)

def signal (d q : ℝ) (m : ℕ) (good : Bool) :=
  amplitude d q m * (if good then 2/3 else -(1/3))

/-- Off-diagonal mass for replacing one taxon of a rooted triple from outside. -/
def outside (n : ℕ) := 3*((n:ℝ)-3) / (n*(n-1:ℝ))

def stay (n : ℕ) (h : ℝ) := 1-3*h/n

def Rows (n : ℕ) (M : I → I → ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = outside n

def pulse (n : ℕ) (M : I → I → ℝ) (h : ℝ) (x : I → ℝ) (i : I) :=
  stay n h * x i + h * ∑ j, M i j * x j

def panel (n : ℕ) (M : I → I → ℝ) (h : ℝ) (x : I → ℝ) : ℕ → I → ℝ
  | 0 => x
  | t+1 => pulse n M h (panel n M h x t)

def profile (d q : ℝ) (T : I → Bool) (m : I → ℕ) (i : I) :=
  signal d q (m i) (T i)

end MixedTopology
