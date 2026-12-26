module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

variable {V A I P B : Type}

structure Network (V A : Type) where
  tail : A → V
  head : A → V
  cap : A → ℝ
  nn : ∀ a, 0 ≤ cap a

structure UnitFlow [Fintype A] (G : Network V A) (x y : V) (f : A → ℝ) : Prop where
  valid : ∀ a, 0 ≤ f a ∧ f a ≤ G.cap a
  balance : ∀ p : V → ℝ, (∑ a, f a * (p (G.tail a) - p (G.head a))) = p x - p y

def boundary [Fintype A] (G : Network V A) (flag : V → Bool) :=
  ∑ a, if flag (G.tail a) = true ∧ flag (G.head a) = false then G.cap a else 0

def leaks [Fintype A] [DecidableEq I] (G : Network V A) (owner : V → I)
    (i : I) (f : A → ℝ) :=
  ∑ a, if owner (G.tail a) = i ∧ owner (G.head a) ≠ i then f a else 0

def mixed [DecidableEq P] (bag s : Finset P) : ℕ :=
  if (bag ∩ s).Nonempty ∧ (bag \ s).Nonempty then 1 else 0

def cost [DecidableEq P] [Fintype B] (bags : B → Finset P) (s : Finset P) :=
  ∑ v, mixed (bags v) s

structure Least [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (term colour side : Finset P) : Prop where
  agrees : side ∩ term = colour
  optimal : ∀ t, t ∩ term = colour → cost bags side ≤ cost bags t
  minimal : ∀ t, t ∩ term = colour → cost bags t ≤ cost bags side → side ⊆ t

def harmonic (m : ℕ) := ∑ i ∈ range m, (1:ℝ)/(i+1)

def score (m r : ℕ) (near far : ℕ → ℕ) :=
  ∑ i ∈ range m, if near i ≤ r ∧ r < far i then
    (1:ℝ)/(((range m).filter (fun j => near j ≤ r)).card : ℝ) else 0

def cuts {K : Type} [DecidableEq K] (s : Finset K) (x y : K) :=
  (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s)

end ExcessFlow
