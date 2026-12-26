module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace SparseSP
open Finset

def Rep {A : Type} (x : ℕ → A) (a b p : ℕ) : Prop :=
  ∀ i, a ≤ i → i + p < b → x i = x (i+p)

def Least {A : Type} (x : ℕ → A) (a b p : ℕ) : Prop :=
  0 < p ∧ Rep x a b p ∧ ∀ q, 0 < q → Rep x a b q → p ≤ q

def Marker {A : Type} (x : ℕ → A) (a b r : ℕ) : Prop :=
  ∀ p, 0 < p → p ≤ r → ¬Rep x a b p

def Periodic {A : Type} (x : List A) (p : ℕ) : Prop :=
  ∀ i (hi : i < x.length) (hp : i + p < x.length), x[i] = x[i+p]

def Sparse {I : Type} (rare : I → Finset ℕ) (slots : Finset ℕ) : Prop :=
  ∀ i z, z ∈ rare i → z ∈ slots

def tip {A : Type} (d : A → A → ℝ) (e : A) (a b : A) : ℝ :=
  d e a + d e b - d a b

def Weight {A : Type} [Fintype A] (p : A → ℝ) := ∑ a, p a

def Bill {A : Type} [Fintype A] (d : A → A → ℝ) (x y : A → ℝ) :=
  ∑ a, ∑ b, d a b * x a * y b

def Rad {A : Type} [Fintype A] (d : A → A → ℝ) (e : A) (x : A → ℝ) :=
  ∑ a, d e a * x a

def Reward {A : Type} [Fintype A] (d : A → A → ℝ) (e : A) (x : A → ℝ) :=
  Bill (tip d e) x x

def dev {A : Type} [DecidableEq A] (e : A) (x : A → ℝ) (a : A) :=
  if e = a then (0 : ℝ) else x a

def Matrix {A : Type} (d : A → A → ℝ) (m : ℝ) : Prop :=
  (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧
  (∀ a b c, d a c ≤ d a b + d b c) ∧ (∀ a b, d a b ≤ m) ∧
  (∀ a b, a ≠ b → 1 ≤ d a b)

end SparseSP
