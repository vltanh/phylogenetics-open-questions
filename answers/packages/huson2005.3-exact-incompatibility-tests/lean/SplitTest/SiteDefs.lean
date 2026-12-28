module

public import Mathlib

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A T : Type} {n : ℕ}

def Law [Fintype A] (p : A → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def avg [Fintype A] (p f : A → ℝ) := ∑ x, p x * f x

def iid (n : ℕ) (p : A → ℝ) (x : Fin n → A) := ∏ i, p (x i)

def chance [Fintype A] (p : A → ℝ) (B : A → Prop) :=
  avg p (fun x => if B x then 1 else 0)

def estimate (f : A → ℝ) (x : Fin n → A) := (∑ i, f (x i)) / n

abbrev Table (T : Type) := T → T → ℝ

def meanTable [Fintype A] (p : A → ℝ) (X : A → Table T) : Table T :=
  fun a b => avg p (fun s => X s a b)

def observed (X : A → Table T) (x : Fin n → A) : Table T :=
  fun a b => estimate (fun s => X s a b) x

def Bounded (X : A → Table T) : Prop :=
  ∀ s a b, X s a b ∈ Set.Icc (-1) 1

def UnitTable (p : Table T) : Prop := ∀ a b, p a b ∈ Set.Icc 0 1

def clip (v : ℝ) := max 0 (min 1 v)

def bottom (p : Table T) (r : ℝ) (a b : T) := clip (p a b - r)

def top (p : Table T) (r : ℝ) (a b : T) := clip (p a b + r)

def Four (a b c d : T) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- The least quartet product has no strict separation from both others. -/
def Ties (p : Table T) : Prop :=
  ∀ a b c d, Four a b c d →
    p a c * p b d ≤ p a b * p c d ∨ p a d * p b c ≤ p a b * p c d

def Margin (p : Table T) (a b c d : T) (δ : ℝ) : Prop :=
  Four a b c d ∧
    p a b * p c d + δ ≤ p a c * p b d ∧ p a b * p c d + δ ≤ p a d * p b c

def Separates (x : Table T) (r : ℝ) (a b c d : T) :=
  top x r a b * top x r c d < bottom x r a c * bottom x r b d ∧
  top x r a b * top x r c d < bottom x r a d * bottom x r b c

def scan (X : A → Table T) (r : ℝ) (x : Fin n → A) :=
  ∃ a b c d, Four a b c d ∧ Separates (observed X x) r a b c d

def tail (n : ℕ) (r : ℝ) := Real.exp (-(n : ℝ) * r^2 / 2)

end SplitTest
