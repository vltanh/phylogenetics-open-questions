module

public import Mathlib

@[expose] public section

noncomputable section
namespace SixTaxonRoot
open Finset
open scoped Classical BigOperators

variable {A : Type} {n : ℕ}

def Law [Fintype A] (p : A → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def avg [Fintype A] (p f : A → ℝ) := ∑ x, p x * f x

def iid (n : ℕ) (p : A → ℝ) (x : Fin n → A) := ∏ i, p (x i)

def chance [Fintype A] (p : A → ℝ) (B : A → Prop) :=
  avg p (fun x => if B x then 1 else 0)

def estimate (f : A → ℝ) (x : Fin n → A) := (∑ i, f (x i)) / n

def tail (n : ℕ) (r : ℝ) := Real.exp (-(n : ℝ) * r^2 / 2)

end SixTaxonRoot
