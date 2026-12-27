module
public import Mathlib
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X]

def total (p : X → ℝ) := ∑ x, p x

def mean (p f : X → ℝ) := ∑ x, p x * f x

def indicator (D : X → Prop) (x : X) : ℝ := if D x then 1 else 0

def prob (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ total p = 1

def rule (f : X → ℝ) := ∀ x, f x ∈ Set.Icc (0:ℝ) 1

def selected (p : X → ℝ) (D : X → Prop) (x : X) : ℝ :=
  if D x then p x else 0

def normalized (p : X → ℝ) (x : X) := p x / total p

def cond (p : X → ℝ) (D : X → Prop) := normalized (selected p D)

def push (p : X → ℝ) (s : X → Y) (y : Y) :=
  ∑ x, if s x = y then p x else 0

def combine {I : Type} [Fintype I] (w : I → ℝ) (P : I → X → ℝ) (x : X) :=
  ∑ i, w i * P i x

def tail (p t : X → ℝ) (x : X) := mean p (indicator (fun y => t x ≤ t y))

def rank [Fintype I] (t : I → ℝ) (i : I) :=
  (univ.filter (fun j => t i ≤ t j)).card

def similar (f : X → ℝ) (P : I → X → ℝ) (α : ℝ) :=
  ∀ i, mean (P i) f = α * total (P i)

def oddsMap (B a : ℝ) := B^2*a / (B^2*a+1-a)

def allowance (B α : ℝ) := α / (α + B^2*(1-α))

def factorBound (p q : X → ℝ) (B : ℝ) :=
  ∀ x, 0 ≤ p x ∧ p x ≤ B * q x ∧ q x ≤ B * p x

def valid (P : I → X → ℝ) (f : X → ℝ) (α : ℝ) :=
  rule f ∧ ∀ i, mean (P i) f ≤ α * total (P i)

def rateWeight [Fintype I] (c : ℝ) (u : I → ℝ) :=
  c * ∏ i, u i

end LinkedNeutrality
