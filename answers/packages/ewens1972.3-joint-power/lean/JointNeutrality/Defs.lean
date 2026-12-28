module
public import Mathlib

@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def mean (p f : X → ℝ) := ∑ x, p x * f x

def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def rule (f : X → ℝ) := ∀ x, f x ∈ Set.Icc (0:ℝ) 1

def tails (p s : X → ℝ) (c : ℝ) := ∑ x with c < s x, p x
def ties (p s : X → ℝ) (c : ℝ) := ∑ x with s x = c, p x

def threshold (s f : X → ℝ) (c : ℝ) :=
  rule f ∧ (∀ x, c < s x → f x = 1) ∧ (∀ x, s x < c → f x = 0)

def test (s : X → ℝ) (c r : ℝ) (x : X) :=
  if c < s x then 1 else if s x = c then r else 0

def marginal (p : X → ℝ) (stat : X → Y) (y : Y) :=
  ∑ x with stat x = y, p x

def mix (w : I → ℝ) (p : I → X → ℝ) (x : X) := ∑ i, w i * p i x

def pushed (K : I → X → ℝ) (f : X → ℝ) (i : I) := mean (K i) f

def conditional (p : X → ℝ) (D : X → Prop) (x : X) :=
  if D x then p x / (∑ y with D y, p y) else 0

def payoff (p a b : ℝ) := p*a + (1-p)*b

def hit (α u : ℝ) := if α ≤ u then α/u else 1

def miss (α u : ℝ) := if α ≤ u then 0 else (α-u)/(1-u)

def eventRule (D : X → Prop) (α u : ℝ) (x : X) :=
  if D x then hit α u else miss α u

def eventMass (p : X → ℝ) (D : X → Prop) := ∑ x with D x, p x

end JointNeutrality
