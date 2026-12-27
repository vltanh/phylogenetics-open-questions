module
public import Mathlib

@[expose] public noncomputable section
namespace HomologyChoice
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

def agrees (s t : X → ℝ) := ∀ x y, s x < s y → t x < t y

def ordered (s f : X → ℝ) := ∀ x y, s x ≤ s y → f x ≤ f y

def optimalScore (p q s : X → ℝ) :=
  ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∃ f, rule f ∧ ordered s f ∧ mean p f ≤ b ∧
    ∀ g, rule g → mean p g ≤ b → mean q g ≤ mean q f

def rival (c h : I → ℝ) (b v : ℝ) :=
  (∀ i, c i ≤ b → h i ≤ v) ∧
  (∀ i j, c i < b → b < c j →
    (c j-b)*h i + (b-c i)*h j ≤ (c j-c i)*v)

def pair (c h : I → ℝ) (b v : ℝ) :=
  ∃ i j, ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧
    (1-t)*c i + t*c j ≤ b ∧ (1-t)*h i + t*h j = v

def ceilingAt (c h : I → ℝ) (b v : ℝ) :=
  ∀ w, law w → mean w c ≤ b → mean w h ≤ v

def dominates (c h : I → ℝ) (d k : X → ℝ) (ε : ℝ) :=
  ∀ w, law w → ∃ z, law z ∧ mean z c ≤ mean w d ∧ mean w k ≤ mean z h + ε

def ffrac (q F T : ℝ) := (1-q)*F ≤ q*T

def bitCost (x : Bool × Bool) : ℝ :=
  (if x.1 then (1:ℝ)/20 else 19/20) * (if x.2 then (1:ℝ)/20 else 19/20)

def ratio (t : ℝ) (v : Bool) := if v then 1+19*t else 1-t
def leftGain (t : ℝ) (x : Bool × Bool) := bitCost x * ratio t x.1
def rightGain (t : ℝ) (x : Bool × Bool) := bitCost x * ratio t x.2
def blend (x : Bool × Bool) : ℝ :=
  if x.1 && x.2 then 1 else if x.1 || x.2 then 1/2 else 0

end HomologyChoice
