module
public import DependentScores.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

structure Point (X : Type) where
  start : X
  last : X
  value : ℝ

def initial (x : X) : Point X := ⟨x,x,0⟩

def move (K : X → X → ℝ) (h : X → ℝ) (t : Point X) (y : X) : Point X :=
  ⟨t.start,y,t.value + grad K h t.last y⟩

def push (K : X → X → ℝ) (h : X → ℝ) (f : Point X → ℝ) (t : Point X) :=
  ∑ y, K t.last y * f (move K h t y)

def run (K : X → X → ℝ) (p h : X → ℝ) : ℕ → (Point X → ℝ) → ℝ
  | 0, f => ∑ x, p x * f (initial x)
  | n+1, f => run K p h n (push K h f)

def variance (K : X → X → ℝ) (h : X → ℝ) (x : X) :=
  ∑ y, K x y * grad K h x y ^ 2

def total (p g h : X → ℝ) (n : ℕ) (t : Point X) :=
  n * avg p g + h t.start - h t.last + t.value

def event (P : Point X → Prop) (t : Point X) : ℝ := if P t then 1 else 0

structure Model (K : X → X → ℝ) (p : X → ℝ) : Prop where
  rows : ∀ x, law (K x)
  prob : law p
  stat : stationary K p

end DependentScores
