module
public import Mathlib

@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

def avg (p f : X → ℝ) : ℝ := ∑ x, p x * f x
def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
def stationary (K : X → X → ℝ) (p : X → ℝ) :=
  ∀ y, ∑ x, p x * K x y = p y
def joined (K : X → X → ℝ) :=
  ∀ S : Finset X, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < K i j

def grad (K : X → X → ℝ) (h : X → ℝ) (x y : X) :=
  h y - avg (K x) h

def poisson (K : X → X → ℝ) (p g h : X → ℝ) :=
  ∀ x, g x - avg p g = h x - avg (K x) h

def stepCost (a b : Bool) : ℕ := if a = b then 0 else if a then 5 else 1
def rooted (a b c r i : Bool) :=
  stepCost false r + stepCost r i + stepCost r c + stepCost i a + stepCost i b
def triple (a b c : Bool) :=
  min (min (rooted a b c false false) (rooted a b c false true))
    (min (rooted a b c true false) (rooted a b c true true))
def rootVote (a b c : Bool) : ℕ := if a ∧ b ∧ ¬c then 1 else 0
def incompatible (score : ℕ) : ℕ := if score ≤ 1 then 0 else 1

variable {A : Type} [DecidableEq A]

def change (a b : A) : ℕ := if a = b then 0 else 1
def cost (a b c d x y : A) :=
  change a x + change b x + change x y + change c y + change d y
def distinctCount (a b c d : A) : ℕ := ({a,b,c,d} : Finset A).card
def vote (a b c d : A) : ℕ := if a = b ∧ c = d ∧ a ≠ c then 1 else 0
def informative (a b c d : A) := vote a b c d + vote a c b d + vote a d b c
def extra (a b c d : A) := vote a c b d + vote a d b c

variable {n : ℕ}

def reset (v : ℝ) (i j : Fin n) := (1-v)/n + if i = j then v else 0
def pair (a b : ℝ) (i j : Fin n) := ∑ x, reset a i x * reset b j x
def agree (a b c d e : ℝ) (i : Fin n) :=
  ∑ j, reset e i j * pair a b i i * pair c d j j
def cross (a b c d e : ℝ) (i : Fin n) :=
  ∑ j, reset e i j * pair a c i j * pair b d i j
def gap (s a b c d e : ℝ) :=
  (s-1)/s^2 * (a*b+c*d-e*(a*c+b*d)+(s-2)*(1-e)*a*b*c*d)

end DependentScores
