module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace SiteFilter
open Finset

variable {S : Type} [Fintype S]

def bound (π : S → ℝ) : ℝ := ∑ i, (π i)^2 * (1 - π i)

variable [DecidableEq S] in
def pairMass (π : S → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (π i)^2 * (π j)^2

/-- Edges 0 to 3 are pendant and edge 4 joins the two interior vertices.
The generating split is 01|23. -/
abbrev Cuts := Fin 5 → Bool

def sameBlock (c : Cuts) (i j : Fin 4) : Bool :=
  i == j || (!c i.castSucc && !c j.castSucc && (i.val / 2 == j.val / 2 || !c 4))

def firstCompatible (c : Cuts) : Bool :=
  !(sameBlock c 0 1 || sameBlock c 0 3 || sameBlock c 2 1 || sameBlock c 2 3)

def secondCompatible (c : Cuts) : Bool :=
  !(sameBlock c 0 1 || sameBlock c 0 2 || sameBlock c 3 1 || sameBlock c 3 2)

def firstPaired (c : Cuts) : Bool := sameBlock c 0 2 || sameBlock c 1 3

def secondPaired (c : Cuts) : Bool := sameBlock c 0 3 || sameBlock c 1 2

def threeBlockCount (c : Cuts) : ℕ :=
  (if firstCompatible c && firstPaired c then 1 else 0) +
  (if secondCompatible c && secondPaired c then 1 else 0)

def fourBlockCount (c : Cuts) : ℕ :=
  (if firstCompatible c && !firstPaired c then 1 else 0) +
  (if secondCompatible c && !secondPaired c then 1 else 0)

def conditionalWrong {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) (c : Cuts) : ℝ :=
  (threeBlockCount c : ℝ) * bound π + (fourBlockCount c : ℝ) * pairMass π

def boundaryCuts (e : Fin 5) : Bool := e == 1 || e == 3

def blocks (c : Cuts) : ℕ :=
  (List.finRange 4 |>.filter fun i =>
    (List.finRange 4).all fun j => decide (i ≤ j) || !(sameBlock c i j)).length

def variableMass (π : S → ℝ) (n : ℕ) := 1 - ∑ s, π s ^ n
def rate (π : S → ℝ) := bound π / variableMass π 3

def dna (_ : Fin 4) : ℝ := 1/4
def binary (_ : Fin 2) : ℝ := 1/2

section Process
open scoped Classical
variable {X A : Type} [Fintype X]

structure Law (p : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1

def expect (p f : X → ℝ) := ∑ x, p x * f x

def hits (bad : X → Bool) (xs : List X) := (xs.filter bad).length

def nextValue (f : ℕ → ℝ) (h k : ℕ) : ℝ := if h ≤ k then 1 else f k

def cross (b : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | h::hs, k =>
      b * nextValue (cross b hs) h (k+1) + (1-b) * nextValue (cross b hs) h k

def risk (p : List X → X → ℝ) (alert : List X → ℕ → Bool) : List ℕ → List X → ℝ
  | [], _ => 0
  | h::hs, past => expect (p past) fun x =>
    if alert (x::past) h then 1 else risk p alert hs (x::past)

def reject (t a b h : ℕ) := decide (t+h ≤ max a b)
def win (t a b h : ℕ) := decide (max t b + h ≤ a ∨ max t a + h ≤ b)

variable [Fintype A] [Nonempty A]
def worst (f : A → ℝ) := univ.sup' univ_nonempty f

def value (K : A → X → ℝ) (pay : List X → ℝ) : ℕ → List X → ℝ
  | 0, s => pay s
  | n+1, s => worst fun a => expect (K a) (fun x => value K pay n (x::s))

def play (K : A → X → ℝ) (pay : List X → ℝ)
    (policy : ℕ → List X → A → ℝ) : ℕ → List X → ℝ
  | 0, s => pay s
  | n+1, s => expect (policy n s) fun a =>
    expect (K a) fun x => play K pay policy n (x::s)

end Process
end SiteFilter
