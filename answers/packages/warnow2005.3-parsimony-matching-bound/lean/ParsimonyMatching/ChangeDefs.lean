module

public import ParsimonyMatching.Defs

@[expose] public noncomputable section

open Finset

namespace ParsimonyMatching

variable {X : Type} [Fintype X] [DecidableEq X]

def edgeSet (full : Finset (Finset X)) :=
  full ∪ univ.image (fun x : X => ({x} : Finset X))

def paritySet (changed : Finset (Finset X)) : Finset X :=
  univ.filter fun x => Odd (changed.filter (x ∈ ·)).card

def changeRealizes (full : Finset (Finset X)) (s : Finset X) (changed : Finset (Finset X)) :=
  changed ⊆ edgeSet full ∧ sameSplit s (paritySet changed)

def binaryLength (full : Finset (Finset X)) (s : Finset X) : ℕ :=
  sInf {k | ∃ changed, changeRealizes full s changed ∧ changed.card = k}

def binaryScore (weight : Finset X → ℚ) (sites full : Finset (Finset X)) : ℚ :=
  ∑ s ∈ sites, weight s * binaryLength full s

def covers (edges : Finset (Finset X)) (w : Finset X → ℚ) (price : X → ℚ)
    (odds : Finset (Finset X)) (fee : Finset X → ℚ) : Prop :=
  (∀ x, 0 ≤ price x) ∧ (∀ b ∈ odds, 0 ≤ fee b) ∧ (∀ b ∈ odds, Odd b.card) ∧
    ∀ p ∈ edges, w p ≤ (∑ x ∈ p, price x) + ∑ b ∈ odds, if p ⊆ b then fee b else 0

def discounted (weight : Finset X → ℚ) (residual : Finset (Finset X))
    (charge : Finset X → Finset X → ℚ) (p : Finset X) : ℚ :=
  weight p - ∑ s ∈ residual, charge s p

end ParsimonyMatching
