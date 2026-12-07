module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ReversibleSnap

noncomputable section

def forestWeight {T F : Type*} [Fintype T]
    (count : F → T → ℝ) (f : F) : ℝ :=
  ∑ t, count f t

def snapProposal {T F : Type*} [Fintype T] [Fintype F]
    (count : F → T → ℝ) (centers : ℝ) (t u : T) : ℝ :=
  ∑ f, count f t * count f u / (centers * forestWeight count f)

def acceptFlow (forward reverse : ℝ) : ℝ :=
  forward * min 1 (reverse / forward)

def tracedProposal {T B A : Type*} (backbone : A → T → B)
    (h : A → B → B → ℝ) (pluck insert : T → A → ℝ) (a : A) (t u : T) : ℝ :=
  pluck t a * h a (backbone a t) (backbone a u) * insert u a

inductive Slot where
  | tip
  | port
  | fork (left right : Slot)
  deriving DecidableEq

def Slot.tips : Slot → ℕ
  | .tip => 1
  | .port => 0
  | .fork left right => left.tips + right.tips

def Slot.ports : Slot → ℕ
  | .tip => 0
  | .port => 1
  | .fork left right => left.ports + right.ports

def legalShapes : ℕ → List Slot
  | 0 => [.tip, .port]
  | h + 1 => .tip :: (legalShapes h).flatMap
      (fun l => (legalShapes h).map (Slot.fork l))

def slotCount (h a b : ℕ) : ℕ :=
  ((legalShapes h).filter fun s => s.tips == a && s.ports == b).length

def minCost {C : Type*} [Fintype C] [Nonempty C] (cost : C → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty cost

end

end ReversibleSnap
