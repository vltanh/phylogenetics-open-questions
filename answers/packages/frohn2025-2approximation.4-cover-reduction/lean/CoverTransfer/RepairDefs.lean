module

public import CoverTransfer.PairDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {I S : Type}

def edit (x y : S) : ℕ := if x = y then 0 else 1

def retainedArc (on : Bool) (x y : S) : ℕ := if on then edit x y else 0

def subdivide (on : Bool) (x z y : S) : ℕ := edit x z + retainedArc on z y

def originalScore [Fintype I] (base : ℕ) (on : I → Bool) (x y : I → S) :=
  base + ∑ i, retainedArc (on i) (x i) (y i)

def repairScore [Fintype I] (base : ℕ) (on : I → Bool) (x y z a : I → S) :=
  base + ∑ i, (subdivide (on i) (x i) (z i) (y i) + edit (z i) (a i))

/-- A labelled pendant tree with its ordinary tree arcs. -/
inductive Pendant (S : Type) where
  | leaf (s : S)
  | fork (s : S) (l r : Pendant S)

def topState : Pendant S → S
  | .leaf s | .fork s _ _ => s

def tips : Pendant S → List S
  | .leaf s => [s]
  | .fork _ l r => tips l ++ tips r

def pendantCost : Pendant S → ℕ
  | .leaf _ => 0
  | .fork s l r => edit s (topState l) + pendantCost l + (edit s (topState r) + pendantCost r)

def repaint (s : S) : Pendant S → Pendant S
  | .leaf t => .leaf t
  | .fork _ l r => .fork s (repaint s l) (repaint s r)

def exactTips [Fintype S] (T : Pendant S) := (tips T).Nodup ∧ ∀ a, a ∈ tips T

def bundleCost [Fintype I] (base : ℕ) (on : I → Bool) (x y z : I → S) (T : I → Pendant S) :=
  base + ∑ i, (subdivide (on i) (x i) (z i) (y i) +
    (edit (z i) (topState (T i)) + pendantCost (T i)))

end
end CoverTransfer
