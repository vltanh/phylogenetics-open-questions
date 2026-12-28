module

public import CoverTransfer.Schedule
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V E R : Type}

abbrev Inc (E : Type) := E × Bool
abbrev Rail (E : Type) := Inc E × Bool
abbrev Request (E : Type) := E ⊕ (Inc E × Inc E)
abbrev OrderAt (E : Type) := Rail E → List (Request E × Bool)
abbrev Scaffold (R E : Type) := List ((R ⊕ Rail E) × (R ⊕ Rail E))

/-- Each incidence belongs to one endpoint. A request has a separate port for each bit. -/
def terminal : Request E → Bool → Rail E
  | .inl e, b => ((e,b),false)
  | .inr (i,j), b => if b then (j,true) else (i,false)

def enabled (own : Inc E → V) : Request E → Prop
  | .inl _ => True
  | .inr (i,j) => own i = own j

def listedPair (own : Inc E → V) (order : OrderAt E) : Prop :=
  ∀ d, enabled own d → ∀ i b, (d,i) ∈ order (terminal d b)

def uncut [Fintype E] (own : Inc E → V) (c : V → Bool) : ℕ :=
  ∑ e, if c (own (e,false)) = c (own (e,true)) then 1 else 0

/-- The chosen parent and the reticulation state determine all charged selector edges. -/
structure Pass (E : Type) where
  port : Rail E → Request E → Bool → Bool
  pick : Request E → Bool → Bool
  label : Request E → Bool → Bool

def bits (order : OrderAt E) (P : Pass E) (w : Rail E) :=
  (order w).map fun d => P.port w d.1 d.2

def firstBit (order : OrderAt E) (P : Pass E) (w : Rail E) :=
  firstState (bits order P w)

def transitions (order : OrderAt E) (P : Pass E) (w : Rail E) :=
  flips (firstBit order P w) (bits order P w)

def routeFee (P : Pass E) (d : Request E) (i : Bool) :=
  move (P.port (terminal d (P.pick d i)) d i) (P.label d i) + move (P.label d i) i

def pairFee (P : Pass E) (d : Request E) :=
  routeFee P d false + routeFee P d true

def checkFee [Fintype E] (own : Inc E → V) (P : Pass E) (i : Inc E) :=
  ∑ j : Inc E, if own i = own j then pairFee P (.inr (i,j)) else 0

def passRoutes [Fintype E] (own : Inc E → V) (P : Pass E) :=
  (∑ e, pairFee P (.inl e)) + ∑ i, checkFee own P i

def passCost [Fintype E] (own : Inc E → V) (order : OrderAt E) (P : Pass E) :=
  (∑ w, transitions order P w) + passRoutes own P

def stableAt (own : Inc E → V) (order : OrderAt E) (P : Pass E) (v : V) :=
  ∃ j, own j = v ∧ transitions order P (j,true) = 0

def decode (own : Inc E → V) (order : OrderAt E) (P : Pass E) (v : V) : Bool :=
  if h : stableAt own order P v then !(firstBit order P (Classical.choose h,true))
  else false

def staticBit (own : Inc E → V) (c : V → Bool) (w : Rail E) :=
  xor (c (own w.1)) w.2

def staticPass (own : Inc E → V) (c : V → Bool) : Pass E where
  port w _ _ := staticBit own c w
  pick d i := !(staticBit own c (terminal d false) == i)
  label _ i := i

/-- A guard connects opposite rails of one incidence to a state-one leaf. -/
structure Guard (E : Type) where
  port : Rail E → Bool
  pick : Inc E → Bool
  label : Inc E → Bool

def guardRoute (g : Guard E) (i : Inc E) :=
  move (g.port (i,g.pick i)) (g.label i) + move (g.label i) true

def staticGuard (own : Inc E → V) (c : V → Bool) : Guard E where
  port := staticBit own c
  pick i := !c (own i)
  label _ := true

/-- Score the network on its full switching before suppressing any vertices. -/
def wire (order : OrderAt E) (front back : Guard E) (passes : List (Pass E))
    (w : Rail E) : List Bool :=
  front.port w :: (passes.flatMap fun P => bits order P w) ++ [back.port w]

def networkScore [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) :=
  (B.map fun a => move (lab a.1) (lab a.2)).sum +
  (∑ w, path false (lab (.inr w) :: wire order front back passes w) false) +
  (∑ i, (guardRoute front i + guardRoute back i)) +
  (passes.map (passRoutes own)).sum

def netScores [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (t : ℕ) : Set ℕ :=
  {s | ∃ lab front back passes, List.length passes = t ∧
    networkScore own order B lab front back passes = s}

def requests [Fintype E] (own : Inc E → V) :=
  (univ.filter (fun d : Request E × Bool => enabled own d.1)).toList

def railOrder [Fintype E] (own : Inc E → V) (w : Rail E) :=
  (requests own).filter (fun d => decide (∃ b, terminal d.1 b = w))

def clauseMiss (own : Inc E → V) (want : E → Bool) (c : V → Bool) (e : E) : ℕ :=
  if c (own (e,false)) = want e ∨ c (own (e,true)) = want e then 0 else 1

def violations [Fintype E] (own : Inc E → V) (want : E → Bool) (c : V → Bool) :=
  ∑ e, clauseMiss own want c e

def clauseRoutes [Fintype E] (own : Inc E → V) (want : E → Bool) (P : Pass E) :=
  (∑ e, routeFee P (.inl e) (want e)) + ∑ i, checkFee own P i

def clausePass [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (P : Pass E) :=
  (∑ w, transitions order P w) + clauseRoutes own want P

/-- A port in a position without a selector is a subdivision on its rail. -/
def clauseScore [Fintype E] (own : Inc E → V) (want : E → Bool) (order : OrderAt E)
    (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) :=
  (B.map fun a => move (lab a.1) (lab a.2)).sum +
  (∑ w, path false (lab (.inr w) :: wire order front back passes w) false) +
  (∑ i, (guardRoute front i + guardRoute back i)) +
  (passes.map (clauseRoutes own want)).sum

def clauseScores [Fintype E] (own : Inc E → V) (want : E → Bool) (order : OrderAt E)
    (B : Scaffold R E) (t : ℕ) : Set ℕ :=
  {s | ∃ lab front back passes, List.length passes = t ∧
    clauseScore own want order B lab front back passes = s}

end
end CoverTransfer
