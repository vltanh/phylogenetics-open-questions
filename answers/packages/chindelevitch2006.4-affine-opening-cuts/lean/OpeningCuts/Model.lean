import Mathlib

namespace OpeningCuts

inductive Mark where
  | neutral
  | reset
  | hit
  deriving DecidableEq

def openings : Bool → List Mark → ℕ
  | _, [] => 0
  | paid, .neutral :: rest => openings paid rest
  | _, .reset :: rest => openings false rest
  | paid, .hit :: rest => (if paid then 0 else 1) + openings true rest

def noHitOnBothSidesOfReset (marks : List Mark) : Prop :=
  ¬ ∃ before left right after : List Mark,
    marks = before ++ [.hit] ++ left ++ [.reset] ++ right ++ [.hit] ++ after

def markOf (direction : Bool × Bool) (p : Bool × Bool) : Mark :=
  if p = (true,true) then .reset
  else if p = direction then .hit else .neutral

def edgeOpenings (direction : Bool × Bool) (pairs : List (Bool × Bool)) : ℕ :=
  openings false (pairs.map (markOf direction))

def arc (x y : Bool) (a : ℕ) : ℕ :=
  if x && !y then a else 0

def chain : Bool → List Bool → ℕ
  | _, [] => 0
  | old, new :: more => arc old new 1 + chain new more

def markResetBit (b : Bool) : Mark :=
  if b then .reset else .hit

def PositiveActivation (xs : List Bool) (z : Bool) : Prop :=
  ∀ x ∈ xs, x = true → z = true

def NegativeActivation (xs : List Bool) (z : Bool) : Prop :=
  ∀ x ∈ xs, z = true → x = true

def deletionOnly (pairs : List (Bool × Bool)) : Prop :=
  ∀ e ∈ pairs, e.2 = true → e.1 = true

def parentPresentChildBits (pairs : List (Bool × Bool)) : List Bool :=
  (pairs.filter Prod.fst).map Prod.snd

def deletionOpenings (parent child : List Bool) : ℕ :=
  edgeOpenings (true,false) (parent.zip child)

end OpeningCuts
