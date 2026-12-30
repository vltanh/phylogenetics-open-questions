module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace StrAlRefine

open scoped BigOperators

inductive Move where
  | both
  | left
  | right
  deriving DecidableEq

abbrev Observation := Bool × Bool

def seenLeft (trace : List Observation) : Bool := trace.any Prod.fst
def seenRight (trace : List Observation) : Bool := trace.any Prod.snd

def output (move : Move) (left right : List Bool) : Observation :=
  match move with
  | .both => (left.head?.getD false, right.head?.getD false)
  | .left => (left.head?.getD false, false)
  | .right => (false, right.head?.getD false)

def observe : List Bool → List Bool → List Move → List Observation
  | _, _, [] => []
  | L, R, m :: rest =>
    output m L R ::
      match m with
      | .both => observe (L.drop 1) (R.drop 1) rest
      | .left => observe (L.drop 1) R rest
      | .right => observe L (R.drop 1) rest

def leftCount (path : List Move) : ℕ := (path.filter (fun m => decide (m ≠ Move.right))).length
def rightCount (path : List Move) : ℕ := (path.filter (fun m => decide (m ≠ Move.left))).length

def complete (L R : List Bool) (path : List Move) : Prop :=
  leftCount path = L.length ∧ rightCount path = R.length

def informative (pair : Observation) : Bool := pair.1 || pair.2

def pairMove (observed : Observation) : Move :=
  if observed.1 then
    if observed.2 then .both else .left
  else .right

def lastRetained (observed : List Observation) : Option Move :=
  ((observed.filter informative).getLast?).map pairMove

def suffix {α : Type} (path : List α) (k : ℕ) : List α := path.drop (path.length - k)

def needsOpen (history : List Observation) (move : Move) : ℕ :=
  if lastRetained history = some move then 0 else 1

/-- Lower and upper indicators for a charged gap-opening event. -/
def openingBounds (history : List Observation) (move : Move) (k : ℕ) : ℕ × ℕ :=
  match lastRetained (suffix history k) with
  | some known =>
    let value := if known = move then 0 else 1
    (value, value)
  | none =>
    match seenLeft history, seenRight history with
    | true, true => (0, 1)
    | true, false =>
      let value := if move = .left then 0 else 1
      (value, value)
    | false, true =>
      let value := if move = .right then 0 else 1
      (value, value)
    | false, false => (1, 1)

def trailingGap (profile : List Bool) : ℕ :=
  (profile.reverse.takeWhile (fun present => !present)).length

structure Event where
  history : List Observation
  move : Move
  weight : ℝ

def trueScore {n : ℕ} (base : ℝ) (e : Fin n → Event) : ℝ :=
  base - ∑ i, (e i).weight * needsOpen (e i).history (e i).move

def lowScore {n : ℕ} (base : ℝ) (e : Fin n → Event) (k : ℕ) : ℝ :=
  base - ∑ i, (e i).weight * (openingBounds (e i).history (e i).move k).2

def highScore {n : ℕ} (base : ℝ) (e : Fin n → Event) (k : ℕ) : ℝ :=
  base - ∑ i, (e i).weight * (openingBounds (e i).history (e i).move k).1

end StrAlRefine
