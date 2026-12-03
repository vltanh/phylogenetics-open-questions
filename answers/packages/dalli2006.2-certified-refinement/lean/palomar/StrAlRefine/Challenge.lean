import Mathlib

set_option autoImplicit false

namespace StrAlRefineChallenge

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


/-- Increasing suffix length only tightens the interval for a gap-opening indicator. -/
theorem monotoneOpening (history : List Observation) (move : Move) (k : ℕ) :
    (openingBounds history move k).1 ≤ (openingBounds history move (k+1)).1 ∧
    (openingBounds history move (k+1)).1 ≤ needsOpen history move ∧
    needsOpen history move ≤ (openingBounds history move (k+1)).2 ∧
    (openingBounds history move (k+1)).2 ≤ (openingBounds history move k).2 := by
  sorry

/-- Prefix coordinates and the suffix moves suffice for the finite-history cost bounds. -/
theorem commonSuffixState (L R : List Bool) (p q : List Move) (k : ℕ)
    (hl : leftCount p = leftCount q) (hr : rightCount p = rightCount q)
    (hleft : leftCount p ≤ L.length) (hright : rightCount p ≤ R.length)
    (same : suffix p k = suffix q k) (move : Move) :
    openingBounds (observe L R p) move k = openingBounds (observe L R q) move k := by
  sorry

/-- One more move than the total trailing gap length always resolves a relevant pair. -/
theorem sufficientDepth (L R : List Bool) (path : List Move)
    (hp : complete L R path) (move : Move) (k : ℕ)
    (hk : trailingGap L + trailingGap R < k) :
    openingBounds (observe L R path) move k =
      (needsOpen (observe L R path) move, needsOpen (observe L R path) move) := by
  sorry

/-- When both rows have been seen, this history depth is sharp over prefixes. -/
theorem necessaryHistory (L R : List Bool) (hl : true ∈ L) (hr : true ∈ R)
    (k : ℕ) (hk : k ≤ trailingGap L + trailingGap R)
    (move : Move) (hmove : move ≠ .both) :
    ∃ p q : List Move, complete L R p ∧ complete L R q ∧ suffix p k = suffix q k ∧
      needsOpen (observe L R p) move ≠ needsOpen (observe L R q) move := by
  sorry

/-- Per-path bounds follow by charging no unknown or every unknown opening. -/
theorem scoreSandwich {n : ℕ} (base : ℝ) (e : Fin n → Event) (k : ℕ)
    (hnonneg : ∀ i, 0 ≤ (e i).weight) :
    lowScore base e k ≤ lowScore base e (k+1) ∧
    lowScore base e (k+1) ≤ trueScore base e ∧
    trueScore base e ≤ highScore base e (k+1) ∧
    highScore base e (k+1) ≤ highScore base e k := by
  sorry

/-- A certified relaxed optimum bounds every improvement over the incumbent. -/
theorem boundedGain {P : Type} (score optimistic : P → ℝ) (incumbent winner : P)
    (hupper : ∀ path, score path ≤ optimistic path)
    (hwin : ∀ path, optimistic path ≤ optimistic winner) :
    ∀ path, score path - score incumbent ≤ optimistic winner - score incumbent := by
  sorry

/-- A strict score increase cannot run forever on a finite alignment space. -/
theorem strictTermination {P : Type} [Finite P] (score : P → ℝ) :
    ¬ ∃ chain : ℕ → P, ∀ t, score (chain t) < score (chain (t+1)) := by
  sorry

end StrAlRefineChallenge
