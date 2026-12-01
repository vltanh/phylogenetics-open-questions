import Mathlib

/-!
A deliberately explicit ghost-transparent scoring model.  A ghost causes that
pair's whole column to be omitted; this rule is not asserted to be equivalent
to every biological interpretation of MACSE or Hein frameshifts.
-/
namespace GhostMemory

inductive Cell where
  | ghost | gap | residue
  deriving DecidableEq, Fintype

inductive Mode where
  | base | left | right
  deriving DecidableEq, Fintype

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Column (n : ℕ) := Fin n → Cell
abbrev State (n : ℕ) := Pair n → Mode

/-- `none` is transparent, including a double gap. -/
def pairEvent : Cell → Cell → Option Mode
  | .residue, .residue => some .base
  | .residue, .gap => some .left
  | .gap, .residue => some .right
  | _, _ => none

def event {n : ℕ} (c : Column n) (p : Pair n) : Option Mode :=
  pairEvent (c p.val.1) (c p.val.2)

def step {n : ℕ} (q : State n) (c : Column n) : State n :=
  fun p => (event c p).getD (q p)

def run {n : ℕ} (q : State n) : List (Column n) → State n
  | [] => q
  | c :: cs => run (step q c) cs

def initial {n : ℕ} : State n := fun _ => .base

structure Penalties (n : ℕ) where
  leftOpen : Pair n → ℕ
  rightOpen : Pair n → ℕ
  leftExtend : Pair n → ℕ
  rightExtend : Pair n → ℕ

def opening {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftOpen p
  | .right => w.rightOpen p

def extension {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftExtend p
  | .right => w.rightExtend p

def eventCost {n : ℕ} (w : Penalties n) (p : Pair n)
    (old : Mode) : Option Mode → ℕ
  | none => 0
  | some new => extension w p new + if old = new then 0 else opening w p new

def charge {n : ℕ} (w : Penalties n) (q : State n) (c : Column n) : ℕ :=
  ∑ p, eventCost w p (q p) (event c p)

def score {n : ℕ} (w : Penalties n) (q : State n) : List (Column n) → ℕ
  | [] => 0
  | c :: cs => charge w q c + score w (step q c) cs

/-- Write a chosen state to just one row pair. -/
def privateColumn {n : ℕ} (p : Pair n) (m : Mode) : Column n :=
  fun i => if i = p.val.1 then (if m = .right then .gap else .residue)
    else if i = p.val.2 then (if m = .left then .gap else .residue)
    else .ghost

/-- Zero-opening modes are continuation-equivalent to the base mode. -/
def canonical {n : ℕ} (w : Penalties n) (p : Pair n) (m : Mode) : Mode :=
  if opening w p m = 0 then .base else m

def canonicalState {n : ℕ} (w : Penalties n) (q : State n) : State n :=
  fun p => canonical w p (q p)

abbrev Relevant (n : ℕ) (w : Penalties n) (p : Pair n) :=
  {m : Mode // m = .base ∨ opening w p m ≠ 0}

abbrev CanonicalStates (n : ℕ) (w : Penalties n) :=
  (p : Pair n) → Relevant n w p

/-- The exact semantic requirement on any streaming continuation memory. -/
structure ContinuationMemory (n : ℕ) (w : Penalties n) (S : Type*) where
  encode : List (Column n) → S
  sufficient : ∀ h k, encode h = encode k → ∀ tail,
    score w (run initial h) tail = score w (run initial k) tail

end GhostMemory
