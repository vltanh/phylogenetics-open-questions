module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace ReversalMedian

abbrev Word := List ℤ

/-- Reverse marker order and orientation. -/
def invert (w : Word) : Word := w.reverse.map (- ·)

/-- A reversal, including an empty segment for padding a path. -/
def Step (x y : Word) : Prop := ∃ a b c : Word,
  x = a ++ b ++ c ∧ y = a ++ invert b ++ c

/-- A sequence of exactly this many (possibly empty) moves. -/
inductive Path : ℕ → Word → Word → Prop
  | nil (x) : Path 0 x x
  | cons {x y z n} : Step x y → Path n y z → Path (n+1) x z

/-- Paths from one proposed median to each input, with total length `cost`. -/
inductive Star (center : Word) : List Word → ℕ → Prop
  | nil : Star center [] 0
  | cons {x xs c t} : Path c center x → Star center xs t → Star center (x::xs) (c+t)

/-- Decide whether some center attains a specified budget. -/
def Feasible (xs : List Word) (budget : ℕ) : Prop :=
  ∃ center cost, cost ≤ budget ∧ Star center xs cost

def project (keep : ℕ → Bool) (x : Word) : Word := x.filter (fun v => keep v.natAbs)

def expand (block : ℤ → Word) (x : Word) : Word := x.flatMap block

/-- The exposed left and right extremities of consecutive signed markers. -/
def edge (x y : ℤ) : Sym2 ℤ := s(-x, y)

def boundary (a b : Word) : Finset (Sym2 ℤ) :=
  match a.getLast?, b.head? with
  | some x, some y => {edge x y}
  | _, _ => ∅

def edges : Word → Finset (Sym2 ℤ)
  | [] => ∅
  | x::xs => boundary [x] xs ∪ edges xs

/-- Reference adjacencies missing from at least one input. -/
def missing (ref : Finset (Sym2 ℤ)) : List Word → Finset (Sym2 ℤ)
  | [] => ∅
  | x::xs => (ref \ edges x) ∪ missing ref xs

end ReversalMedian
-- END SHARED DEFINITIONS
