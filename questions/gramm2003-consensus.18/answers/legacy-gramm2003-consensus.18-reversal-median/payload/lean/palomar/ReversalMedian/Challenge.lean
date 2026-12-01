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

namespace ReversalMedianChallenge
open ReversalMedian

/-- Theorem 1. -/
theorem project_step (keep : ℕ → Bool) {x y : Word} (h : Step x y) :
    Step (project keep x) (project keep y) := by
  sorry

/-- Theorem 1. -/
theorem expand_step (block : ℤ → Word) (signs : ∀ x, block (-x) = invert (block x))
    {x y : Word} (h : Step x y) : Step (expand block x) (expand block y) := by
  sorry

/-- Theorem 1. -/
theorem retract_budget (keep : ℕ → Bool) (block : ℤ → Word)
    (signs : ∀ x, block (-x) = invert (block x)) (xs : List Word)
    (fixed : ∀ x ∈ xs, expand block (project keep x) = x) (d : ℕ) :
    Feasible xs d ↔ Feasible (xs.map (project keep)) d := by
  sorry

/-- Theorem 2. -/
theorem step_breaks {x y : Word} (p : Step x y) : (edges x \ edges y).card ≤ 2 := by
  sorry

/-- Theorem 2. -/
theorem path_breaks {c : ℕ} {x y : Word} (p : Path c x y) :
    (edges x \ edges y).card ≤ 2*c ∧ (edges y \ edges x).card ≤ 2*c := by
  sorry

/-- Theorem 3. -/
theorem reference_breaks (x : Word) (xs : List Word) (d : ℕ)
    (p : Feasible (x::xs) d) : (missing (edges x) xs).card ≤ 2*d := by
  sorry

/-- Theorem 4. -/
theorem many_inputs {m : Word} {xs : List Word} {c d : ℕ} (p : Star m xs c)
    (hc : c ≤ d) (hk : d < xs.length) : m ∈ xs := by
  sorry

/-- Theorem 4. -/
theorem medoid_budget {k : ℕ} (hk : 0 < k) (cost : Fin k → ℕ)
    (pair : Fin k → Fin k → ℕ) (triangle : ∀ i j, pair i j ≤ cost i + cost j)
    (d : ℕ) (budget : ∑ i, cost i ≤ d) : ∃ i, ∑ j, pair i j ≤ 2*d := by
  sorry

end ReversalMedianChallenge
