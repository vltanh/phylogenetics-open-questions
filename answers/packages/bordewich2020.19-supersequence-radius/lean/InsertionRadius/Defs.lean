module
public import Mathlib
@[expose] public section

namespace InsertionRadius

/-- Input symbols may be indexed by natural numbers. -/
abbrev Word := List Nat
abbrev Family := List Word

def covers (f : Family) (w : Word) : Prop := ∀ t ∈ f, t.Sublist w
def feasible (f : Family) (cap : Nat) : Prop := ∃ x, x.length ≤ cap ∧ covers f x

def anchor (f : Family) : Word :=
  f.foldl (fun a t => if a.length < t.length then t else a) []

def shortestLength (f : Family) : Nat :=
  f.foldl (fun acc t => min acc t.length) (anchor f).length

/-- The reversed prefix represents the positions already consumed in the anchor.
The budget counts further W-only letters affordable after this emission. -/
def scan (budget : Nat) («prefix» : Word) (w t : Word) : List Word :=
  match w, t with
  | _, [] => []
  | [], b :: _ => [«prefix».reverse ++ [b]]
  | a :: as, b :: bs =>
    if a = b then scan budget (a :: «prefix») as bs
    else
      let here := «prefix».reverse ++ b :: a :: as
      match budget with
      | 0 => [here]
      | s+1 => here :: scan s (a :: «prefix») as (b :: bs)
termination_by w.length

def candidates (cap : Nat) (w t : Word) := scan (cap - t.length) [] w t

def missing (f : Family) (w : Word) : Option Word :=
  f.find? (fun t => decide (¬ t.Sublist w))

def visit (f : Family) (cap : Nat) : Nat → Word → Option Word
  | 0, w => if (missing f w).isNone then some w else none
  | j+1, w =>
    match missing f w with
    | none => some w
    | some t => (candidates cap w t).findSome? (visit f cap j)

def solve (f : Family) (cap : Nat) : Option Word :=
  let w := anchor f
  if cap < w.length then none else visit f cap (cap - w.length) w

/-- Number of nodes in the tree when all siblings are examined, including the root. -/
def nodes (f : Family) (cap : Nat) : Nat → Word → Nat
  | 0, _ => 1
  | j+1, w =>
    match missing f w with
    | none => 1
    | some t => 1 + ((candidates cap w t).map (nodes f cap j)).sum

def treeBound (arity depth : Nat) : Nat :=
  ((List.range (depth + 1)).map fun j => arity ^ j).sum

end InsertionRadius
