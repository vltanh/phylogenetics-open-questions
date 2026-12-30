module

public import FitchCompletion.OrderedDeletion
public meta import FitchCompletion.OrderDefs

@[expose] public section

open FitchCompletion
open Finset

def graph : Matrix 3 := fun i j => i != j && i + j != 2

def tags : List (Vertex 3) :=
  (List.finRange 3).map Sum.inl ++ [.inr (.inl ())] ++
    ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => .inr (.inr (i,j)))

def given (x y : Vertex 3) : Bool :=
  @decide (deletionInput graph x y) (by
    rcases x with i|(_|⟨u,v⟩) <;> cases y <;> rw [deletionInput] <;> infer_instance)

def retained (p : Layout 3) (x y : Vertex 3) : Bool :=
  @decide (fit graph p x y) (by cases y <;> rw [fit] <;> infer_instance)

def rows (r : Vertex 3 → Vertex 3 → Bool) : IO Unit :=
  for x in tags do
    IO.println (String.join (tags.map fun y => if r x y then "1" else "0"))

def main : IO Unit := do
  rows given
  for p in [Equiv.refl (Fin 3), Equiv.swap (0 : Fin 3) 1] do
    rows (retained p)
    IO.println s!"{fixedCost graph} {lengthSum graph p}"
