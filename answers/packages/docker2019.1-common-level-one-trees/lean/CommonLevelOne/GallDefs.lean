module

public import CommonLevelOne.Defs

@[expose] public section

namespace CommonLevelOne

namespace Tree

variable {α β : Type}

/-- At a vertex with one surviving child suppress the vertex. -/
def joinOptional : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | some a, some b => some (.fork a b)
  | some a, none => some a
  | none, b => b

def fringe : Option (Tree α) → List α
  | some t => t.leaves
  | none => []

def side (ports : List α) (g : α → Tree β) (tail : Option (Tree β)) :
    Option (Tree β) :=
  ports.foldr (fun x t => joinOptional (some (g x)) t) tail

/-- Port lists run from the split towards the reticulation. False retains the left arc. -/
def switched (a b : List α) (z : α) (g : α → Tree β) (bit : Bool) :
    Option (Tree β) :=
  joinOptional (side a g (if bit then none else some (g z)))
    (side b g (if bit then some (g z) else none))

def gall (a b : List α) (z : α) (bit : Bool) : Option (Tree α) :=
  switched a b z leaf bit

end Tree

end CommonLevelOne
