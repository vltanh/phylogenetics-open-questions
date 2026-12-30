module

public import RobustOrientations.BudgetDefs

@[expose] public section

namespace RobustOrientations

abbrev Counts := Bool → ℕ

def addStep (c : Counts) (t : Bool) : Counts := fun b => c b + if b = t then 1 else 0

variable {V E : Type} (G : Graph V E) (d : E → Bool)

def depart (e : E) (t : Bool) := if t then G.head d e else G.tail d e

def arrive (e : E) (t : Bool) := if t then G.tail d e else G.head d e

/-- The two coordinates count backward and forward traversals, including repetitions. -/
inductive Traversal (P : Bool → E → Prop) (x : V) : V → Counts → Prop
  | start : Traversal P x x (fun _ => 0)
  | step {c : Counts} (e : E) (t : Bool) (allow : P t e)
      (prev : Traversal P x (depart G d e t) c) :
      Traversal P x (arrive G d e t) (addStep c t)

/-- The closing edge cannot appear on the rest of the walk. -/
def Obstruction (r f : ℕ) : Prop :=
  ∃ e t c,
    Traversal G d (fun _ u => u ≠ e) (arrive G d e t) (depart G d e t) c ∧
    addStep c t true ≤ r ∧ addStep c t false ≤ f

end RobustOrientations
