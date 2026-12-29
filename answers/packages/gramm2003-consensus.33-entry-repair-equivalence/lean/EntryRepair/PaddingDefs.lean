module

public import EntryRepair.Defs

@[expose] public section

namespace EntryRepair

variable {R : Type}

/-- The columns within block c are read in the order 0, 1, 2. -/
def pad (M : Matrix R Nat Bool) (start : R → Nat) : Matrix R (Nat × Fin 3) Bool :=
  fun r p => if p.2 = 2 then M r p.1
    else if p.2 = 1 ∧ p.1 = start r then none
    else (M r p.1).map (fun _ => false)

def blocks (cells : List (R × Nat)) : List (R × (Nat × Fin 3)) :=
  cells.flatMap (fun p => [(p.1,p.2,0), (p.1,p.2,1), (p.1,p.2,2)])

end EntryRepair
