module

public import AugistLikelihood.HistoryDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

/-- Sample nodes 0, 1 and 2, cherry 3, gene root 4. -/
def tripletGene (p : Finset (Fin 5)) : Option (Fin 5) :=
  if p = {0,1} then some 3 else if p = {2,3} then some 4 else none

def tripletTree (x : ℝ) (a b c : Fin 5) : Population (Fin 5) :=
  .split (.split (.tip {a}) (.tip {b}) 1 1) (.tip {c}) x 1

end AugistLikelihood
