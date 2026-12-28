module

public import CircularValidation.Core

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

def positions : Fin 6 → ℤ := ![4,40,0,0,20,40]

def lineZ (i j : Fin 6) := |positions i - positions j| + if i = j then 0 else 2

def lineTree : Distance 6 := fun i j => lineZ i j

def fitZ : Fin 6 → Fin 6 → ℤ :=
  ![![0,22,23,23,15,23], ![22,0,33,33,25,33], ![23,33,0,2,22,34],
    ![23,33,2,0,22,34], ![15,25,22,22,0,22], ![23,33,34,34,22,0]]

def lineFit : Distance 6 := fun i j => fitZ i j

end
end CircularValidation
