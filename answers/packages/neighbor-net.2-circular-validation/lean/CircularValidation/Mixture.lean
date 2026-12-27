module

public import CircularValidation.Contrast

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def blend {I : Type} [Fintype I] (mass : I → ℝ) (D : I → Distance n) : Distance n :=
  fun i j => ∑ r, mass r * D r i j

def simpleCut (A : Fin n → Bool) : Distance n :=
  fun i j => if A i = A j then 0 else 1

def patterns : Fin 3 → Fin 4 → Bool :=
  ![![true,true,false,false],![true,false,true,false],![true,false,false,true]]

def star : Distance 4 := fun i j => if i = j then 0 else 2/3

end
end CircularValidation
