module

public import LevelOneCover.WideDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

section

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

namespace Counter

/-- The stack sits between vertices 11 and 12. Leaf 4 is absent from the target. -/
def stack : Network :=
  ⟨5,{(5,6),(5,7),(6,3),(6,11),(7,8),(7,9),(8,1),(8,10),(10,0),(10,11),
       (9,4),(9,12),(11,12),(12,2)}⟩

def quartet : Network :=
  ⟨5,{(5,3),(5,7),(7,2),(7,8),(8,1),(8,0)}⟩

def fan : Network :=
  ⟨5,{(5,3),(5,6),(5,9),(6,0),(6,7),(7,1),(7,8),(8,4),(8,9),(9,2)}⟩

end Counter

end
end LevelOneCover
