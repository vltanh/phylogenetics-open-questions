module

public import SequenceML.Search

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

def halfRate : Clock := ⟨2,1,by decide⟩
def tips : Forest 2 := [leaf 0,leaf 1]
def constantData (s : ℕ) : Alignment 2 s := fun _ _ => 0

def trioParents : Fin 6 → Parents 6 :=
  ![.single 4, .single 3, .single 5, .pair 4 5, .single 6, .single 6]

def trio : Network 6 where
  parents := trioParents
  older := by
    intro i
    fin_cases i <;> simp [trioParents,Parents.after]

def origins : Fin 3 → Vertex 6 := ![0,1,2]

def adjust (w : Settings 6) (g : ℝ) : Settings 6 := { w with gamma := fun _ => g }

def hybrid {s : ℕ} {P : Type} (d : Design 6 P) (w : Settings 6) (o : Alignment 3 s)
    (g : ℝ) := likelihood trio d (adjust w g) origins o

end
end SequenceML
