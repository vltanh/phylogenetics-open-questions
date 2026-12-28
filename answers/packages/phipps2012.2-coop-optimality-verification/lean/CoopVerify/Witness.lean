module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

def sources : Fin 4 → Fin 9 := ![0,1,2,3]
def sinks : Fin 4 → Fin 9 := ![8,6,5,4]
def metric : Fin 9 → Fin 9 → ℝ≥0 := fun i j => data i j

def gap (s t u v : Fin 9) : Prop :=
  data s t + data u v < max (data s u + data t v) (data s v + data t u)

instance (s t u v : Fin 9) : Decidable (gap s t u v) := by unfold gap; infer_instance


end
end CoopVerify
