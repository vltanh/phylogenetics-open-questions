module

public import Fragmentation.TensorDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

def Fits (L : Axes) (b : Counts) : Prop :=
  List.Forall₂ (fun A n => A.cap ≤ n) L b

def Schedule.bounds : Schedule → Counts
  | .seed F => counts F
  | .branch _ _ P => P.bounds
  | .join plan P Q => assembleCounts plan (P.bounds ++ Q.bounds)
  | .cut P => P.bounds

/-- Branches and table inputs in the part above the nearest cuts. -/
def Schedule.branches : Schedule → ℕ
  | .seed _ => 0
  | .branch _ _ P => P.branches + 1
  | .join _ P Q => P.branches + Q.branches
  | .cut _ => 0

def Schedule.inputs : Schedule → ℕ
  | .seed _ => 0
  | .branch _ _ P => P.inputs
  | .join _ P Q => P.inputs + Q.inputs
  | .cut _ => 1

def Budget (n V : ℕ) : Schedule → Prop
  | .seed F => (counts F).sum ≤ n
  | .branch d _ P => Budget n V P ∧ d ≤ n
  | .join plan P Q => Budget n V P ∧ Budget n V Q ∧
      (assembleCounts plan (P.bounds ++ Q.bounds)).sum ≤ n
  | .cut P => Budget n V P ∧ P.bounds.prod ≤ V

def cherries (k : ℕ) : Forest := List.replicate k (.fork .tip .tip)

end Fragmentation
