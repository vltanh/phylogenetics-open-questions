module

public import TwoCycleChains.ResponseDefs

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

/-- One parallel pair followed by an ordinary spacer in backward time. -/
def block (p : Fin 4 → ℝ) : List Segment := [.cycle (p 0) (p 1) (p 2),.edge (p 3)]

def active (p : Fin 4 → ℝ) : Prop := ∀ i, interior (p i)

def blockMap (p : Fin 4 → ℝ) : Summary :=
  ![survive2 (p 0) (p 1) (p 2)*p 3,
    survive3 (p 0) (p 1) (p 2)*p 3^3,
    survive4 (p 0) (p 1) (p 2)*p 3^6,
    offset4 (p 0) (p 1) (p 2)]

def jacobian (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ blockMap p).toLinearMap

def regularSet : Set (Fin 4 → ℝ) := {p | (jacobian p).det ≠ 0}

def referencePoint : Fin 4 → ℝ := ![1/2,1/2,1/4,1/2]

def paddedBlocks (n : ℕ) (ε : ℝ) : List Segment :=
  (List.replicate n (block ![1/2,1-ε,1-ε,1-ε])).flatten

def cycleCount (ps : List Segment) : ℕ :=
  ps.countP (fun s => match s with | .edge _ => false | .cycle _ _ _ => true)

end TwoCycleChains
