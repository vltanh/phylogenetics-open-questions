import Mathlib

-- BEGIN SHARED LOWER DEFINITIONS
namespace BoundedReconstruction

namespace LowerBound

noncomputable section

inductive Quartet where
  | q01_23
  | q02_13
  | q03_12
  deriving DecidableEq

def quartetSide : Quartet → Fin 4 → Bool
  | .q01_23, b => decide (b.val < 2)
  | .q02_13, b => decide (b.val = 0 ∨ b.val = 2)
  | .q03_12, b => decide (b.val = 0 ∨ b.val = 3)

/-- Leaf addresses in four complete binary blobs. -/
abbrev BlobLeaf (h : ℕ) := Fin 4 × (Fin h → Bool)

/-- Unit-edge leaf distance inside a complete binary tree of height `h`. -/
def binaryLeafDistance : (h : ℕ) → (Fin h → Bool) → (Fin h → Bool) → ℕ
  | 0, _, _ => 0
  | h + 1, x, y =>
      if x 0 = y 0 then
        binaryLeafDistance h (fun i => x i.succ) (fun i => y i.succ)
      else 2 * (h + 1)

/-- Actual leaf path-distance formula of the specified quartet of blobs. -/
def quartetBlobDistance (h : ℕ) (q : Quartet) (x y : BlobLeaf h) : ℝ :=
  if x.1 = y.1 then (binaryLeafDistance h x.2 y.2 : ℝ)
  else 2 * (h : ℝ) + 2 + if quartetSide q x.1 = quartetSide q y.1 then 0 else 1

/-- The exact bounded oracle: equality at the cutoff remains observable. -/
def quartetOracle (h : ℕ) (q : Quartet) (τ : ℝ)
    (x y : BlobLeaf h) : Option ℝ := by
  classical
  exact if quartetBlobDistance h q x y ≤ τ
    then some (quartetBlobDistance h q x y) else none

def blobZero (h : ℕ) (b : Fin 4) : BlobLeaf h := (b, fun _ => false)

end

end LowerBound

end BoundedReconstruction
-- END SHARED LOWER DEFINITIONS
