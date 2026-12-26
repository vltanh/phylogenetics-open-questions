module

public import BlobLevels.GridDefs

@[expose] public noncomputable section

open Finset

namespace BlobLevels

/-- The risk of one level pair under the empirical calibration law. -/
def empirical {m : ℕ} {Z : Type*} (X : Fin m → Z) (loss : Z → Levels → ℝ) (u : Levels) : ℝ :=
  (∑ i, loss (X i) u) / (m : ℝ)

/-- A fixed rule for proposing a level pair from a specified set of rows. -/
structure Proposal (m : ℕ) (Z : Type*) where
  rows : Finset (Fin m)
  size : rows.card ≤ 2
  read : (rows → Z) → Levels

def Proposal.atSample {m : ℕ} {Z : Type*} (q : Proposal m Z) (X : Fin m → Z) : Levels :=
  q.read (fun i => X i)

end BlobLevels
