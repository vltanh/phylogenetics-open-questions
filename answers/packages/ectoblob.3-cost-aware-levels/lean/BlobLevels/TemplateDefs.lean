module

public import BlobLevels.SampleDefs

@[expose] public noncomputable section

open Finset

namespace BlobLevels

def pairProposal {m : ℕ} {Z : Type*} (i j : Fin m) (a b : Z → ℝ) : Proposal m Z where
  rows := {i,j}
  size := (card_insert_le _ _).trans (by simp)
  read w := (a (w ⟨i,by simp⟩), b (w ⟨j,by simp⟩))

end BlobLevels
