module
public import RelativeBlocks.FairDefs
public import RelativeBlocks.QuartetDefs
public import RelativeBlocks.BranchDefs

@[expose] public noncomputable section

open Finset

namespace RelativeBlocks

def minLeaf {I Ω : Type*} [Fintype I] [Nonempty I] (P : I → ℕ → Ω → ℕ) (k : ℕ) (w : Ω) : ℕ :=
  univ.inf' univ_nonempty (fun i => P i k w)

end RelativeBlocks
