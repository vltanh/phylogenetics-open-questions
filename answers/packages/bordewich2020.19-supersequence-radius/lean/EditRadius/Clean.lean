module

public import EditRadius.Distance
public import EditRadius.Slide

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem clean_bound {I K : Type} (N : Node I K) (D E r : ℕ)
    (hf : fits N.U N.A D E r) (X T : Word) (h : cleanRow N X T r) :
    upperCost (restrictTo N.Z E) (penalty (gapFee N.U N.A E)) T ≤ lev T X := by
  sorry

end EditRadius
