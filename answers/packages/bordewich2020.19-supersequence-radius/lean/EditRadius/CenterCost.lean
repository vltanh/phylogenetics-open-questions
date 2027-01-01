module

public import EditRadius.Center

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem center_nodes {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (C : Finset I) :
    centerWork T b t r A C ≤ C.card*(4*(radix r)^7+1)^r*((t+1)*querySize r+1)^(3*r) := by
  sorry

end EditRadius
