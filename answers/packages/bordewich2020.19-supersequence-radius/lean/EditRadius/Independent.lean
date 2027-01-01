module

public import EditRadius.Powers

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem joint_weights {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (d : ι → A → A → ℕ) (g w : ι → A → ℕ)
    (h : ∀ i, rounds (d i) (g i) (w i)) :
    mass (jointMass w) = ∏ i, mass (w i) ∧
    rounds (travel d) (penalty g) (jointMass w) := by
  sorry

end EditRadius
