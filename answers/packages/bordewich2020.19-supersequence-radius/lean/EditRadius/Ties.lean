module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem same_cost {A : Type} [Fintype A] [Nonempty A] (Z : A → Word)
    (d : A → A → ℕ) (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T Y : Word) (placement : ∀ c, lev Y (Z c) ≤ g c) :
    let B := upperCost Z g T
    let M := bill w (fun e => lev T (Z e))
    lev T Y ≤ B ∧ M ≤ mass w * B ∧
      (M = mass w * B → lev T Y = B) := by
  sorry

end EditRadius
