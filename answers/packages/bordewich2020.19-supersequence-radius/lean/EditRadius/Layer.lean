module

public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem layer_spec (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (K : Finset Key) (xs : List (Shape r)) :
    layer P r W A K 0 none xs ↔
      ∃ s, legal W.length A 0 s ∧ profile P r W none s = xs ∧
        K ⊆ traceKeys P 0 s := by
  sorry

theorem equal_output_length (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (s t : List Event) (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hp : profile P r W none s = profile P r W none t) :
    (write 0 W s).length = (write 0 W t).length := by
  sorry

end EditRadius
