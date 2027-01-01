module

public import EditRadius.Advice

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem finds_profile {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (hc : ∀ i, cuts P r W A (T i))
    (s : List Event) (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s))
    (hlen : s.length ≤ r) (hl : lengthOK (write 0 W s).length)
    (he : (failed T b (write 0 W s)).card ≤ t) :
    accepts T b t P r W A lengthOK := by
  sorry

end EditRadius
