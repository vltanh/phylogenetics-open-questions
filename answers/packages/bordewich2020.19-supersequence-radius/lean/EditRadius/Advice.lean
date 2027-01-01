module

public import EditRadius.Explore
public import EditRadius.Layer
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem view_count (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (X : Word) :
    (view P r W A X).card ≤ querySize r := by
  sorry

theorem advice_count {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r)) (J : Finset Key) :
    (advice T b t P r W A xs J).card ≤ (t+1)*querySize r := by
  sorry

theorem preserves_budget (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (X : Word) (hx : inside A X) (hc : cuts P r W A X) (s y : List Event)
    (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s)) (hlen : s.length ≤ r)
    (hy : legal W.length A 0 y) (hp : profile P r W none s = profile P r W none y)
    (hk : traceKeys P 0 s ∩ view P r W A X ⊆ traceKeys P 0 y)
    (d : ℕ) (hd : d ≤ r) (he : lev (write 0 W s) X ≤ d) :
    lev (write 0 W y) X ≤ d := by
  sorry

end EditRadius
