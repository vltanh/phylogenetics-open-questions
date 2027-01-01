module

public import EditRadius.Origin
public import EditRadius.WindowSymbol
public import EditRadius.Emission

@[expose] public noncomputable section

namespace EditRadius

open Finset

def colorOK (W : Word) (r : ℕ) (z : List Event) (e f : Event) :=
  e.emit.isSome = f.emit.isSome ∧
  (∀ c, e.emit = some c → (∃ v ∈ z, v.emit = some c) → f.emit = some c) ∧
  nearLetter r W e = nearLetter r W f ∧ windowsAgree W r e.pos f.pos

theorem paint_cost {W : Word} {A : Finset ℕ} {l u z : List Event} {e f : Event} {r : ℕ}
    (hs : legal W.length A 0 (l++[e]++u)) (hf : ∀ c ∈ f.emit, c ∈ A)
    (ok : colorOK W r z e f) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : (l++[e]++u).length ≤ r) (dist : lev (write 0 W (l++[e]++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++[repaint e f]++u)) (write 0 W z) ≤
    lev (write 0 W (l++[e]++u)) (write 0 W z) := by
  sorry

end EditRadius
