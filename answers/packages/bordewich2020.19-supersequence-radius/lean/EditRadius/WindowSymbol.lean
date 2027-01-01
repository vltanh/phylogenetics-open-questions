module

public import EditRadius.RoundBox

@[expose] public noncomputable section

namespace EditRadius

open Finset

def windowsAgree (W : Word) (r i j : ℕ) :=
  ∀ d ≤ 2*D r, D r ≤ i+d → D r ≤ j+d ∧ W[i+d-D r]? = W[j+d-D r]?

theorem near_agree {W : Word} {r u c : ℕ} {e f : Event}
    (hn : nearLetter r W e = nearLetter r W f)
    (hw : windowsAgree W r e.pos f.pos) (he : e.emit = some c)
    (hu : W[u]? = some c) (h1 : u ≤ e.pos+D r) (h2 : e.pos ≤ u+D r) :
    f.emit = some c := by
  sorry

theorem period_windows {W : Word} {r a b p i j : ℕ}
    (hp : p ∈ shortPeriods W r a b) (hb : b ≤ W.length)
    (hi : a+3*H r < i) (hii : i+3*H r < b) (hj : a+3*H r < j) (hjj : j+3*H r < b)
    (same : (i-a)%p = (j-a)%p) : windowsAgree W r i j := by
  sorry

end EditRadius
