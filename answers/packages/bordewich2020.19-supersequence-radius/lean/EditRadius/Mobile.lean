module

public import EditRadius.Tiling
public import EditRadius.Framing

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem mobile_step {W X : Word} {A K : Finset ℕ} {r i j k g : ℕ} {l m s : List Event}
    (h : Tiling W X A K r l i (m++s)) (hk : g ∈ K)
    (box : Box W r (edge W r g) (edge W r (g+1)) (cycleLen W r g) j k)
    (fit : zone W A r j k l m s) (ij : i ≤ j)
    (length : k-j+m.length ≤ slotLimit r) (pos : 0 < m.length)
    (room : ∀ e ∈ s, k+3*H r < e.pos) (hw : inside A W) :
    TileStep W X A K r l i m s k := by
  sorry

end EditRadius
