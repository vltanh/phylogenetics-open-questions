module

public import EditRadius.Span
public import EditRadius.Repeat

@[expose] public noncomputable section

namespace EditRadius

open Finset

def parallelAt (i j : ℕ) (e f : Event) :=
  e.pos+j = f.pos+i ∧ e.read = f.read ∧ e.emit = f.emit

theorem translated_write {W : Word} {i j : ℕ} {s t : List Event}
    (h : List.Forall₂ (parallelAt i j) s t) :
    write i W s = write j W t := by
  sorry

theorem translated_piece {W : Word} {a b p i j k l : ℕ} {s t : List Event}
    (hp : 0 < p) (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b)
    (hk : a ≤ k) (hkl : k ≤ l) (hl : l ≤ b)
    (zi : (i-a)%p = 0) (zk : (k-a)%p = 0) (len : j-i = l-k)
    (h : List.Forall₂ (parallelAt i k) s t) :
    part W i j s = part W k l t := by
  sorry

end EditRadius
