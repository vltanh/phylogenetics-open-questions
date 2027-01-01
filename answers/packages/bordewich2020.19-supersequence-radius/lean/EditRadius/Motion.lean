module

public import EditRadius.Colors

@[expose] public noncomputable section

namespace EditRadius

open Finset

def xcoord (d : Duo) := d.1.pos

structure Motion (W : Word) (r : ℕ) (z : List Event) (s t : Duo)
    (m : List Duo) (a b p : ℕ) : Prop where
  hp : p ∈ shortPeriods W r a b
  least : p = sInf (shortPeriods W r a b)
  hw : b ≤ W.length
  first : a+3*H r < s.1.pos
  last : t.1.pos+3*H r < b
  start : a+3*H r < s.2.pos
  stop : t.2.pos+3*H r < b
  phase : (s.1.pos-a)%p = (s.2.pos-a)%p
  order : s.1.pos ≤ t.1.pos
  order' : s.2.pos ≤ t.2.pos
  sizes : t.1.pos-s.1.pos = t.2.pos-s.2.pos
  reach : ∀ d ∈ m, (s.1.pos ≤ d.1.pos ∧ d.1.pos ≤ t.1.pos) ∧
    (s.2.pos ≤ d.2.pos ∧ d.2.pos ≤ t.2.pos) ∧
    d.1.pos+s.2.pos = d.2.pos+s.1.pos ∧ d.1.read = d.2.read
  away : ∀ e ∈ z, e.pos+3*H r < s.1.pos ∨ t.1.pos+3*H r < e.pos

theorem motion {W : Word} {r : ℕ} {z : List Event} {s t : Duo} {m : List Duo}
    (ok : coupled W r z m) (fix : fixedSegments W r m)
    (hw : ∀ d ∈ m, d.1.pos ≤ W.length ∧ d.2.pos ≤ W.length)
    (block : RunOf xcoord (3*H r) s t m) (ne : s.1.pos ≠ s.2.pos) :
    ∃ a b p, Motion W r z s t m a b p := by
  sorry

end EditRadius
