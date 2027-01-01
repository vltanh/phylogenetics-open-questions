module

public import EditRadius.Visibility
public import EditRadius.Paint

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem mark_flags {W : Word} {r : ℕ} {d : Duo} (h : sameMark W r d) :
    d.1.read = d.2.read ∧ d.1.emit.isSome = d.2.emit.isSome ∧
      nearLetter r W d.1 = nearLetter r W d.2 := by
  sorry

theorem pin_position {W : Word} {r : ℕ} {d : Duo} (h : sameMark W r d)
    (same : tile W r d.1 = tile W r d.2)
    (h1 : d.1.pos ≤ W.length) (h2 : d.2.pos ≤ W.length) (ne : d.1.pos ≠ d.2.pos) :
    let k := tile W r d.1
    let a := edge W r k
    let b := edge W r (k+1)
    let p := cycleLen W r k
    a+3*H r < d.1.pos ∧ d.1.pos+3*H r < b ∧
    a+3*H r < d.2.pos ∧ d.2.pos+3*H r < b ∧ p ∈ shortPeriods W r a b ∧
      (d.1.pos-a)%p = (d.2.pos-a)%p := by
  sorry

theorem color_of_pair {W : Word} {r : ℕ} {z : List Event} {d : Duo}
    (vis : Visible W r z d) (h : sameMark W r d)
    (same : tile W r d.1 = tile W r d.2)
    (h1 : d.1.pos ≤ W.length) (h2 : d.2.pos ≤ W.length) : colorOK W r z d.1 d.2 := by
  sorry

end EditRadius
