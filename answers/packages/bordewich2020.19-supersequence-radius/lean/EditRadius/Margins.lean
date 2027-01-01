module

public import EditRadius.Space
public import EditRadius.Breaks

@[expose] public noncomputable section

namespace EditRadius

open Finset

def boundaryHit (W : Word) (r : ℕ) (e : Event) :=
  e.pos ≤ edge W r (tile W r e)+3*H r ∨
    edge W r (tile W r e+1) ≤ e.pos+3*H r

theorem nearby_labels {W : Word} {r : ℕ} {K : Finset ℕ} {m : List Event} {s t : Event}
    (block : RunOf Event.pos (3*H r) s t m) (size : m.length ≤ r)
    (hw : ∀ e ∈ m, e.pos ≤ W.length) (elig : ∀ e ∈ m, tile W r e ∈ K)
    (near : ∃ e ∈ m, boundaryHit W r e) :
    ∀ e ∈ m, (false,e.pos) ∈ labels W r K := by
  sorry

theorem interior_tile {W : Word} {r : ℕ} {m : List Event} {s t : Event}
    (block : RunOf Event.pos (3*H r) s t m) (order : m.Pairwise (fun e f => e.pos ≤ f.pos))
    (deep : ∀ e ∈ m, ¬boundaryHit W r e) :
    let k := tile W r s
    edge W r k+3*H r < s.pos ∧ t.pos+3*H r < edge W r (k+1) ∧
      cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  sorry

end EditRadius
