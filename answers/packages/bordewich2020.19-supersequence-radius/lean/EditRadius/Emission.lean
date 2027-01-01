module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

def repaint (e f : Event) : Event := {e with emit := f.emit}

theorem repaint_legal {L : ℕ} {A : Finset ℕ} {l u : List Event} {e f : Event}
    (hs : legal L A 0 (l++[e]++u)) (hf : ∀ c ∈ f.emit, c ∈ A)
    (bits : e.emit.isSome = f.emit.isSome) :
    legal L A 0 (l++[repaint e f]++u) := by
  sorry

theorem output_emit {W : Word} {A : Finset ℕ} {l u : List Event} {e : Event}
    (hs : legal W.length A 0 (l++[e]++u)) :
    write 0 W (l++[e]++u) = part W 0 e.pos l ++ e.emit.toList ++
      part W (advance e) W.length u ∧
    (part W 0 e.pos l).length ≤ e.pos+l.length ∧
    e.pos ≤ (part W 0 e.pos l).length+l.length := by
  sorry

end EditRadius
