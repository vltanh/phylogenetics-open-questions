module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem legal_sound (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    Path s.length W (write i W s) ∧
    (inside A W → inside A (write i W s)) := by
  sorry

theorem legal_complete (W X : Word) (i : ℕ) (A : Finset ℕ) (ha : inside A X) :
    ∃ s, legal (i+W.length) A i s ∧ write i W s = X ∧ s.length = lev W X := by
  sorry

theorem census_length (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    (write i W s).length + (s.filter Event.read).length =
      W.length + (s.filter fun a => a.emit.isSome).length := by
  sorry

end EditRadius
