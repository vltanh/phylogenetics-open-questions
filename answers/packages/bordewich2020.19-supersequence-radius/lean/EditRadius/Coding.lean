module

public import EditRadius.Matching
public import EditRadius.Discard

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem decode (W : Word) : ∃ x : Text, spell number W.length x = W := by
  sorry

theorem word_cost (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :
    ∑ i, lev (inputWords k V G i) (spell number l x) =
      priced l (k+1) x (instanceRows k V G) := by
  sorry

theorem word_count (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :
    (failed (inputWords k V G) (fun _ => k) (spell number l x)).card +
      ballCount l (k+1) x (instanceRows k V G) = (instanceRows k V G).card := by
  sorry

end EditRadius
