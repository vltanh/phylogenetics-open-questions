module

public import EditRadius.Align

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem lev_iff (s t : Word) (n : ℕ) : lev s t ≤ n ↔ Path n s t := by
  sorry

theorem lev_symm (s t : Word) : lev s t = lev t s := by
  sorry

theorem lev_triangle (s t u : Word) : lev s u ≤ lev s t + lev t u := by
  sorry

theorem lev_band (s t : Word) :
    s.length ≤ t.length + lev s t ∧ t.length ≤ s.length + lev s t := by
  sorry

theorem lev_max (s t : Word) : lev s t ≤ max s.length t.length := by
  sorry

theorem lev_append (s t u v : Word) :
    lev (s ++ u) (t ++ v) ≤ lev s t + lev u v := by
  sorry

theorem length_tight (s t : Word) :
    s.length + lev s t = t.length ↔ s.Sublist t := by
  sorry

theorem lev_map (f : ℕ → ℕ) (s t : Word) : lev (s.map f) (t.map f) ≤ lev s t := by
  sorry

end EditRadius
