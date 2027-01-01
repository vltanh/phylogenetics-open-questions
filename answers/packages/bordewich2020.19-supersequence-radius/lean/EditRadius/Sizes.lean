module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem profile_count (r : ℕ) :
    Fintype.card (Shape r) = 4*(radix r)^7 := by
  sorry

theorem profile_length (P : Grid) (r : ℕ) (W : Word) (prev : Option Event)
    (s : List Event) : (profile P r W prev s).length = s.length := by
  sorry

theorem key_count (P : Grid) (j : ℕ) (s : List Event) :
    (traceKeys P j s).card ≤ 3*s.length := by
  sorry

theorem query_count (P : Grid) (r : ℕ) (s : List Event) (hs : s.length ≤ 2*r) :
    (query P r s).card ≤ querySize r := by
  sorry

end EditRadius
