module

public import EditRadius.Breaks
public import EditRadius.Erase
public import EditRadius.EligibleCount

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem remove_remote {W : Word} {A : Finset ℕ} {r : ℕ} {s : List Event} {e : Event}
    (he : e ∈ s) (hs : legal W.length A 0 s) (opt : s.length = lev W (write 0 W s))
    (size : s.length ≤ r) :
    ∃ Y g, 0 < g ∧ lev (write 0 W s) Y ≤ g ∧
      ∀ z, legal W.length A 0 z → z.length ≤ 2*r →
        lev (write 0 W s) (write 0 W z) ≤ r →
        tile W r e ∉ bySegment W r z →
        lev Y (write 0 W z) + g ≤ lev (write 0 W s) (write 0 W z) := by
  sorry

end EditRadius
