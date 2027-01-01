module

public import EditRadius.Run
public import EditRadius.Repeat
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.phase_cut {W X T : Word} {r n i j x y a b l p : ℕ}
    (t : Track X T n) (hn : n ≤ r)
    (sx : Stretch W X l (l+H r) x) (st : Stretch W T i j y)
    (dx : l ≤ x+r ∧ x ≤ l+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (ha : a ≤ i) (hb : j ≤ b) (hw : b ≤ W.length)
    (lo : i+D r ≤ l) (hi : l+H r+D r ≤ j)
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) :
    ∃ u v, l ≤ u ∧ u ≤ l+H r ∧ i ≤ v ∧ v ≤ j ∧ u < v+D r ∧ v < u+D r ∧
      (u-a)%p = 0 ∧ (v-a)%p = 0 ∧ t.f (x+(u-l)) = y+(v-i) := by
  sorry

end EditRadius
