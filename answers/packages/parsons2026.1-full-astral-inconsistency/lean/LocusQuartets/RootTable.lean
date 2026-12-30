module

public import LocusQuartets.RootRecurrence

@[expose] public section

namespace LocusQuartets.Root

/-- Number of ranked histories and the agglomerated and exclusion totals.
Each calculation distinguishes the two cross splits. -/
def row (p : Pattern) (m n a b c d : ℕ) : Prop :=
  count m = n ∧
  votes p true .xy m = a ∧ votes p true .xz m = b ∧ votes p true .xw m = b ∧
  votes p false .xy m = c ∧ votes p false .xz m = d ∧ votes p false .xw m = d

private theorem row_of_recurrence {p : Pattern} {m n a b c d : ℕ}
    (h : colors p m = 4) (r : rankings (size m - 1) m = n ∧
      tally p true .xy (size m - 1) m = a ∧
      tally p true .xz (size m - 1) m = b ∧
      tally p true .xw (size m - 1) m = b ∧
      tally p false .xy (size m - 1) m = c ∧
      tally p false .xz (size m - 1) m = d ∧
      tally p false .xw (size m - 1) m = d) : row p m n a b c d := by
  simpa only [row, count_eq, votes_eq p _ _ m h] using r

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem central_none : row central (centralMask false) 180 62 8 119 8 := by
  apply row_of_recurrence <;> decide +kernel

theorem central_extra : row central (centralMask true) 2700 652 112 1157 112 := by
  apply row_of_recurrence <;> decide +kernel

theorem doubles_none : row doubles (mask false false) 2700 452 420 944 824 := by
  apply row_of_recurrence <;> decide +kernel

theorem doubles_one : row doubles (mask true false) 56700 6866 6195 13222 10774 := by
  apply row_of_recurrence <;> decide +kernel

theorem doubles_other : row doubles (mask false true) 56700 6866 6195 13222 10774 := by
  apply row_of_recurrence <;> decide +kernel

theorem doubles_both : row doubles (mask true true) 1587600 145794 126662 262848 195420 := by
  apply row_of_recurrence <;> decide +kernel

end LocusQuartets.Root
