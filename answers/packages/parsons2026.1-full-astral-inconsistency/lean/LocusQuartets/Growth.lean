module

public import LocusQuartets.Selection

@[expose] public noncomputable section

namespace LocusQuartets

namespace Extension

theorem before (u : Extension) : u.a ≤ u.t := by linarith [u.short,u.longer]

theorem after (u : Extension) : 0 < u.a+u.d := add_pos_of_nonneg_of_pos u.start u.longer

theorem span_pos (u : Extension) : 0 < Rates.span u.t u.a := by
  have := u.time
  have := u.start
  unfold Rates.span
  positivity

theorem total_pos (u : Extension) : 0 < Rates.span u.t (u.a + u.d) := by
  have := u.time
  have := u.after
  unfold Rates.span
  positivity

end Extension

end LocusQuartets
