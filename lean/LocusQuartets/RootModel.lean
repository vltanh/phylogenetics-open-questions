module

public import LocusQuartets.Defs

@[expose] public section

namespace LocusQuartets.Root

noncomputable def mean (agg p q : Bool) (s : Split) : ℝ :=
  (votes doubles agg s (mask p q) : ℝ) / count (mask p q)

noncomputable def gap (agg p q : Bool) : ℝ :=
  mean agg p q .xy - mean agg p q .xz

noncomputable def otherGap (agg p q : Bool) : ℝ :=
  mean agg p q .xz - mean agg p q .xw

noncomputable def centralMean (agg extra : Bool) (s : Split) : ℝ :=
  (votes central agg s (centralMask extra) : ℝ) / count (centralMask extra)

noncomputable def centralGap (agg extra : Bool) : ℝ :=
  centralMean agg extra .xy - centralMean agg extra .xz

noncomputable def centralOtherGap (agg extra : Bool) : ℝ :=
  centralMean agg extra .xz - centralMean agg extra .xw

end LocusQuartets.Root
