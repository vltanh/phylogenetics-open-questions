module

public import LocusQuartets.RootTable
public import LocusQuartets.RootKingman
public import LocusQuartets.RootTags
import Mathlib.Tactic.NormNum

public section

namespace LocusQuartets.Root

theorem row.contrast {p : Pattern} {m n a b c d : ℕ} (h : row p m n a b c d)
    (agg : Bool) :
    (votes p agg .xy m : ℝ) / count m - (votes p agg .xz m : ℝ) / count m =
      if agg then (a : ℝ) / n - (b : ℝ) / n else (c : ℝ) / n - (d : ℝ) / n := by
  obtain ⟨h₀, h₁, h₂, _, h₃, h₄, _⟩ := h
  cases agg
  · rw [h₀, h₃, h₄]
    rfl
  · rw [h₀, h₁, h₂]
    rfl

theorem row.other {p : Pattern} {m n a b c d : ℕ} (h : row p m n a b c d)
    (agg : Bool) :
    (votes p agg .xz m : ℝ) / count m - (votes p agg .xw m : ℝ) / count m = 0 := by
  obtain ⟨_, _, h₁, h₂, _, h₃, h₄⟩ := h
  cases agg
  · rw [h₃, h₄, sub_self]
  · rw [h₁, h₂, sub_self]

theorem gap_none (agg : Bool) :
    gap agg false false = if agg then 8/675 else 2/45 := by
  rw [gap, mean, mean, doubles_none.contrast]
  norm_num

theorem gap_one (agg : Bool) :
    gap agg true false = if agg then 671/56700 else 68/1575 := by
  rw [gap, mean, mean, doubles_one.contrast]
  norm_num

theorem gap_other (agg : Bool) :
    gap agg false true = if agg then 671/56700 else 68/1575 := by
  rw [gap, mean, mean, doubles_other.contrast]
  norm_num

theorem gap_both (agg : Bool) :
    gap agg true true = if agg then 4783/396900 else 1873/44100 := by
  rw [gap, mean, mean, doubles_both.contrast]
  norm_num

theorem otherGap_eq_zero (agg p q : Bool) : otherGap agg p q = 0 := by
  cases p <;> cases q
  · exact doubles_none.other agg
  · exact doubles_other.other agg
  · exact doubles_one.other agg
  · exact doubles_both.other agg

theorem centralGap_none (agg : Bool) :
    centralGap agg false = if agg then 3/10 else 37/60 := by
  rw [centralGap, centralMean, centralMean, central_none.contrast]
  norm_num

theorem centralGap_extra (agg : Bool) :
    centralGap agg true = if agg then 1/5 else 209/540 := by
  rw [centralGap, centralMean, centralMean, central_extra.contrast]
  norm_num

theorem centralOtherGap_eq_zero (agg extra : Bool) : centralOtherGap agg extra = 0 := by
  cases extra
  · exact central_none.other agg
  · exact central_extra.other agg

end LocusQuartets.Root
