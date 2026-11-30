module

public import UniformEdit.Distance

@[expose] public section

namespace UniformEdit

variable {α : Type*} {w : Costs}

theorem witness_restricted_value (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    restrictedDistance w [a, b] [b, c, a] =
      min (2 * w.substitute) (w.insert + w.delete) + w.insert := by
  apply le_antisymm
  · rcases le_total (2 * w.substitute) (w.insert + w.delete) with hle | hle
    · have h : Restricted w [a, b] [b, c, a] (2 * w.substitute + w.insert) := by
        simpa [two_mul, add_assoc] using Restricted.substitute a b (Restricted.substitute b c
          (Restricted.insert a (Restricted.nil (w := w))))
      simpa [min_eq_left hle] using restrictedDistance_le hw h
    · have h : Restricted w [a, b] [b, c, a] (w.insert + w.delete + w.insert) := by
        simpa [add_comm, add_left_comm, add_assoc] using Restricted.delete a (Restricted.keep b (Restricted.insert c
          (Restricted.insert a (Restricted.nil (w := w)))))
      simpa [min_eq_right hle] using restrictedDistance_le hw h
  · obtain ⟨d, hd⟩ := Restricted.exists_cost (w := w) [a, b] [b, c, a]
    apply le_csInf ⟨d, hd⟩
    intro e he
    exact witness_lower_bound hw a b c hab hac hbc he

theorem quantitative_gap (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (2 * w.substitute) (w.insert + w.delete) - w.transpose ≤
      restrictedDistance w [a, b] [b, c, a] -
        unrestrictedDistance w [a, b] [b, c, a] := by
  rw [witness_restricted_value hw a b c hab hac hbc]
  have hu := unrestrictedDistance_le hw (witness_script (w := w) a b c)
  linarith

theorem witness_triangle_failure (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : w.transpose < min (2 * w.substitute) (w.insert + w.delete)) :
    restrictedDistance w [a, b] [b, a] + restrictedDistance w [b, a] [b, c, a] <
      restrictedDistance w [a, b] [b, c, a] := by
  have hs : Restricted w [a, b] [b, a] w.transpose := by
    simpa using Restricted.transpose a b (Restricted.nil (w := w))
  have hi : Restricted w [b, a] [b, c, a] w.insert := by
    simpa using Restricted.keep b (Restricted.insert c
      (Restricted.keep a (Restricted.nil (w := w))))
  have hus := restrictedDistance_le hw hs
  have hui := restrictedDistance_le hw hi
  rw [witness_restricted_value hw a b c hab hac hbc]
  linarith

theorem normalizable_iff_threshold (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Normalizable α w ↔ min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose := by
  constructor
  · intro hn
    exact (uniform_cost_characterization hw a b c hab hac hbc).mp
      (distances_equal_of_normalizable hw hn)
  · exact normalizable_of_threshold hw

end UniformEdit
