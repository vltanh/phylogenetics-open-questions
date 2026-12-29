import CompactExtrema.Sharp

namespace CompactExtremaChallenge

open CompactExtrema

theorem compact_count_le (t : Shape) : compactCount t ≤ catalanCount t.size := by
  exact CompactExtrema.compact_count_le t

theorem compact_count_eq_iff (t : Shape) :
    compactCount t = catalanCount t.size ↔ Caterpillar t := by
  exact CompactExtrema.compact_count_eq_iff t

theorem maximum_compact_count (n : ℕ) :
    IsGreatest {k : ℕ | ∃ t : Shape, t.size = n ∧ compactCount t = k}
      (catalanCount n) := by
  exact CompactExtrema.maximum_compact_count n

theorem noncaterpillar_gap (t : Shape) (ht : ¬ Caterpillar t) :
    compactCount t + catalanCount (t.size - 2) ≤ catalanCount t.size := by
  exact CompactExtrema.noncaterpillar_gap t ht

theorem broom_attains_gap (k : ℕ) :
    compactCount (broom k) + catalanCount (k + 1) = catalanCount (k + 3) := by
  exact CompactExtrema.broom_attains_gap k

theorem maximum_noncaterpillar_count (k : ℕ) :
    IsGreatest {m : ℕ | ∃ t : Shape, t.size = k + 3 ∧
      ¬ Caterpillar t ∧ compactCount t = m}
      (catalanCount (k + 3) - catalanCount (k + 1)) := by
  exact CompactExtrema.maximum_noncaterpillar_count k

end CompactExtremaChallenge
