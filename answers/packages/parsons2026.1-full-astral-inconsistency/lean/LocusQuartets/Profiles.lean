module

public import LocusQuartets.Reports
public import LocusQuartets.Root

@[expose] public noncomputable section

namespace LocusQuartets

open Root

theorem shared_id (agg extra : Bool) (s : Split) :
    shared agg extra s id = sign s * (if extra then upperBias agg else sisterBias agg) := by
  have h : centralGap agg extra = if extra then upperBias agg else sisterBias agg := by
    cases extra
    · exact centralGap_none agg
    · exact centralGap_extra agg
  cases s <;> rw [shared,compareRoots,rootTest_id,sign]
  · rw [one_mul,← h]
    rfl
  · rw [neg_one_mul,← h,centralGap,neg_sub]
    rfl
  · rw [zero_mul]
    exact centralOtherGap_eq_zero _ _

theorem distinct_id (agg i j : Bool) (s : Split) :
    distinct agg i j s id = sign s * gap agg i j := by
  cases s <;> rw [distinct,compareRoots,rootTest_id,sign]
  · rw [one_mul]
    rfl
  · rw [neg_one_mul,gap,neg_sub]
    rfl
  · rw [zero_mul]
    exact otherGap_eq_zero _ _ _

theorem mixed_difference (agg : Bool) :
    gap agg true true + gap agg false false - gap agg true false - gap agg false true =
      bias agg := by
  rw [gap_both,gap_none,gap_one,gap_other,bias]
  cases agg <;> norm_num

theorem Profile.pairSum_id (q : Profile) (agg : Bool) :
    q.pairSum agg id = q.preference * bias agg := by
  obtain ⟨x,y,z,w⟩ := q
  simp only [pairSum,distinct_id,sign,preference,← mixed_difference,zero_mul,add_zero]
  have eq : gap agg false true = gap agg true false := by rw [gap_one,gap_other]
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [eq] <;> ring

theorem bias_pos (agg : Bool) : 0 < bias agg := by
  cases agg <;> norm_num [bias]

theorem sisterBias_pos (agg : Bool) : 0 < sisterBias agg := by
  cases agg <;> norm_num [sisterBias]

theorem upperBias_pos (agg : Bool) : 0 < upperBias agg := by
  cases agg <;> norm_num [upperBias]

end LocusQuartets
