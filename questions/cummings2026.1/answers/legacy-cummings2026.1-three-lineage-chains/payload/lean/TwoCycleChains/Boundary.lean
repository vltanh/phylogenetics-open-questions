module

public import TwoCycleChains.Main

/-! The sharp four-lineage boundary. The six states retain precisely the distinctions
needed for the event that an outside fifth taxon is the middle leaf of a quintet. -/

@[expose] public section
namespace TwoCycleChains
open scoped BigOperators

/-- Lemma 7: the grouped four-lineage transition tables have unit row sums. -/
theorem edge4_row_sum (x : ℝ) (i : Fin 6) : (∑ j, edge4 x i j) = 1 := by
  fin_cases i <;> norm_num [edge4, lift4, edgeRow4, Fin.sum_univ_succ] <;> ring

theorem cycle4_row_sum (g x y : ℝ) (i : Fin 6) :
    (∑ j, cycle4 g x y i j) = 1 := by
  fin_cases i <;>
    norm_num [cycle4, lift4, edgeRow4, split31, split22,
      survive2, survive3, Fin.sum_univ_succ] <;> ring


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
/-- Lemma 7, observation bridge: exact enumeration of the actual rooted
completions, with the root-suppressed quintet statistic defined on gene clades. -/
theorem root_middle_values (i : Fin 6) : rootMiddleRat i = middleWeightRat i := by
  fin_cases i <;> decide +kernel

theorem root_middle_real (i : Fin 6) : (rootMiddleRat i : ℝ) = middleWeight i := by
  rw [root_middle_values]
  fin_cases i <;> norm_num [middleWeightRat, middleWeight]

/-- Theorem 8: exact conditional unrooted quintet probabilities for the two orders.
Every finite edge in this witness has strictly positive finite coalescent length. -/
theorem sharp_conditional_values :
    quintetScore orderCD = 59050101889/171798691840 ∧
    quintetScore orderDC = 165103306627/515396075520 := by
  constructor <;>
    norm_num [quintetScore, orderCD, orderDC, firstCycle, secondCycle,
      mulK, edge4, cycle4, lift4, edgeRow4, split31, split22,
      survive2, survive3, middleWeight, Fin.sum_univ_succ]

theorem sharp_conditional_gap :
    quintetScore orderCD - quintetScore orderDC = 4705859/201326592 := by
  rw [sharp_conditional_values.1, sharp_conditional_values.2]
  norm_num

/-- The specified strictly positive binary four-clade sends all four lineages
into the lower 2-cycle with this probability. -/
theorem no_merge_below_value : noMergeBelow = 1/1024 := by
  norm_num [noMergeBelow]

/-- Corollary 9: entries with fewer than four lineages contribute equally by
Theorem 2. The remaining difference survives a genuine positive quintet graft. -/
theorem sharp_quintet_gap (common : ℝ) :
    fullScore common orderCD - fullScore common orderDC = 4705859/206158430208 := by
  unfold fullScore
  rw [no_merge_below_value, sharp_conditional_values.1, sharp_conditional_values.2]
  ring

theorem sharp_quintet_distinction (common : ℝ) :
    fullScore common orderCD ≠ fullScore common orderDC := by
  have h := sharp_quintet_gap common
  intro he
  rw [he, sub_self] at h
  norm_num at h

end TwoCycleChains
