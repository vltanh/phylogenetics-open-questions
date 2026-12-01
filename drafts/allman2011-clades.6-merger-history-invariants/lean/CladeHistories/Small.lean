import CladeHistories.Defs

namespace CladeHistories
open scoped BigOperators

/- These kernel-reducible finite proofs inspect literal ranked merger histories,
   not probability tables or polynomial coefficients. Invalid count tuples give
   the empty list. The README lists the 45 distinct nonempty strata. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

 theorem balanced4_extra : ∀ h : Counts, historyScoreSum .balanced4 false h = 0 := by decide
 theorem caterpillar4_extra : ∀ h : Counts, historyScoreSum .caterpillar4 false h = 0 := by decide
 theorem balanced5_extra_one : ∀ h : Counts, historyScoreSum .balanced5 false h = 0 := by decide
 theorem balanced5_extra_two : ∀ h : Counts, historyScoreSum .balanced5 true h = 0 := by decide
 theorem pseudocaterpillar5_extra : ∀ h : Counts, historyScoreSum .pseudocaterpillar5 false h = 0 := by decide
 theorem caterpillar5_extra : ∀ h : Counts, historyScoreSum .caterpillar5 false h = 0 := by decide

 theorem all_extra_means (s : Shape) (second : Bool) (h : Counts) :
    historyMean s second h = 0 := by
  have hs : historyScoreSum s second h = 0 := by
    cases s <;> cases second
    all_goals first
      | exact balanced4_extra h
      | exact caterpillar4_extra h
      | exact balanced5_extra_one h
      | exact balanced5_extra_two h
      | exact pseudocaterpillar5_extra h
      | exact caterpillar5_extra h
  simp [historyMean, hs]

 theorem arbitrary_history_mixture (s : Shape) (second : Bool) (w : Counts → ℚ) :
    ∑ h : Counts, w h * historyMean s second h = 0 := by
  simp [all_extra_means]

/-- The score is exactly the stated linear functional of literal clade frequencies. -/
 theorem score_frequency_bridge : ∀ (s : Shape) (second : Bool) (h : Counts),
    historyMean s second h =
      ((extraTerms s second).map fun q => (q.1 : ℚ) * cladeFrequency s h q.2).sum := by
  decide +kernel

end CladeHistories
