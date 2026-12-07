module

public import CycleConfidence.Main

public section

namespace CycleConfidenceChallenge

open CycleConfidence

theorem integral_evidence (a b : ℕ) :
    (∫ t in (0:ℝ)..1, (1+t)^a * (1-t)^b) = evidence a b := by
  exact CycleConfidence.integral_evidence a b

theorem retained_cycle {d : ℕ} (law : QuartetLaw d) (c : Cycle d)
    (ev : Set (Comparison d)) (hmodel : CycleSigns law c) (hev : CorrectSigns law ev) :
    Retained c ev := by
  exact CycleConfidence.retained_cycle law c ev hmodel hev

theorem retained_tree {d : ℕ} (law : QuartetLaw d) (ev : Set (Comparison d))
    (hmodel : TreeSigns law) (hev : CorrectSigns law ev) :
    TreeRetained ev := by
  exact CycleConfidence.retained_tree law ev hmodel hev

theorem expected_evidence_step_le (a b : ℕ) (pWin pLoss : ℝ) (hnull : pWin ≤ pLoss) :
    pWin * evidence (a + 1) b + pLoss * evidence a (b + 1) +
      (1 - pWin - pLoss) * evidence a b ≤ evidence a b := by
  exact CycleConfidence.expected_evidence_step_le a b pWin pLoss hnull

theorem required_tests_exclude_tree {d : ℕ} (law : QuartetLaw d) (proposed : Cycle d)
    (panel : Finset (Quartet d)) (hpanel : panel.Nonempty)
    (htests : CorrectSigns law (RequiredTests proposed panel)) :
    ¬ TreeSigns law := by
  exact CycleConfidence.required_tests_exclude_tree law proposed panel hpanel htests

theorem required_tests_force_hybrid {d : ℕ} (law : QuartetLaw d) (actual proposed : Cycle d)
    (panel : Finset (Quartet d)) (hd : 5 ≤ d) (hpanel : SparsePanel proposed panel)
    (hactual : CycleSigns law actual) (htests : CorrectSigns law (RequiredTests proposed panel)) :
    actual.hybrid = proposed.hybrid := by
  exact CycleConfidence.required_tests_force_hybrid law actual proposed panel hd hpanel hactual htests

end CycleConfidenceChallenge
